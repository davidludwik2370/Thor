"""Entry proofs for nested collections and native resources. Negative fixtures are vetted only."""
import json
import unittest
from tests import test_project_memory_verdict as verdict
from tests import test_rust_compiler as base

TYPES = """
Part :: struct { samples: [dynamic]int, tag: int }
Entry :: struct { category: int, part: Part }
drop_entry :: proc(e: Entry) { if e.category == 1 { delete(e.part.samples) } }
drain :: proc(bank: ^[dynamic]Entry) {
    for e in bank^ { drop_entry(e) }
    clear(bank)
}
submit :: proc(bank: ^[dynamic]Entry, thing: Part) -> bool {
    n, _ := append(bank, Entry{category=1, part=thing})
    if n == 1 { return true }
    delete(thing.samples)
    return false
}
send :: proc(a,b: ^[dynamic]Entry) -> bool {
    if len(a^) == 0 { return false }
    n, _ := append(b, a^[len(a^)-1])
    if n != 1 { return false }
    _ = pop(a)
    return true
}
inspect :: proc(rows: []Entry) -> int {
    sum := 0
    #reverse for row in rows { for x in row.part.samples[:] { sum += x } }
    return sum
}
"""
BANKS = """
    one: [dynamic]Entry
    two: [dynamic]Entry
    defer { drain(&one); drain(&two); delete(one); delete(two) }
"""
OPERATIONS = """
    item := Part{tag=3}
    append(&item.samples, 5)
    _ = submit(&one, item)
    if send(&one,&two) { _ = inspect(two[:]) }
"""
RAY = 'import rt "vendor:raylib" / Color, Rectangle, Vector2\n'
RAY += 'import "core:mem"\n'
FLIP = """// The canvas readback is packed RGBA8. Flip its rows without allocating a second image.
flip_canvas_image :: proc(img: rt.Image) {
    pixels := mem.slice_ptr(cast(^rt.Color)img.data, int(img.width)*int(img.height))
    width :> int(img.width)
    height :> int(img.height)
    for y in 0..<height/2 {
        for x in 0..<width {
            a :> y*width + x
            b :> (height-1-y)*width + x
            pixels[a], pixels[b] = pixels[b], pixels[a]
        }
    }
}

"""
WINDOW = 'rt.InitWindow(100,100,"test"); if !rt.IsWindowReady() {return}\n'
FRAME = """a:=rt.LoadRenderTexture(100,100)
    if !rt.IsRenderTextureValid(a) { rt.CloseWindow(); return }
    b:=rt.LoadRenderTexture(32,64)
    if rt.IsRenderTextureValid(b) {
        rt.BeginTextureMode(b); rt.ClearBackground(rt.WHITE); rt.EndTextureMode()
        a,b=b,a; rt.UnloadRenderTexture(b)
    }
    im:=rt.LoadImageFromTexture(a.texture)
    if rt.IsImageValid(im) { flip_canvas_image(im); rt.UnloadImage(im) }
    rt.BeginDrawing(); rt.DrawTextureRec(a.texture,Rectangle{0,0,16,32},Vector2{0,0},rt.WHITE); rt.EndDrawing()
    rt.UnloadRenderTexture(a)
"""

class OwnedCollectionTests(unittest.TestCase):
    setUpClass = classmethod(base.RustCompilerTests.setUpClass.__func__)
    setUp = base.RustCompilerTests.setUp
    invoke = base.RustCompilerTests.invoke
    check = verdict.ProjectMemoryVerdictTests.check
    reviewed_raylib = verdict.ProjectMemoryVerdictTests.reviewed_raylib
    reviewed_sdk = verdict.ProjectMemoryVerdictTests.reviewed_sdk

    def non_safe(self, body, declarations):
        self.source.write_text(f'package main\n{declarations}\nmain :: proc() {{\n{body}\n}}\n')
        run = self.invoke('rust','vet',['--unverified','-json-errors'])
        self.assertIn(run.returncode,(0,3),run.stderr)
        self.assertIn(json.loads(run.stderr)['memory_safety']['verdict'],('unsafe','undetermined'),run.stderr)

    def test_unrelated_owned_history_transfer(self):
        self.check(BANKS+OPERATIONS, 'safe', declarations=TYPES)

    def test_rejected_ownership_protocol_mutations(self):
        for old,new in [
            ('_ = pop(a)','_ = len(a^)'),
            ('_ = pop(a)','_ = pop(b)'),
            ('a^[len(a^)-1]','a^[0]'),
            ('if n != 1 { return false }','if n == 1 { return false }'),
            ('delete(thing.samples)','delete(thing.samples); delete(thing.samples)'),
            ('if n == 1 { return true }','if n != 1 { return true }'),
            ('delete(e.part.samples)','delete(e.part.samples); delete(e.part.samples)'),
            ('clear(bank)','_ = len(bank^)'),
            ('sum += x','delete(row.part.samples); sum += x')
        ]:
            with self.subTest(mutation=new):
                self.non_safe(BANKS+OPERATIONS, TYPES.replace(old,new))

    def test_collection_borrows_do_not_survive_relocation(self):
        init = 'append(&one, Entry{category=1}); append(&one[0].part.samples, 9); '
        self.check(BANKS+init+'for row in one[:] { _ = row.part.samples[0] }', 'safe',declarations=TYPES)
        for bad in [
            'for row in one[:] { append(&one, Entry{}); _=row.part.samples[0] }',
            'for x in one[0].part.samples[:] { append(&one[0].part.samples,x) }',
            'copy := one[0]; append(&two,copy)',
            'for row in one { delete(row.part.samples) }',
            'for row in one[:] { if send(&one,&two) { _=row.part.samples[0] } }',
        ]:
            with self.subTest(bad=bad): self.non_safe(BANKS+init+bad,TYPES)
        self.non_safe(BANKS+OPERATIONS+'\n_ = item.samples[0]',TYPES)
        self.non_safe(BANKS.replace('drain(&one);','delete(one); drain(&one);')+OPERATIONS,TYPES)

    def test_sdk_value_shapes_and_shadowing(self):
        expected='safe' if self.reviewed_raylib() else 'undetermined'
        defs=RAY+'T :: Color\nA::T{1,2,3,4}\nCOLORS :> []T{{1,2,3,4}, {4,3,2,1}}\n'
        self.check(WINDOW+'c:=COLORS[0]; rt.BeginDrawing(); rt.ClearBackground(c); rt.EndDrawing(); rt.CloseWindow()',expected,declarations=defs)
        self.non_safe('img:rt.Image; _=img.data',RAY)
        self.non_safe('x:Vector2; _=x.p^', 'import rt "vendor:raylib"\nVector2::struct{p:^int}')

    def test_fallible_native_handles_and_replacement(self):
        expected='safe' if self.reviewed_raylib() else 'undetermined'
        self.check(WINDOW+FRAME+'rt.CloseWindow()',expected,declarations=RAY+FLIP)
        for body in [
            FRAME.replace('if !rt.IsRenderTextureValid(a) { rt.CloseWindow(); return }',''),
            FRAME.replace('flip_canvas_image(im); rt.UnloadImage(im)','rt.UnloadImage(im); flip_canvas_image(im)'),
            FRAME.replace('if rt.IsImageValid(im)','if true'),
            FRAME.replace('flip_canvas_image(im)', 'rt.ImageFlipVertical(&im)'),
            FRAME.replace('a,b=b,a;', 'a=b;'),
            FRAME.replace('rt.EndTextureMode()', 'rt.BeginDrawing(); rt.EndTextureMode()'),
            FRAME.replace('rt.UnloadRenderTexture(a)','rt.UnloadRenderTexture(a); rt.UnloadRenderTexture(a)'),
            FRAME.replace('a:=rt.LoadRenderTexture(100,100)','a:=rt.LoadRenderTexture(999999,100)'),
        ]:
            with self.subTest(body=body): self.non_safe(WINDOW+body+'rt.CloseWindow()',RAY+FLIP)

    def test_pixel_view_extent_and_owner_identity(self):
        expected='safe' if self.reviewed_raylib() else 'undetermined'
        self.check(WINDOW+FRAME+'rt.CloseWindow()', expected, declarations=RAY+FLIP.replace(
            'int(img.width)*int(img.height)', 'int(img.height)*int(img.width)'))
        both = FRAME.replace('flip_canvas_image(im)', 'other := rt.LoadImageFromTexture(a.texture); if rt.IsImageValid(other) { flip_canvas_image(im,other); rt.UnloadImage(other) }')
        signature = FLIP.replace('img: rt.Image)', 'img, other: rt.Image)')
        self.check(WINDOW+both+'rt.CloseWindow()',expected,declarations=RAY+signature)
        self.non_safe(WINDOW+both+'rt.CloseWindow()',RAY+signature.replace(
            'int(img.width)*int(img.height)', 'int(img.width)*int(other.height)'))
        # A pixel count belongs to the image whose pointer supplies the data.
        for old,new in [
            ('int(img.width)*int(img.height)', 'int(img.width)*int(img.width)'),
            ('int(img.width)*int(img.height)', 'int(img.width)*int(img.height)+1'),
            ('pixels[a], pixels[b] = pixels[b], pixels[a]', 'delete(pixels)'),
            ('pixels[a], pixels[b] = pixels[b], pixels[a]', 'rt.UnloadImage(img)'),
            ('pixels[a], pixels[b] = pixels[b], pixels[a]', 'alias := img; rt.ImageFlipVertical(&alias)'),
        ]:
            with self.subTest(change=new): self.non_safe(WINDOW+FRAME+'rt.CloseWindow()',RAY+FLIP.replace(old,new))

    def test_only_both_immutable_bounds_authorize_a_resize(self):
        exp='safe' if self.reviewed_raylib() else 'undetermined'
        init='w :> rt.GetScreenWidth(); h :> rt.GetScreenHeight(); '
        guard='0 < w && h >= 1 && w <= 16384 && 16385 > h'
        body='t := rt.LoadRenderTexture(w,h); if rt.IsRenderTextureValid(t) { rt.UnloadRenderTexture(t) } else { rt.UnloadRenderTexture(t) }'
        def app(check): return WINDOW+init+'if '+check+' { '+body+' }; rt.CloseWindow()'
        self.check(app(guard),exp,declarations=RAY)
        for wrong in [guard.replace('0 < w','0 <= w'),guard.replace('w <= 16384','w <= 16385'),guard.replace(' && ',' || ',1),
                      guard.replace('16385 > h','16385 > w')]:
            with self.subTest(check=wrong): self.non_safe(app(wrong),RAY)

    def test_borrowed_formatted_name_never_becomes_an_owner(self):
        exp='safe' if self.reviewed_raylib() else 'undetermined'
        fmt='''import "core:fmt"
name :: proc(b: []byte) -> string {
    v := fmt.bprintf(b,"prefix%v",42)
    if len(v)>=len(b) {return ""}
    b[len(v)]=0
    return v
}
'''
        show='rt.BeginDrawing(); rt.DrawText(cstring(&bytes[0]),0,0,12,rt.WHITE); rt.EndDrawing()'
        call='name(bytes[:len(bytes)-1])'
        tail='bytes:[32]byte; if len('+call+')>0 { '+show+' }; rt.CloseWindow()'
        self.check(WINDOW+tail,exp,declarations=RAY+fmt)
        self.non_safe(WINDOW+tail.replace(call,'name(bytes[:])'),RAY+fmt)
        self.non_safe(WINDOW+tail,RAY+fmt.replace('return v','delete(b); return v'))
        self.non_safe(WINDOW+tail,RAY+fmt.replace('b[len(v)]=0','b[len(v)]=255'))
        self.non_safe(WINDOW+tail.replace('if len('+call+')','stale := '+call+'; delete(stale); if len(stale)'),RAY+fmt)
