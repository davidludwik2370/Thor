// Shared Thor frontend: export Odin-compatible AST roles and original byte spans.
package main

import "core:encoding/json"
import "core:fmt"
import vmem "core:mem/virtual"
import "core:mem"
import "core:odin/ast"
import tokenizer "tokenizer"
import "core:os"
import "core:path/filepath"
import "core:strings"
import parser "parser"

Span :: [2]int
Info :: struct {
    kind: string,
    start, end, parent: int,
    op, name: string,
    struct_flags: string `json:"struct_flags,omitempty"`,
    field_tag: string `json:"field_tag,omitempty"`,
    subtype_field: bool `json:"subtype_field,omitempty"`,
    calling_convention: string,
    mutable: bool,
    using_field: bool,
    variadic: bool,
    by_ptr: bool,
    diverging: bool,
    partial: bool `json:"partial,omitempty"`,
    optional_ok: bool,
    optional_allocator_error: bool,
    bounds_check: int,
    type_assert_check: int,
    roles: map[string]Span,
    lists: map[string][]Span,
}
Output :: struct {
    odin_root: string,
    private: bool,
    private_file: bool,
    target_specific: bool,
    test_mode: bool,
    excluded: bool,
    nodes: [dynamic]Info,
    edits: [dynamic]parser.Edit,
    selections: [dynamic]parser.Selection,
    comments: [dynamic]Span,
    diagnostics: []Parse_Error,
    immutables: [dynamic][2]int,
    scoped: [dynamic][3]int,
    mut_parameters: [dynamic][3]int,
    ro_parameters: [dynamic][3]int,
    auto_parameters: [dynamic][3]int,
    do_tokens: [dynamic]Span,
    optional_semicolons: [dynamic]Span,
    selection_tags: [dynamic]Span,
    file_tags: [dynamic]string,
    features: []parser.Feature,
    declaration_separators: [dynamic][3]int,
    migration_identifiers: [dynamic]Span,
    migration_file_tags: [dynamic]Span,
}
Parse_Error :: struct {
    pos: tokenizer.Pos,
    msgs: []string,
    type: string,
    stage: string,
}
parse_errors: [dynamic]Parse_Error
collect_error :: proc(pos: tokenizer.Pos, message: string, args: ..any) {
    messages := make([]string, 1)
    messages[0] = fmt.aprintf(message, ..args)
    append(&parse_errors, Parse_Error{pos=pos, msgs=messages, type="error", stage="parser"})
}
collect_warning :: proc(pos: tokenizer.Pos, message: string, args: ..any) {
    collect_error(pos, message, ..args)
    parse_errors[len(parse_errors)-1].type = "warning"
    parse_errors[len(parse_errors)-1].stage = "parser-warning"
}
filename_excluded :: proc(path: string, target: parser.Build_Target) -> bool {
    base := filepath.base(path)
    if strings.has_prefix(base, ".") { return true }
    stem := strings.trim_suffix(base, filepath.ext(base))
    parts := strings.split(stem, "_")
    if len(parts) < 2 { return false }
    last, previous := parts[len(parts)-1], parts[len(parts)-2]
    os1, _ := parser.get_build_os_from_string(last)
    os2, _ := parser.get_build_os_from_string(previous)
    arch1 := parser.get_build_arch_from_string(last)
    arch2 := parser.get_build_arch_from_string(previous)
    if os1 != .Unknown && arch2 != .Unknown { return os1 != target.os || arch2 != target.arch }
    if arch1 != .Unknown && os2 != .Unknown { return arch1 != target.arch || os2 != target.os }
    if os1 != .Unknown { return os1 != target.os }
    if arch1 != .Unknown { return arch1 != target.arch }
    return false
}
Walk_State :: struct {out: ^Output, stack: [dynamic]int, migration: bool, matrix_layouts: map[int]string}
span :: proc(n: ^ast.Node) -> Span {
    if n == nil { return {-1, -1} }
    start := n.pos.offset
    // Node ranges and role references must agree. In particular a one-statement
    // do block starts at its declaration's first attribute.
    #partial switch d in n.derived {
    case ^ast.Value_Decl: start = attributed_start(start, d.attributes[:])
    case ^ast.Import_Decl: start = attributed_start(start, d.attributes[:])
    case ^ast.Foreign_Import_Decl: start = attributed_start(start, d.attributes[:])
    case ^ast.Foreign_Block_Decl: start = attributed_start(start, d.attributes[:])
    // Label spans belong to the enclosing statement in references as
    // well as rows. Otherwise a case body loses its labelled child.
    case ^ast.If_Stmt: if d.label != nil { start = d.label.pos.offset }
    case ^ast.For_Stmt: if d.label != nil { start = d.label.pos.offset }
    case ^ast.Range_Stmt: if d.label != nil { start = d.label.pos.offset }
    case ^ast.Unroll_Range_Stmt: if d.label != nil { start = d.label.pos.offset }
    case ^ast.Switch_Stmt: if d.label != nil { start = d.label.pos.offset }
    case ^ast.Type_Switch_Stmt: if d.label != nil { start = d.label.pos.offset }
    case ^ast.Block_Stmt:
        if d.label != nil { start = d.label.pos.offset }
        if len(d.stmts) > 0 {
            if first, ok := d.stmts[0].derived.(^ast.Value_Decl); ok {
                start = attributed_start(start, first.attributes[:])
            }
        }
    }
    return {start, n.end.offset}
}
spans :: proc(xs: []^ast.Expr) -> []Span {
    result := make([]Span, len(xs))
    for x, i in xs { result[i] = span(x) }
    return result
}
// The parser appends stacked attributes while unwinding the declaration,
// so the first element need not be the first attribute in source order.
attributed_start :: proc(start: int, attributes: []^ast.Attribute) -> int {
    result := start
    for attribute in attributes { result = min(result, attribute.pos.offset) }
    return result
}
visit :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
    state := cast(^Walk_State)v.data
    if node == nil {
        pop(&state.stack)
        return v
    }
    extent := span(node)
    info := Info{kind="Other", start=extent[0], end=extent[1], parent=-1,
                 roles=make(map[string]Span), lists=make(map[string][]Span)}
    if .Bounds_Check in node.state_flags { info.bounds_check = 1 }
    if .No_Bounds_Check in node.state_flags { info.bounds_check = -1 }
    if .Type_Assert in node.state_flags { info.type_assert_check = 1 }
    if .No_Type_Assert in node.state_flags { info.type_assert_check = -1 }
    if len(state.stack) > 0 { info.parent = state.stack[len(state.stack)-1] }
    #partial switch n in node.derived {
    case ^ast.File:
        info.kind="File";info.name=n.pkg_name
        if n.pkg_decl!=nil {info.roles["package"]={n.pkg_decl.pos.offset,n.pkg_decl.pos.offset+len(n.pkg_name)}}
    case ^ast.Package_Decl: info.kind="Package"
    case ^ast.Ident: info.kind = "Ident"; info.name = n.name
    case ^ast.Ellipsis: info.kind="Ellipsis";info.roles["expr"]=span(n.expr)
    case ^ast.Implicit: info.kind="Implicit";info.name=tokenizer.to_string(n.tok.kind)
    case ^ast.Basic_Directive: info.kind="Directive";info.name=n.name
    case ^ast.Asm_Template, ^ast.Undef: info.kind="Unsafe"
    case ^ast.Basic_Lit: info.kind = "Literal"; info.op = tokenizer.to_string(n.tok.kind)
    case ^ast.Implicit_Selector_Expr: info.kind = "ImplicitSelector"
    case ^ast.Poly_Type:
        info.kind = "PolyType"; info.name = n.type.name
        info.roles["specialization"] = span(n.specialization)
    case ^ast.Comp_Lit:
        // The bracket position is exported; Python distinguishes Thor '[' from '{'.
        info.kind = "Compound"
        info.roles["open"] = {n.open.offset, n.open.offset+1}
        info.roles["type"] = span(n.type)
        info.lists["elems"] = spans(n.elems)
    case ^ast.Binary_Expr:
        info.kind = "Binary"; info.op = tokenizer.to_string(n.op.kind)
        info.roles["left"] = span(n.left); info.roles["right"] = span(n.right)
    case ^ast.Unary_Expr:
        info.kind = "CaseComparison" if parser.thor_case_comparison(n.op.kind) else "Unary"
        info.op = n.op.text; info.roles["expr"] = span(n.expr)
    case ^ast.Paren_Expr: info.kind = "Paren"; info.roles["expr"] = span(n.expr)
    case ^ast.Selector_Expr:
        info.kind = "Selector"; info.op = n.op.text
        info.roles["expr"] = span(n.expr); info.roles["field"] = span(n.field)
    case ^ast.Call_Expr:
        info.kind = "Call"; info.roles["callee"] = span(n.expr); info.lists["args"] = spans(n.args)
        if n.ellipsis.pos.line != 0 {
            info.roles["ellipsis"] = {n.ellipsis.pos.offset, n.ellipsis.pos.offset+2}
        }
    case ^ast.Index_Expr: info.kind = "Index"; info.roles["expr"] = span(n.expr); info.roles["index"] = span(n.index)
    case ^ast.Slice_Expr:
        info.kind = "Slice"; info.roles["expr"] = span(n.expr)
        info.roles["low"] = span(n.low); info.roles["high"] = span(n.high)
    case ^ast.Deref_Expr: info.kind = "Deref"; info.roles["expr"] = span(n.expr)
    case ^ast.Type_Cast:
        info.kind = "Cast"; info.op = n.tok.text
        info.roles["expr"] = span(n.expr); info.roles["type"] = span(n.type)
    case ^ast.Auto_Cast: info.kind="AutoCast";info.roles["expr"]=span(n.expr)
    case ^ast.Type_Assertion:
        info.kind="TypeAssertion";info.roles["expr"]=span(n.expr);info.roles["type"]=span(n.type)
    case ^ast.Or_Else_Expr:
        info.kind="OrElse";info.roles["x"]=span(n.x);info.roles["y"]=span(n.y)
    case ^ast.Or_Return_Expr:
        info.kind="OrPanic" if n.token.text=="or_panic" else "OrReturn"
        info.roles["expr"]=span(n.expr)
    case ^ast.Or_Branch_Expr: info.kind="OrBranch";info.roles["expr"]=span(n.expr)
    case ^ast.Proc_Group: info.kind = "ProcedureGroup"; info.lists["args"] = spans(n.args)
    case ^ast.Field_Value:
        info.kind = "FieldValue"; info.roles["field"] = span(n.field); info.roles["value"] = span(n.value)
    case ^ast.Ternary_If_Expr:
        info.kind = "Ternary"; info.op = n.op1.text
        info.roles["cond"] = span(n.cond); info.roles["x"] = span(n.x); info.roles["y"] = span(n.y)
    case ^ast.Ternary_When_Expr:
        info.kind = "WhenExpr"; info.roles["cond"] = span(n.cond)
        info.roles["x"] = span(n.x); info.roles["y"] = span(n.y)
    case ^ast.Value_Decl:
        info.kind = "Declaration"; info.mutable = n.is_mutable
        attributes:=make([]Span,len(n.attributes))
        for attribute,i in n.attributes {attributes[i]=span(attribute)}
        info.lists["attributes"]=attributes
        info.using_field = n.is_using
        info.roles["type"] = span(n.type); info.lists["names"] = spans(n.names)
        info.lists["values"] = spans(n.values)
    case ^ast.Assign_Stmt:
        info.kind = "Assignment"; info.op = n.op.text
        info.lists["lhs"] = spans(n.lhs); info.lists["rhs"] = spans(n.rhs)
    case ^ast.Proc_Lit:
        info.kind = "Procedure"; info.roles["type"] = span(n.type); info.roles["body"] = span(n.body)
        info.lists["where"] = spans(n.where_clauses)
    case ^ast.Proc_Type:
        info.kind = "ProcedureType"; info.roles["params"] = span(n.params); info.roles["results"] = span(n.results)
        info.diverging = n.diverging
        if .Bounds_Check in n.tags { info.bounds_check = 1 }
        if .No_Bounds_Check in n.tags { info.bounds_check = -1 }
        info.optional_ok = .Optional_Ok in n.tags || .Optional_Allocator_Error in n.tags
        info.optional_allocator_error = .Optional_Allocator_Error in n.tags
        if cc,ok:=n.calling_convention.(string);ok {info.calling_convention=strings.trim(cc,"\"`")}
        else if n.calling_convention!=nil {info.calling_convention="foreign"}
    case ^ast.Foreign_Block_Decl:
        info.kind="ForeignBlock";info.calling_convention="c"
        info.lists["attributes"] = make([]Span, len(n.attributes))
        for attribute, i in n.attributes { info.lists["attributes"][i] = span(attribute) }
        for attribute in n.attributes {for elem in attribute.elems {
            field:=elem.derived.(^ast.Field_Value) or_continue
            name:=field.field.derived.(^ast.Ident) or_continue
            if name.name!="default_calling_convention"{continue}
            value:=field.value.derived.(^ast.Basic_Lit) or_continue
            info.calling_convention=strings.trim(value.tok.text,"\"`")
        }}
    case ^ast.Field_List: info.kind = "Fields"
    case ^ast.Field:
        info.kind = "Field"; info.roles["type"] = span(n.type); info.lists["names"] = spans(n.names)
        info.field_tag = n.tag.text
        info.subtype_field = .Subtype in n.flags
        info.roles["default"] = span(n.default_value)
        info.using_field = .Using in n.flags
        info.by_ptr = .By_Ptr in n.flags
        if n.type!=nil {_,info.variadic=n.type.derived.(^ast.Ellipsis)}
    case ^ast.Array_Type:
        info.kind = "ArrayType"; info.roles["elem"] = span(n.elem); info.roles["len"] = span(n.len)
        if n.tag!=nil {info.roles["tag"]=span(n.tag);tag,ok:=n.tag.derived.(^ast.Basic_Directive);if ok {info.op=tag.name}}
    case ^ast.Matrix_Type:
        info.kind="MatrixType"; info.roles["elem"]=span(n.elem)
        info.roles["rows"]=span(n.row_count); info.roles["columns"]=span(n.column_count)
    case ^ast.Matrix_Index_Expr:
        info.kind="MatrixIndex"; info.roles["expr"]=span(n.expr)
        info.roles["row"]=span(n.row_index); info.roles["column"]=span(n.column_index)
    case ^ast.Dynamic_Array_Type:
        info.kind = "DynamicArrayType"; info.roles["elem"] = span(n.elem)
        if n.tag!=nil {info.roles["tag"]=span(n.tag);tag,ok:=n.tag.derived.(^ast.Basic_Directive);if ok {info.op=tag.name}}
    case ^ast.Fixed_Capacity_Dynamic_Array_Type:
        info.kind = "DynamicArrayType"; info.roles["elem"] = span(n.elem)
        info.roles["capacity"] = span(n.capacity)
        if n.tag!=nil {info.roles["tag"]=span(n.tag);tag,ok:=n.tag.derived.(^ast.Basic_Directive);if ok {info.op=tag.name}}
    case ^ast.Struct_Type:
        info.kind = "StructType"; info.roles["fields"] = span(n.fields); info.roles["params"] = span(n.poly_params)
        if n.align!=nil {info.roles["align"]=span(n.align)}
        if n.is_raw_union {info.op="raw_union"}
        if n.is_packed {info.struct_flags = " #packed"}
        if n.is_all_or_none {info.struct_flags = n.is_packed ? " #packed #all_or_none" : " #all_or_none"}
        info.lists["where"] = spans(n.where_clauses)
    case ^ast.Union_Type:
        info.kind = "UnionType"; info.roles["params"] = span(n.poly_params); info.lists["where"] = spans(n.where_clauses)
        if n.align!=nil {info.roles["align"]=span(n.align)}
        info.lists["variants"]=spans(n.variants)
    case ^ast.When_Stmt:
        info.kind = "When"; info.roles["cond"] = span(n.cond)
        info.roles["body"] = span(n.body); info.roles["else"] = span(n.else_stmt)
    case ^ast.Branch_Stmt:
        // Keep the existing statement kind for consumers of the frontend protocol.
        info.op = n.tok.text
        info.roles["label"] = span(n.label)
    case ^ast.Return_Stmt: info.kind = "Return"; info.lists["values"] = spans(n.results)
    case ^ast.Defer_Stmt: info.kind = "Defer"; info.roles["stmt"] = span(n.stmt)
    case ^ast.Block_Stmt:
        info.kind = "Block"
        info.roles["label"] = span(n.label)
    case ^ast.Import_Decl:
        info.kind = "Import"; info.name = n.name.text; info.op = n.relpath.text
        info.lists["attributes"] = make([]Span, len(n.attributes))
        for attribute, i in n.attributes { info.lists["attributes"][i] = span(attribute) }
        info.roles["path"] = {n.relpath.pos.offset, n.relpath.pos.offset+len(n.relpath.text)}
        if n.name.text != "" { info.roles["alias"] = {n.name.pos.offset, n.name.pos.offset+len(n.name.text)} }
    case ^ast.If_Stmt:
        info.kind = "If"; info.roles["init"] = span(n.init); info.roles["cond"] = span(n.cond)
        info.roles["label"] = span(n.label)
        info.roles["body"] = span(n.body); info.roles["else"] = span(n.else_stmt)
    case ^ast.For_Stmt:
        info.kind = "For"; info.roles["init"] = span(n.init); info.roles["cond"] = span(n.cond)
        info.roles["label"] = span(n.label)
        info.roles["body"] = span(n.body); info.roles["post"] = span(n.post)
    case ^ast.Range_Stmt:
        info.kind = "Range"; info.lists["names"] = spans(n.vals)
        if n.reverse { info.op = "reverse" }
        info.roles["label"] = span(n.label)
        info.lists["bindings"] = spans(n.vals)
        for binding,i in n.vals {
            if typed,ok:=binding.derived.(^ast.Field_Value);ok {
                info.lists["names"][i]=span(typed.field)
                if i==0 {info.roles["value_type"]=span(typed.value)}
                if i==1 {info.roles["index_type"]=span(typed.value)}
            }
        }
        info.roles["init"] = span(n.init)
        info.roles["expr"] = span(n.expr); info.roles["body"] = span(n.body)
    case ^ast.Unroll_Range_Stmt:
        info.roles["label"] = span(n.label)
        info.kind = "Range"
        bindings := make([]Span, 1 + int(n.val1 != nil))
        bindings[0] = span(n.val0)
        if n.val1 != nil { bindings[1] = span(n.val1) }
        info.lists["names"] = bindings
        info.lists["bindings"] = bindings
        info.roles["expr"] = span(n.expr)
        info.roles["body"] = span(n.body)
        info.op = "unroll"
    case ^ast.Switch_Stmt:
        info.kind = "Switch"
        info.partial = n.partial
        info.roles["label"] = span(n.label)
        info.roles["expr"] = span(n.cond)
        info.roles["init"] = span(n.init); info.roles["body"] = span(n.body)
    case ^ast.Type_Switch_Stmt:
        info.kind = "TypeSwitch"
        info.roles["label"] = span(n.label)
        info.roles["body"]=span(n.body)
        info.roles["expr"]=span(n.expr)
        if n.tag != nil {
            if assignment, ok := n.tag.derived.(^ast.Assign_Stmt); ok {
                info.lists["names"] = spans(assignment.lhs)
                if len(assignment.rhs)>0 {info.roles["expr"]=span(assignment.rhs[0])}
            }
        }
    case ^ast.Expr_Stmt: info.kind = "ExpressionStatement"; info.roles["expr"] = span(n.expr)
    case ^ast.Case_Clause:
        info.kind = "Case"
        info.lists["types"] = spans(n.list)
        info.lists["body"] = make([]Span,len(n.body))
        for statement,i in n.body {info.lists["body"][i]=span(statement)}
        info.roles["colon"] = {n.terminator.pos.offset,n.terminator.pos.offset+1}
    case ^ast.Enum_Type:
        info.kind = "EnumType"
        info.roles["base"] = span(n.base_type)
        info.lists["members"] = spans(n.fields)
    case ^ast.Pointer_Type:
        info.kind = "PointerType"
        info.roles["elem"] = span(n.elem)
        if n.tag != nil {
            if tag, ok := n.tag.derived.(^ast.Basic_Directive); ok { info.op = tag.name }
        }
    case ^ast.Multi_Pointer_Type: info.kind = "MultiPointerType"; info.roles["elem"] = span(n.elem)
    case ^ast.Typeid_Type:
        info.kind = "TypeidType"
        if n.specialization!=nil {info.roles["specialization"]=span(n.specialization)}
    case ^ast.Map_Type: info.kind = "MapType"; info.roles["key"] = span(n.key); info.roles["value"] = span(n.value)
    case ^ast.Bit_Set_Type:
        info.kind = "BitSetType"
        info.roles["elem"] = span(n.elem)
        if n.underlying!=nil {info.roles["underlying"]=span(n.underlying)}
    case ^ast.Bit_Field_Type:
        info.kind = "BitFieldType"
        info.lists["fields"] = make([]Span, len(n.fields))
        for field, i in n.fields { info.lists["fields"][i] = span(field) }
        info.roles["base"] = span(n.backing_type)
    case ^ast.Bit_Field_Field:
        info.kind = "Field"
        info.lists["names"] = make([]Span, 1)
        info.lists["names"][0] = span(n.name)
        info.roles["type"] = span(n.type)
        info.roles["bit_size"] = span(n.bit_size)
    case ^ast.Helper_Type:
        info.kind = "HelperType"; info.roles["expr"] = span(n.type)
        info.op=state.matrix_layouts[info.start]
    case ^ast.Distinct_Type:
        info.kind = "DistinctType"; info.roles["type"] = span(n.type)
    case ^ast.Using_Stmt: info.kind = "Using"; info.lists["values"] = spans(n.list)
    case ^ast.Attribute: info.kind="Attribute";info.lists["elems"]=spans(n.elems)
    case ^ast.Foreign_Import_Decl:
        info.kind = "ForeignImport"; info.lists["paths"] = spans(n.fullpaths)
        info.lists["attributes"] = make([]Span, len(n.attributes))
        for attribute, i in n.attributes { info.lists["attributes"][i] = span(attribute) }
    }
    index := len(state.out.nodes)
    append(&state.out.nodes, info)
    append(&state.stack, index)
    // Native ast.walk does not visit import attributes. They still carry
    // Thor vet policy and must be represented/lowered like declaration attributes.
    if imported,ok:=node.derived.(^ast.Import_Decl);ok {
        for attribute in imported.attributes {ast.walk(v,attribute)}
    }
    return v
}

main :: proc() {
    if len(os.args) < 2 { fmt.eprintln("usage: thor-frontend FILE [--odin]"); os.exit(2) }
    if os.args[1] == "--worker-v1" {
        for worker_request() {}
        return
    }
    data: []u8
    from_stdin := false
    for arg in os.args[2:] { if arg == "--stdin" { from_stdin = true } }
    if from_stdin {
        input := make([dynamic]u8)
        buffer: [4096]u8
        for {
            count, read_err := os.read(os.stdin, buffer[:])
            if count > 0 { append(&input, ..buffer[:count]) }
            if read_err != nil || count == 0 { break }
        }
        data = input[:]
    } else {
        err: os.Error
        data, err = os.read_entire_file(os.args[1], context.allocator)
        if err != nil { fmt.eprintln("cannot read source:", err); os.exit(1) }
    }
    output, ok := parse_source(os.args[1], data, os.args[2:])
    fmt.println(string(output))
    if !ok { os.exit(1) }
}

// Each frame owns its parser, AST, diagnostics and encoded response. The
// immutable keyword table only contains strings from the tokenizer itself.
worker_request :: proc() -> bool {
    header: [2]u64le
    n, err := os.read_full(os.stdin, mem.ptr_to_bytes(&header))
    if n == 0 { return false } // Compiler closed the pipe.
    if err != nil || n != size_of(header) { os.exit(2) }
    arena: vmem.Arena
    arena_err := vmem.arena_init_growing(&arena)
    if arena_err != nil { os.exit(2) }
    defer vmem.arena_destroy(&arena)
    context.allocator = vmem.arena_allocator(&arena)
    defer free_all(context.temp_allocator)
    defer parse_errors = nil

    args := read_frame_part(header[0])
    data := read_frame_part(header[1])
    parts := strings.split(string(args), "\x00")
    if len(parts) == 0 { os.exit(2) }
    output, ok := parse_source(parts[0], data, parts[1:])
    reply := [2]u64le{u64le(len(output)), u64le(!ok)}
    write_frame_part(mem.ptr_to_bytes(&reply))
    write_frame_part(output)
    return true
}

read_frame_part :: proc(size: u64le) -> []byte {
    if u64(size) > u64(max(int)) { os.exit(2) }
    data := make([]byte, int(size))
    n, err := os.read_full(os.stdin, data)
    if n != len(data) || err != nil { os.exit(2) }
    return data
}

write_frame_part :: proc(data: []byte) {
    for pos := 0; pos < len(data); {
        count, err := os.write(os.stdout, data[pos:])
        if err != nil || count <= 0 { os.exit(2) }
        pos += count
    }
}

parse_source :: proc(path: string, data: []byte, flags: []string) -> ([]byte, bool) {
    source_tools, migration := false, false
    file := ast.new(ast.File, tokenizer.Pos{}, tokenizer.Pos{})
    file.src = string(data)
    file.fullpath = path
    package_mode, test_mode := false, false
    project_name := ""
    odin_root := ODIN_ROOT
    target := parser.Build_Target{os=ODIN_OS, arch=ODIN_ARCH}
    native_style := parser.Flags{}
    thor := true
    for arg in flags {
        if arg == "--package" { package_mode = true }
        if arg == "--source-tools" { source_tools = true }
        if arg == "--migration" { migration = true; thor = false; test_mode = true }
        if arg == "--test" { test_mode = true }
        if arg == "--odin" { thor = false }
        if arg=="--native-vet-style" {native_style += {.Native_Style}}
        if arg=="--native-strict-style" {native_style += {.Native_Strict}}
        if arg=="--native-vet-tabs" {native_style += {.Native_Tabs}}
        if strings.has_prefix(arg, "--project-name=") { project_name = strings.trim_prefix(arg, "--project-name=") }
        if strings.has_prefix(arg, "--odin-root=") { odin_root = strings.trim_prefix(arg, "--odin-root=") }
        if strings.has_prefix(arg, "--target-os=") { target.os, _ = parser.get_build_os_from_string(strings.trim_prefix(arg, "--target-os=")) }
        if strings.has_prefix(arg, "--target-arch=") { target.arch = parser.get_build_arch_from_string(strings.trim_prefix(arg, "--target-arch=")) }
    }
    target.project_name = project_name
    excluded := package_mode && filename_excluded(path, target)
    header: tokenizer.Tokenizer
    tokenizer.init(&header, file.src, file.fullpath, nil) // Selection only. The parser reports lexical errors.
    for {
        tok := tokenizer.scan(&header)
        if tok.kind == .Package || tok.kind == .EOF { break }
        if tok.kind == .File_Tag {
            append(&file.tags, tok)
            if strings.trim_space(tok.text) == "#+test" && !test_mode { excluded = true }
        }
    }
    tags := parser.parse_file_tags(file^)
    if !parser.match_build_tags(tags, target) {
        excluded = true
    }
    if excluded && !migration { return transmute([]byte)string(`{"excluded":true,"nodes":[]}`), true }
    // parse_file collects the header again. Keep one entry per source
    // occurrence, including deliberately repeated identical tag lines.
    clear(&file.tags)
    p := parser.default_parser(parser.Flags{.Optional_Semicolons}|native_style)
    p.thor = thor
    p.source_tools = source_tools
    p.err = collect_error
    p.warn = collect_warning
    ok := parser.parse_file(&p, file)
    if !ok || file.syntax_error_count > 0 || p.tok.error_count > 0 {
        encoded, _ := json.marshal(struct{errors: []Parse_Error}{parse_errors[:]})
        return encoded, false
    }
    duplicates:=parser.file_redeclarations(file)
    if len(duplicates)>0 {
        for duplicate in duplicates {
            collect_error(duplicate.name.pos,"%s",duplicate.message)
            parse_errors[len(parse_errors)-1].stage="declaration"
        }
        encoded,_:=json.marshal(struct{errors:[]Parse_Error}{parse_errors[:]})
        return encoded, false
    }
    if source_tools {
        encoded, json_err := json.marshal(struct{optional_semicolons: [][2]int}{p.optional_semicolons[:]})
        if json_err != nil { fmt.eprintln(json_err); os.exit(1) }
        return encoded, true
    }
    file.end.offset = len(data)
    out := Output{odin_root=odin_root, private=tags.private!=.Public, private_file=tags.private==.File,test_mode=test_mode,
                  target_specific=filename_excluded(path,{os=.Unknown,arch=.Unknown}),
                  edits=p.edits, selections=p.selections, diagnostics=parse_errors[:], immutables=p.immutables,scoped=p.scoped,mut_parameters=p.mut_parameters,ro_parameters=p.ro_parameters,auto_parameters=p.auto_parameters,features=p.features[:],declaration_separators=p.declaration_separators,optional_semicolons=p.optional_semicolons,do_tokens=p.do_tokens}
    for tag in file.tags {
        append(&out.file_tags, tag.text)
        text := strings.trim_space(tag.text)
        if text == "#+test" || strings.has_prefix(text, "#+build ") {
            append(&out.selection_tags, Span{tag.pos.offset, tag.pos.offset+len(tag.text)})
        }
    }
    if migration {
        lexer: tokenizer.Tokenizer
        tokenizer.init(&lexer, file.src, file.fullpath, collect_error)
        lexer.thor = thor
        for {
            token := tokenizer.scan(&lexer)
            if token.kind == .EOF { break }
            if token.kind == .Ident {
                append(&out.migration_identifiers, Span{token.pos.offset, token.pos.offset+len(token.text)})
            }
            if token.kind == .File_Tag {
                append(&out.migration_file_tags, Span{token.pos.offset, token.pos.offset+len(token.text)})
            }
        }
    }
    for group in file.comments {
        for t in group.list { append(&out.comments, Span{t.pos.offset, t.pos.offset+len(t.text)}) }
    }
    state := Walk_State{out=&out, migration=migration}
    for feature in out.features {
        if feature.kind=="MatrixRowMajor" || feature.kind=="MatrixColumnMajor" {
            if state.matrix_layouts==nil {state.matrix_layouts=make(map[int]string)}
            state.matrix_layouts[feature.start]="row_major" if feature.kind=="MatrixRowMajor" else "column_major"
        }
    }
    visitor := ast.Visitor{visit=visit, data=&state}
    ast.walk(&visitor, file)
    encoded, json_err := json.marshal(out)
    if json_err != nil { fmt.eprintln(json_err); os.exit(1) }
    return encoded, true
}
