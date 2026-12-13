package server

import "core:fmt"
import "core:odin/ast"
import "core:path/filepath"
import "core:strings"
import "src:common"
import lexer "thor:tokenizer"

thor_contract_clauses := []struct{name, description:string}{
    {"read", "`.read(xs)` allows reading elements, including through a field such as `.read(p.scores)`. Leave the storage live and do not change its elements through this parameter."},
    {"write", "`.write(xs)` allows reading and modifying elements. Leave the storage live."},
    {"exclusive", "`.exclusive(xs)` borrows a flat slice for reading or writing. No other argument may overlap it. Finish using any exclusive result before accessing its source again."},
    {"consume", "`.consume(xs)` requires a whole owner. Release it on every normal return, or only on the specified result with `if ok` or `if !failed`."},
    {"take", "`.take(data)` transfers the whole input. Release it, return it with .return_owned, or store it with .owns. Add `if ok` or `if !failed` for a conditional transfer."},
    {"owns", "`.owns(list, data)` stores the whole input in a writable slice slot or list. Pair it with `.take(data)` and use the same guard on both. On failure the caller keeps the input."},
    {"drain", "`.drain(rows)` releases each independently owned row exactly once. The caller still owns the outer slice."},
    {"return_view", "`.return_view(xs)` borrows from one input. Use `.return_view(a, b)` for multiple possible sources. Keep every possible source alive through the last use. Never delete the view. With multiple results, name the result first, e.g. `.return_view(part, xs)`. A single record result can also name a field, e.g. `.return_view(result.part, xs)`."},
    {"return_owned", "`.return_owned` transfers a fresh allocation or a whole .take input to the caller. The caller must release it or return ownership. Use `.return_owned(data)` for a named result among several or `.return_owned(result.inner.data)` for a record field."},
}

Thor_Contract_Site :: struct {
    range: common.Range,
    word, prefix, argument_of: string,
    cursor: int,
    needs_dot, guard, second: bool,
    previous, path: []string,
}

// The scanner sees comments and strings as single tokens. Recover even
// from an empty dot or missing argument in an unfinished contract.
thor_contract_site :: proc(document:^Document, position:common.Position) -> (Thor_Contract_Site, bool) {
    src:=document.text[:document.used_text]
    if filepath.ext(document.fullpath)!=".thor" || !strings.contains(string(src),"contract") {return {},false}
    offset,valid:=common.get_absolute_position(position,src)
    if !valid {return {},false}
    cursor:=int(offset)
    first,ok:=thor_attribute_set_at(document,cursor,"contract")
    if !ok {return {},false}
    scanner:lexer.Tokenizer
    lexer.init(&scanner,string(src),document.fullpath,common.parser_warning_handler)
    lexer.seek(&scanner,first)
    dot,argument,second,guard:bool
    path:=make([dynamic]string,context.temp_allocator)
    previous:=make([dynamic]string,context.temp_allocator)
    clause,word:string
    start,end:=cursor,cursor
    for {
        tok:=lexer.scan(&scanner)
        a,b:=tok.pos.offset,tok.pos.offset+len(tok.text)
        if tok.kind==.EOF || a>cursor {break}
        if tok.kind==.Ident && cursor<=b {
            start,end,word=a,b,tok.text
            break
        }
        if a==cursor {break}
        #partial switch tok.kind {
        case .Comment:
            if cursor<b || cursor==b && !strings.has_suffix(tok.text,"*/") {return {},false}
        case .Period: dot=true
        case .Ident:
            if !argument && !guard {clause=tok.text}
            if argument {append(&path,tok.text)}
        case .Open_Paren: argument=true;clear(&path)
        case .Close_Paren: argument=false;clear(&path)
        case .If:
            if clause!="take" && clause!="owns" && clause!="consume" {return {},false}
            guard=true
        case .Not:
            if !guard {return {},false}
        case .Comma:
            if argument {
                if clause!="return_view" && (clause!="owns" || second) {return {},false}
                if clause=="return_view" && len(path)>0 {
                    append(&previous,strings.join(path[:],".",context.temp_allocator))
                }
                clear(&path)
                second=true
            } else {
                dot,clause,second,guard=false,"",false,false
                clear(&previous)
            }
        case: return {},false
        }
    }
    if !guard && !argument && clause!="" {return {},false}
    site:=Thor_Contract_Site{
        range={start=common.get_relative_token_position(start,src,0),end=common.get_relative_token_position(end,src,0)},
        word=word, prefix=string(src[start:cursor]), cursor=cursor,
        needs_dot=!dot, argument_of=argument || guard ? clause : "", guard=guard, second=second,previous=previous[:],path=path[:],
    }
    return site,true
}

thor_contract_slice :: proc(t:^ast.Expr) -> bool {
    if t==nil {return false}
    a,ok:=t.derived.(^ast.Array_Type)
    return ok && a.len==nil && a.elem!=nil && a.tag==nil
}

thor_contract_destination :: proc(t:^ast.Expr) -> bool {
    ptr,ok:=t.derived.(^ast.Pointer_Type)
    if !ok || ptr.elem==nil {return false}
    #partial switch elem in ptr.elem.derived {
    case ^ast.Dynamic_Array_Type: return thor_contract_slice(elem.elem)
    case ^ast.Fixed_Capacity_Dynamic_Array_Type: return thor_contract_slice(elem.elem)
    }
    return thor_contract_slice(ptr.elem)
}

thor_contract_type :: proc(expr:^ast.Expr) -> ^ast.Proc_Type {
    if expr==nil {return nil}
    if lit,ok:=expr.derived.(^ast.Proc_Lit);ok {return lit.type}
    typ,_:=expr.derived.(^ast.Proc_Type)
    return typ
}

thor_contract_multiple :: proc(sig:^ast.Proc_Type) -> bool {
    if sig==nil || sig.results==nil {return false}
    fields:=sig.results.list
    return len(fields)>1 || len(fields)==1 && fields[0]!=nil && len(fields[0].names)>1
}

// Resolve local record names one component at a time. Completion must also
// work on an unfinished selector before the parser can resolve the field.
thor_contract_members :: proc(doc:^Document,t:^ast.Expr) -> ^ast.Field_List {
    if t==nil {return nil}
    base:=t
    args:[]^ast.Expr
    if call,found:=t.derived.(^ast.Call_Expr);found {
        if call.expr==nil {return nil}
        base=call.expr
        args=call.args
    }
    name,ok:=base.derived.(^ast.Ident)
    if !ok {return nil}
    for decl in doc.ast.decls {
        v,found:=decl.derived.(^ast.Value_Decl)
        if !found || len(v.names)!=1 || len(v.values)!=1 || v.values[0]==nil {continue}
        if v.names[0]==nil {continue}
        binding,bound:=v.names[0].derived.(^ast.Ident)
        if !bound || binding.name!=name.name {continue}
        record,is_struct:=v.values[0].derived.(^ast.Struct_Type)
        if !is_struct || record.fields==nil {return nil}
        if record.poly_params==nil {return record.fields}
        // Specialize the completion view without mutating the shared AST.
        types:=make(map[string]^ast.Expr,context.temp_allocator)
        index:=0
        for field in record.poly_params.list {
            if field==nil {return nil}
            for n in field.names {
                if n==nil || index>=len(args) {return nil}
                param,valid:=n.derived.(^ast.Poly_Type)
                if !valid || param.type==nil {return nil}
                types[param.type.name]=args[index]
                index+=1
            }
        }
        if index!=len(args) {return nil}
        result:=new(ast.Field_List,context.temp_allocator)
        result.list=make([]^ast.Field,len(record.fields.list),context.temp_allocator)
        for field,i in record.fields.list {
            if field==nil || field.type==nil {continue}
            result.list[i]=field
            id,plain:=field.type.derived.(^ast.Ident)
            if !plain {continue}
            if actual:=types[id.name]; actual!=nil {
                result.list[i]=new(ast.Field,context.temp_allocator)
                result.list[i]^=field^
                result.list[i].type=actual
            }
        }
        return result
    }
    return nil
}

get_thor_contract_completion :: proc(document:^Document,position:common.Position)->(CompletionList,bool) {
    site,ok:=thor_contract_site(document,position)
    if !ok {return {},false}
    items:=make([dynamic]CompletionItem,context.temp_allocator)
    if site.argument_of!="" {
        for decl in document.ast.decls {
            value,is_value:=decl.derived.(^ast.Value_Decl)
            if !is_value || len(value.values)!=1 || value.values[0]==nil {continue}
            within:=false
            for a in value.attributes {
                if a.pos.offset<=site.cursor && site.cursor<=a.end.offset {within=true;break}
            }
            if !within {continue}
            sig:=thor_contract_type(value.values[0])
            if sig==nil || sig.params==nil {continue}
            fields:=sig.params
            record_result:=sig.results!=nil && len(sig.results.list)==1 && sig.results.list[0]!=nil &&
                thor_contract_members(document,sig.results.list[0].type)!=nil
            named_result:=(thor_contract_multiple(sig) || record_result) && !site.second && (site.argument_of=="return_view" || site.argument_of=="return_owned")
            if named_result {fields=sig.results}
            for part in site.path {
                next:^ast.Field_List
                for f in fields.list {
                    if f==nil {continue}
                    for n in f.names {
                        if n==nil {continue}
                        if id,ok:=n.derived.(^ast.Ident); ok && id.name==part {next=thor_contract_members(document,f.type)}
                    }
                }
                if next==nil {return {},false}
                fields=next
            }
            if site.guard {
                fields=sig.results
                if fields==nil || len(fields.list)!=1 {continue}
            }
            // Distinct records can have a field with the same name as a
            // parameter or a named result. Only suppress an exact source.
            parent:=""
            if len(site.previous)>0 && len(site.path)>0 {
                parent=strings.join(site.path,".",context.temp_allocator)
            }
            for field in fields.list {
                if field==nil || field.type==nil {continue}
                detail:="Slice parameter"
                if site.guard {
                    result,is_name:=field.type.derived.(^ast.Ident)
                    if !is_name || result.name!="bool" || len(field.names)!=1 {continue}
                    detail="Boolean result controlling the transfer"
                } else if record_result && named_result && thor_contract_members(document,field.type)!=nil {
                    detail="Record result with ownership fields"
                } else if named_result {
                    if !thor_contract_slice(field.type) {continue}
                    detail="Slice result"
                } else if site.argument_of!="owns" && thor_contract_members(document,field.type)!=nil {
                    detail="Record with ownership fields"
                } else if thor_contract_destination(field.type) {
                    if !(site.argument_of=="owns" && !site.second || site.argument_of=="write") {continue}
                    detail="Ownership destination"
                } else {
                    if !thor_contract_slice(field.type) || site.argument_of=="owns" && !site.second {continue}
                    array:=field.type.derived.(^ast.Array_Type)
                    rows:=thor_contract_slice(array.elem)
                    if rows && (site.argument_of=="exclusive" || site.argument_of=="return_view" || site.argument_of=="take" || site.argument_of=="owns") || !rows && site.argument_of=="drain" {continue}
                }
                for name in field.names {
                    if name==nil {continue}
                    id,is_id:=name.derived.(^ast.Ident)
                    if !is_id {continue}
                    if id.name=="_" || !strings.has_prefix(id.name,site.prefix) {continue}
                    source:=parent=="" ? id.name : fmt.tprintf("%s.%s",parent,id.name)
                    used:=false
                    for old in site.previous {
                        if old==source {used=true;break}
                    }
                    if used {continue}
                    append(&items,CompletionItem{label=id.name,kind=.Variable,detail=detail,
                        textEdit=TextEdit{range=site.range,newText=id.name}})
                }
            }
        }
    } else {
        for option in thor_contract_clauses {
            if !strings.has_prefix(option.name,site.prefix) {continue}
            text:=site.needs_dot ? fmt.tprintf(".%s",option.name) : option.name
            append(&items,CompletionItem{label=option.name,kind=.EnumMember,detail="Thor ownership contract",
                documentation=MarkupContent{kind="markdown",value=option.description},
                textEdit=TextEdit{range=site.range,newText=text},sortText=option.name})
        }
    }
    return {items=items[:],isIncomplete=true},true
}

get_thor_contract_hover :: proc(document:^Document,position:common.Position)->(Hover,bool) {
    site,ok:=thor_contract_site(document,position)
    if !ok || site.needs_dot || site.argument_of!="" {return {},false}
    for option in thor_contract_clauses {
        if option.name==site.word {
            return {contents={kind="markdown",value=option.description},range=site.range},true
        }
    }
    return {},false
}

// Clause arguments are formal names, even though their source position
// precedes the procedure declaration. Keep navigation and file-wide reference
// collection on the same binding so a global rename cannot edit a contract.
thor_contract_set :: proc(elem:^ast.Expr) -> ^ast.Comp_Lit {
    if elem==nil {return nil}
    field,ok:=elem.derived.(^ast.Field_Value)
    if !ok || field.field==nil || field.value==nil {return nil}
    key,is_id:=field.field.derived.(^ast.Ident)
    if !is_id || key.name!="contract" {return nil}
    set,_:=field.value.derived.(^ast.Comp_Lit)
    return set
}

Thor_Contract_Binding :: struct {
    arg, formal: ^ast.Ident,
}

thor_contract_binding :: proc(expr:^ast.Expr, fields:^ast.Field_List) -> Thor_Contract_Binding {
    if expr==nil || fields==nil {return {}}
    expr:=expr
    for {
        selector,ok:=expr.derived.(^ast.Selector_Expr)
        if !ok || selector.expr==nil {break}
        expr=selector.expr
    }
    actual,ok:=expr.derived.(^ast.Ident)
    if !ok || actual.name=="_" {return {}}
    for field in fields.list {
        if field==nil {continue}
        for name in field.names {
            if name==nil {continue}
            if id,valid:=name.derived.(^ast.Ident);valid && id.name==actual.name {return {actual,id}}
        }
    }
    return {}
}

// Resolve every positional parameter and at most one named result. Bind the
// condition against the results even if a package declaration shares its name.
thor_contract_bindings :: proc(decl:^ast.Value_Decl, entry:^ast.Expr) -> (bindings:[]Thor_Contract_Binding) {
    if decl==nil || entry==nil || len(decl.values)!=1 || decl.values[0]==nil {return}
    sig:=thor_contract_type(decl.values[0])
    if sig==nil {return}
    result:^ast.Expr
    clause:=entry
    if guard,ok:=entry.derived.(^ast.Binary_Expr); ok && guard.op.kind==.If {
        clause=guard.left
        if clause==nil || guard.right==nil {return}
        key:=guard.right
        if negated,neg:=key.derived.(^ast.Unary_Expr); neg && negated.op.kind==.Not {
            key=negated.expr
        }
        result=key
    }
    call,is_call:=clause.derived.(^ast.Call_Expr)
    if !is_call {return}
    bindings=make([]Thor_Contract_Binding,len(call.args)+(result!=nil ? 1 : 0),context.temp_allocator)
    if result!=nil {bindings[len(call.args)]=thor_contract_binding(result,sig.results)}
    first_result:=false
    if call.expr!=nil && len(call.args)>0 && (thor_contract_multiple(sig) ||
        thor_contract_binding(call.args[0],sig.results).formal!=nil) {
        if op,ok:=call.expr.derived.(^ast.Implicit_Selector_Expr); ok && op.field!=nil {
            first_result=op.field.name=="return_owned" || op.field.name=="return_view"
        }
    }
    for expr,i in call.args {
        bindings[i]=thor_contract_binding(expr,i==0 && first_result ? sig.results : sig.params)
    }
    return
}

thor_contract_redirect :: proc(decl:^ast.Stmt, attr:^ast.Attribute, ctx:^DocumentPositionContext) -> bool {
    value,ok:=decl.derived.(^ast.Value_Decl)
    if !ok || filepath.ext(ctx.file.fullpath)!=".thor" {return false}
    for elem in attr.elems {
        set:=thor_contract_set(elem)
        if set==nil {continue}
        for entry in set.elems {
            for binding in thor_contract_bindings(value,entry) {
                arg, formal := binding.arg, binding.formal
                if arg!=nil && position_in_node(arg,ctx.position) {
                    ctx.position=formal.pos.offset
                    ctx.line=formal.pos.line-1
                    get_document_position(decl,ctx)
                    return true
                }
            }
        }
    }
    return false
}
