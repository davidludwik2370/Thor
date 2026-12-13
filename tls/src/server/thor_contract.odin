package server

import "core:fmt"
import "core:odin/ast"
import "core:path/filepath"
import "core:strings"
import "src:common"
import lexer "thor:tokenizer"

thor_contract_clauses := []struct{name, description:string}{
    {"read", "`.read(xs)` allows reading elements. Leave the storage live and do not change its elements through this parameter."},
    {"write", "`.write(xs)` allows reading and modifying elements. Leave the storage live."},
    {"exclusive", "`.exclusive(xs)` borrows a flat slice for reading or writing. No other argument may overlap it. Finish using any exclusive result before accessing its source again."},
    {"consume", "`.consume(xs)` requires a whole owner. Release it on every normal return, or only on the specified result with `if ok` or `if !failed`."},
    {"take", "`.take(data)` transfers the whole input. Release it, return it with .return_owned, or store it with .owns. Add `if ok` or `if !failed` for a conditional transfer."},
    {"owns", "`.owns(list, data)` stores the whole input in a writable slice slot or list. Pair it with `.take(data)` and use the same guard on both. On failure the caller keeps the input."},
    {"drain", "`.drain(rows)` releases each independently owned row exactly once. The caller still owns the outer slice."},
    {"return_view", "`.return_view(xs)` borrows from one input. Use `.return_view(a, b)` for multiple possible sources. Keep every possible source alive through the last use. Never delete the view."},
    {"return_owned", "`.return_owned` transfers a fresh allocation or a whole .take input to the caller. The caller must release it or return ownership."},
}

Thor_Contract_Site :: struct {
    range: common.Range,
    word, prefix, argument_of: string,
    cursor: int,
    needs_dot, guard, second: bool,
    previous: []string,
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
            if argument && clause=="return_view" {append(&previous,tok.text)}
        case .Open_Paren: argument=true
        case .Close_Paren: argument=false
        case .If:
            if clause!="take" && clause!="owns" && clause!="consume" {return {},false}
            guard=true
        case .Not:
            if !guard {return {},false}
        case .Comma:
            if argument {
                if clause!="return_view" && (clause!="owns" || second) {return {},false}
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
        needs_dot=!dot, argument_of=argument || guard ? clause : "", guard=guard, second=second,previous=previous[:],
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
            literal,is_proc:=value.values[0].derived.(^ast.Proc_Lit)
            if !is_proc || literal.type==nil || literal.type.params==nil {continue}
            fields:=literal.type.params
            if site.guard {
                fields=literal.type.results
                if fields==nil || len(fields.list)!=1 {continue}
            }
            for field in fields.list {
                if field==nil || field.type==nil {continue}
                detail:="Slice parameter"
                if site.guard {
                    result,is_name:=field.type.derived.(^ast.Ident)
                    if !is_name || result.name!="bool" || len(field.names)!=1 {continue}
                    detail="Boolean result controlling the transfer"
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
                    used:=false
                    for old in site.previous {
                        if old==id.name {used=true;break}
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
    literal,is_proc:=decl.values[0].derived.(^ast.Proc_Lit)
    if !is_proc || literal.type==nil {return}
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
    if result!=nil {bindings[len(call.args)]=thor_contract_binding(result,literal.type.results)}
    for expr,i in call.args {
        bindings[i]=thor_contract_binding(expr,literal.type.params)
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
