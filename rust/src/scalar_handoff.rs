// Generated from proofs/ThorHandoffRust.lean. Compare only. Never publish this vector.
use super::{admissible, capture, text};

pub(in super::super) fn directory_expected(raw: &[u8], library: bool, digest: &str) -> Option<Vec<u8>> {
    if raw.len() > 65536 {
        return None;
    }
    let file = capture(raw, library)?;
    if !admissible(&file, library) || text(&file, library, false) != raw {
        return None;
    }
    let mut name = format!("__thor_{}_", &digest[..12]);
    while raw.windows(name.len()).any(|w| w == name.as_bytes()) {
        name.push_str("x_");
    }
    let prefix = name.as_bytes();
    let qualified = file.param == b"type_of" || file.symbol == b"type_of"
        || file.steps.iter().any(|step| step.id == b"type_of");
    let odin = true;
    let mut out = Vec::new();
    out.extend_from_slice(b"package ");
    out.extend_from_slice(file.pkg);
    out.extend_from_slice(if library { b"\n@(export)\n" } else { b"\n" });
    out.extend_from_slice(file.symbol);
    out.extend_from_slice(if odin { b" :: proc(" } else { b" :: fn(" });
    out.extend_from_slice(file.param);
    out.extend_from_slice(b": int) -> int {\n");
    out.extend_from_slice(prefix);
    out.extend_from_slice(b"pure_validate_4f53cda18c2baa0c(");
    if qualified {
        out.extend_from_slice(prefix);
        out.extend_from_slice(b"builtin.");
    }
    out.extend_from_slice(b"type_of(");
    out.extend_from_slice(file.param);
    out.extend_from_slice(b"),false");
    out.extend_from_slice(b",true,false,0,\" [");
    out.extend_from_slice(prefix);
    out.extend_from_slice(b"pure_type_site_");
    out.extend_from_slice(if library { b"5_10]\")\n\n" } else { b"3_8]\")\n\n" });
    out.extend_from_slice(prefix);
    out.extend_from_slice(b"pure_validate_4f53cda18c2baa0c(");
    out.extend_from_slice(b"int,true");
    out.extend_from_slice(b",true,false,0,\" [");
    out.extend_from_slice(prefix);
    out.extend_from_slice(b"pure_type_site_");
    out.extend_from_slice(if library { b"5_13]\")\n\n" } else { b"3_11]\")\n\n" });
    let mut prev = file.param;
    for step in &file.steps {
        out.extend_from_slice(b"    ");
        out.extend_from_slice(step.id);
        out.extend_from_slice(if odin { b" := " } else { b" :> " });
        out.extend_from_slice(step.value);
        out.extend_from_slice(&[32, step.op, 32]);
        out.extend_from_slice(prev);
        out.extend_from_slice(b"\n");
        prev = step.id;
    }
    out.extend_from_slice(if odin { b"    return " } else { b"    " });
    out.extend_from_slice(prev);
    out.extend_from_slice(if library { b"\n}\n" } else { b"\n}\nmain :: proc() {}\n" });
    out.extend_from_slice(b"\n");
    const PARTS: &[&[u8]] = &[
        b"@(private=\"file\")\n",
        b"pure_validate_4f53cda18c2baa0c_mode::proc \"contextless\"($T:typeid,$Result:",
        b"builtin.bool,$Allow_Owned:",
        b"builtin.bool,$Allow_Refs:",
        b"builtin.bool,$Depth:",
        b"builtin.int,$Site:",
        b"builtin.string,$Mode:",
        b"builtin.int){\nwhen Mode==3 && (",
        b"meta.type_is_slice(T)||",
        b"meta.type_is_dynamic_array(T)||",
        b"meta.type_is_fixed_capacity_dynamic_array(T)||",
        b"meta.type_is_string(T)||",
        b"meta.type_is_pointer(T)||",
        b"meta.type_is_multi_pointer(T)||",
        b"meta.type_is_proc(T)||",
        b"meta.type_is_map(T)||",
        b"meta.type_is_cstring(T)||",
        b"meta.type_is_cstring16(T)||",
        b"meta.type_is_string16(T)||T==",
        b"builtin.rawptr||T==",
        b"builtin.any||T==typeid){#panic(\"Pure code cannot expose reference-containing padded records through value expansion; access named fields directly.\"+Site)} else when Mode!=0 && (",
        b"meta.type_is_pointer(T)||",
        b"meta.type_is_multi_pointer(T)||",
        b"meta.type_is_proc(T)||",
        b"meta.type_is_map(T)||",
        b"meta.type_is_cstring(T)||",
        b"meta.type_is_cstring16(T)||",
        b"meta.type_is_string16(T)||T==",
        b"builtin.rawptr||T==",
        b"builtin.any||T==typeid){#panic((\"Pure code cannot convert values to pointers, procedure values, any or runtime type identities.\" when Mode==1 else \"Pure code cannot observe pointer identities or convert pointers to numeric values.\")+Site)} else when Depth>24{#panic(\"Pure functions do not support recursive reference-containing types or value nesting deeper than 24 levels\"+Site)} else when Allow_Refs && ",
        b"meta.type_is_pointer(T) && T!=",
        b"builtin.rawptr{",
        b"pure_validate_4f53cda18c2baa0c_mode(",
        b"meta.type_elem_type(T),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)} else when Allow_Refs && ",
        b"meta.type_is_fixed_capacity_dynamic_array(T){",
        b"pure_validate_4f53cda18c2baa0c_mode(",
        b"meta.type_elem_type(T),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)} else when Result && ",
        b"meta.type_is_fixed_capacity_dynamic_array(T){",
        b"pure_validate_4f53cda18c2baa0c_mode(",
        b"meta.type_elem_type(T),true,false,false,Depth+1,Site,4)} else when ",
        b"meta.type_is_dynamic_array(T){when Result && !Allow_Owned{#panic(\"Contextless compile-time procedures cannot return dynamic arrays; use fn or a contextful proc\"+Site)}else when Result || Allow_Refs{",
        b"pure_validate_4f53cda18c2baa0c_mode(",
        b"meta.type_elem_type(T),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)}else{",
        b"pure.validate(T,false,Depth,Site)}} else when Mode==0 && ",
        b"meta.type_is_proc(T){} else when ",
        b"meta.type_is_struct(T) && ",
        b"builtin.len(",
        b"builtin.type_of(",
        b"pure.soa_shape(T)))>0{Shape::",
        b"builtin.type_of(",
        b"pure.soa_shape(T));when ",
        b"builtin.len(Shape)>1 && Mode!=0{#panic(\"Pure code cannot expose SOA column addresses.\"+Site)}else when ",
        b"builtin.len(Shape)>1 && Result && !Allow_Owned{#panic(\"SOA slice results require a caller allocator.\"+Site)}else when ",
        b"builtin.len(Shape)==3 && !Result && !Allow_Refs{#panic(\"Pass a slice view of the dynamic SOA to this fn.\"+Site)}else{",
        b"pure_validate_4f53cda18c2baa0c_mode(",
        b"meta.type_elem_type(Shape),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)}} else when ",
        b"meta.type_is_struct(T){",
        b"pure_validate_4f53cda18c2baa0c_mode_record(T,Result,Allow_Owned,Allow_Refs,Depth,Site,Mode)} else when ",
        b"meta.type_is_array(T)||",
        b"meta.type_is_enumerated_array(T)||",
        b"meta.type_is_slice(T){when Result && !Allow_Owned && ",
        b"meta.type_is_slice(T){#panic(\"Contextless compile-time procedures cannot return strings/slices; use fn or a contextful proc\"+Site)}else{",
        b"pure_validate_4f53cda18c2baa0c_mode(",
        b"meta.type_elem_type(T),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)}} else when ",
        b"meta.type_is_union(T){",
        b"pure_validate_4f53cda18c2baa0c_mode_union(T,Result,Allow_Owned,Allow_Refs,Depth,0,Site,Mode)} else{",
        b"pure.validate(T,Result && !Allow_Owned,Depth,Site)}\n}\n@(private=\"file\")\n",
        b"pure_validate_4f53cda18c2baa0c_mode_union::proc \"contextless\"($T:typeid,$Result:",
        b"builtin.bool,$Allow_Owned:",
        b"builtin.bool,$Allow_Refs:",
        b"builtin.bool,$Depth:",
        b"builtin.int,$Index:",
        b"builtin.int,$Site:",
        b"builtin.string,$Mode:",
        b"builtin.int){when Index<",
        b"meta.type_union_variant_count(T){",
        b"pure_validate_4f53cda18c2baa0c_mode(",
        b"meta.type_variant_type_of(T,Index),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode);",
        b"pure_validate_4f53cda18c2baa0c_mode_union(T,Result,Allow_Owned,Allow_Refs,Depth,Index+1,Site,Mode)}}\n\n@(private=\"file\")\n",
        b"pure_validate_4f53cda18c2baa0c_mode_record::proc \"contextless\"($T:typeid,$Result:",
        b"builtin.bool,$Allow_Owned:",
        b"builtin.bool,$Allow_Refs:",
        b"builtin.bool,$Depth:",
        b"builtin.int,$Site:",
        b"builtin.string,$Mode:",
        b"builtin.int){\nwhen ",
        b"meta.type_struct_field_count(T)!=(0){\n",
        b"pure_validate_4f53cda18c2baa0c_modepadding_types::struct{value:(",
        b"builtin.type_of(",
        b"builtin.compress_values(",
        b"builtin.expand_values(T{}))) when ",
        b"meta.type_struct_field_count(T)>0 else struct{})}\n",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0::struct{value:((",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_types,\"value\") when ",
        b"meta.type_struct_field_count(T)==1 else (",
        b"meta.type_elem_type(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_types,\"value\")) when ",
        b"meta.type_is_array(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_types,\"value\")) else ",
        b"meta.type_field_type(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_types,\"value\"),\"v0\"))) when ",
        b"meta.type_struct_field_count(T)>0 else struct{})}\n",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0_base::struct{value:(",
        b"meta.type_elem_type(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\")) when ",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\")!=",
        b"builtin.rawptr && ",
        b"meta.type_is_pointer(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\")) else ",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\"))}\n",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0_using::struct{value:(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\") when ",
        b"meta.type_is_struct(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0_base,\"value\")) || ",
        b"meta.type_is_bit_field(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0_base,\"value\")) || (",
        b"builtin.len(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0_base,\"value\"))<=4 when ",
        b"meta.type_is_array(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0_base,\"value\")) else false) else struct{})}\n",
        b"pure_validate_4f53cda18c2baa0c_modepadding_count::(1 when (",
        b"meta.type_base_type(T)==struct #align(",
        b"builtin.align_of(T)){using _:",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0_using,\"value\") } when ",
        b"meta.type_struct_field_count(T)==1 else false) else 0)\nwhen ",
        b"meta.type_struct_field_count(T)!=(0)+",
        b"pure_validate_4f53cda18c2baa0c_modepadding_count{#panic(\"Pure record fields could not be fully resolved\"+Site)}when Mode!=0 && ",
        b"meta.type_struct_field_count(T)>0{",
        b"pure_validate_4f53cda18c2baa0c_mode(",
        b"meta.type_field_type(",
        b"pure_validate_4f53cda18c2baa0c_modepadding_type_0,\"value\"),Result,Allow_Owned,Allow_Refs,Depth+1,Site,Mode)}\n}\nwhen 0>1{#panic(\"Raw-union storage cannot be proved pure: overlapping fields in a raw-union\"+Site)}else{\n}\n}\n\n@(private=\"file\")\n",
        b"pure_validate_4f53cda18c2baa0c::proc \"contextless\"($T:typeid,$Result:",
        b"builtin.bool,$Allow_Owned:",
        b"builtin.bool,$Allow_Refs:",
        b"builtin.bool,$Depth:",
        b"builtin.int,$Site:",
        b"builtin.string){",
        b"pure_validate_4f53cda18c2baa0c_mode(T,Result,Allow_Owned,Allow_Refs,Depth,Site,0)}",
    ];
    for (i, part) in PARTS.iter().enumerate() {
        if i != 0 {
            out.extend_from_slice(prefix);
        }
        out.extend_from_slice(part);
    }
    out.extend_from_slice(b"\n");
    out.extend_from_slice(b"\nimport ");
    out.extend_from_slice(prefix);
    out.extend_from_slice(b"meta \"base:intrinsics\"");
    out.extend_from_slice(b"\n");
    out.extend_from_slice(b"\nimport ");
    out.extend_from_slice(prefix);
    out.extend_from_slice(b"builtin \"base:builtin\"");
    out.extend_from_slice(b"\n");
    out.extend_from_slice(b"\nimport ");
    out.extend_from_slice(prefix);
    out.extend_from_slice(b"pure \"__thor_runtime:pure\"");
    out.extend_from_slice(b"\n");
    Some(out)
}
