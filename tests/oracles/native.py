def declared_names(raw):
    """Permissive declaration-file index, with strings/comments excluded."""
    import re
    text=raw.decode() if isinstance(raw,bytes) else raw
    ident=re.compile(r'(?:[^\W\d]|_)\w*');names=set();i=0;pending=None
    while i<len(text):
        if text.startswith('//',i):
            end=text.find('\n',i);i=len(text) if end<0 else end;continue
        if text.startswith('/*',i):
            i+=2;depth=1
            while i<len(text) and depth:
                if text.startswith('/*',i):depth+=1;i+=2
                elif text.startswith('*/',i):depth-=1;i+=2
                else:i+=1
            continue
        if text[i] in {'"',"'",'`'}:
            pending=None
            quote=text[i];i+=1
            while i<len(text):
                char=text[i];i+=1
                if char==quote:break
                if char=='\\' and quote!='`' and i<len(text):i+=1
            continue
        match=ident.match(text,i)
        if match:
            pending=match.group()
            i=match.end()
        else:
            if text[i] in ':,' and pending:names.add(pending)
            if not text[i].isspace():pending=None
            i+=1
    return names
