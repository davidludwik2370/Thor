"""Reference algebra for the Rust permission protocol."""
from dataclasses import dataclass, field
import hashlib
import json


@dataclass(frozen=True)
class Access:
    proc: object
    index: int
    path: tuple = ()
    aspect: str = 'borrowed'

    def step(self, operation, aspect=None):
        return Access(self.proc,self.index,(*self.path,operation),aspect or self.aspect)

    @property
    def key(self):
        identity=repr((str(self.proc.source.path),self.proc.start,self.index,self.path,self.aspect)).encode()
        return 'p'+str(self.index)+'_'+hashlib.sha256(identity).hexdigest()[:16]


@dataclass(frozen=True)
class Permission:
    kind: str
    args: tuple = ()

    def __bool__(self):return self!=OWNED

    def order(self):
        if self.kind=='access':
            access=self.args[0]
            return (self.kind,str(access.proc.source.path),access.proc.start,access.index,access.path,access.aspect)
        if self.kind=='type':
            trait,node=self.args
            return (self.kind,trait,str(node.source.path),node.start,node.end)
        return (self.kind,tuple(part.order() if isinstance(part,Permission) else str(part) for part in self.args))

    def __or__(self,other):
        other=permission(other)
        if self==READONLY or other==READONLY:return READONLY
        if self==OWNED:return other
        if other==OWNED or self==other:return self
        parts=set(self.args if self.kind=='or' else (self,))
        parts.update(other.args if other.kind=='or' else (other,))
        return Permission('or',tuple(sorted(parts,key=lambda part:part.order())))

    def __and__(self,other):
        other=permission(other)
        if self==OWNED or other==OWNED:return OWNED
        if self==READONLY:return other
        if other==READONLY or self==other:return self
        return Permission('and',(self,other))

    def project(self,step,aspect=None):
        if self.kind=='access':
            if len(self.args[0].path)>=24:return READONLY
            return Permission('access',(self.args[0].step(step,aspect),))
        if self.kind=='or':
            result=OWNED
            for part in self.args:result|=part.project(step,aspect)
            return result
        return self

    def accesses(self):
        if self.kind=='access':return {self.args[0]}
        return {access for part in self.args if isinstance(part,Permission) for access in part.accesses()}

    def substitute(self,resolve):
        if self.kind=='access':return resolve(self.args[0])
        if self.kind in {'or','and'}:
            result=OWNED if self.kind=='or' else READONLY
            for part in self.args:
                value=part.substitute(resolve)
                result=result|value if self.kind=='or' else result&value
            return result
        return self

    def render(self,purity,source):
        if self.kind=='constant':return str(self.args[0]).lower()
        if self.kind=='access':
            source.needs_intrinsics=True
            key=json.dumps(self.args[0].key)
            return f'({source.prefix}meta.type_field_type({purity.calls.ownership_type},{key})==[0]bool)'
        if self.kind in {'or','and'}:
            operator=' || ' if self.kind=='or' else ' && '
            return '('+operator.join(part.render(purity,source) for part in self.args)+')'
        if self.kind=='type':
            trait,node=self.args
            source.needs_intrinsics=True
            value=node.source.render(node)
            typ=f'type_of({value})';meta=source.prefix+'meta'
            if trait=='pointer':return f'{meta}.type_is_pointer({typ})'
            if trait=='sequence':return f'({meta}.type_is_slice({typ}) || {meta}.type_is_dynamic_array({typ}) || {meta}.type_is_string({typ}))'
            if trait in {'big','not-big'}:
                big=source.big.module();test=f'({typ}=={big}.Integer || {typ}=={big}.Rational)'
                return '!'+test if trait=='not-big' else test
        raise RuntimeError('Unknown pure storage permission')


OWNED=Permission('constant',(False,))
READONLY=Permission('constant',(True,))


def permission(value):return value if isinstance(value,Permission) else READONLY if value else OWNED
