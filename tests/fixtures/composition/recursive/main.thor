package main
Node :: struct($T: typeid) { next:^Node(T), value:T }
IntNode :: Node(int)
RealNode :: Node(f64)
main :: proc() {
    n := IntNode{value=5}
    if n.value != 5 { panic("n") }
}
