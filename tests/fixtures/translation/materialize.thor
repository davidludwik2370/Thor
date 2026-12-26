package main
import "core:fmt"
rows_for :: proc(n:int)->[][]int {
    rows := make([][]int,2)
    rows[0] = make([]int,1)
    rows[1] = make([]int,1)
    rows[0][0] = n
    rows[1][0] = n+1
    return rows
}
main :: proc(){
    rows := #run rows_for(7)
    rows[0][0] += 10
    fmt.println(rows)
    for row in rows { delete(row) }
    delete(rows)
}
