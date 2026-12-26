package main
import "core:fmt"
main :: proc() {
    fmt.println(f"{Integer(1):m} {Integer(1023):M} {Integer(1024):#M} {Integer(-1536):.1m}")
    fmt.println(f"{Integer(1208925819614629174706176):M} {Integer(1237940039285380274899124224):#,M}")
}
