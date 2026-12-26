-- Generated with python3 tools/translation_alphabet.py --write.
-- Closed code point intervals. 1 is a letter or underscore, 2 a digit.
namespace ThorFrontAlphabet

inductive Tree where
  | empty
  | node (lo hi kind : Nat) (left right : Tree)

def table : Tree :=
  (.node 43714 43714 1
  (.node 4348 4680 1
   (.node 2768 2768 1
    (.node 1994 2026 1
     (.node 910 929 1
      (.node 710 721 1
       (.node 181 181 1
        (.node 97 122 1
         (.node 65 90 1 (.node 48 57 2 .empty .empty) (.node 95 95 1 .empty .empty))
         (.node 178 179 2 (.node 170 170 1 .empty .empty) .empty))
        (.node 192 214 1
         (.node 186 186 1 (.node 185 185 2 .empty .empty) .empty)
         (.node 248 705 1 (.node 216 246 1 .empty .empty) .empty)))
       (.node 886 887 1
        (.node 750 750 1
         (.node 748 748 1 (.node 736 740 1 .empty .empty) .empty)
         (.node 880 884 1 (.node 837 837 1 .empty .empty) .empty))
        (.node 902 902 1
         (.node 895 895 1 (.node 890 893 1 .empty .empty) .empty)
         (.node 908 908 1 (.node 904 906 1 .empty .empty) .empty))))
      (.node 1649 1747 1
       (.node 1376 1416 1
        (.node 1162 1327 1
         (.node 1015 1153 1 (.node 931 1013 1 .empty .empty) .empty)
         (.node 1369 1369 1 (.node 1329 1366 1 .empty .empty) .empty))
        (.node 1568 1610 1
         (.node 1519 1522 1 (.node 1488 1514 1 .empty .empty) .empty)
         (.node 1646 1647 1 (.node 1632 1641 2 .empty .empty) .empty)))
       (.node 1791 1791 1
        (.node 1774 1775 1
         (.node 1765 1766 1 (.node 1749 1749 1 .empty .empty) .empty)
         (.node 1786 1788 1 (.node 1776 1785 2 .empty .empty) .empty))
        (.node 1869 1957 1
         (.node 1810 1839 1 (.node 1808 1808 1 .empty .empty) .empty)
         (.node 1984 1993 2 (.node 1969 1969 1 .empty .empty) .empty)))))
     (.node 2510 2510 1
      (.node 2365 2365 1
       (.node 2112 2136 1
        (.node 2074 2074 1
         (.node 2042 2042 1 (.node 2036 2037 1 .empty .empty) (.node 2048 2069 1 .empty .empty))
         (.node 2088 2088 1 (.node 2084 2084 1 .empty .empty) .empty))
        (.node 2185 2191 1
         (.node 2160 2183 1 (.node 2144 2154 1 .empty .empty) .empty)
         (.node 2308 2361 1 (.node 2208 2249 1 .empty .empty) .empty)))
       (.node 2447 2448 1
        (.node 2406 2415 2
         (.node 2392 2401 1 (.node 2384 2384 1 .empty .empty) .empty)
         (.node 2437 2444 1 (.node 2417 2432 1 .empty .empty) .empty))
        (.node 2482 2482 1
         (.node 2474 2480 1 (.node 2451 2472 1 .empty .empty) .empty)
         (.node 2493 2493 1 (.node 2486 2489 1 .empty .empty) .empty))))
      (.node 2616 2617 1
       (.node 2565 2570 1
        (.node 2534 2543 2
         (.node 2527 2529 1 (.node 2524 2525 1 .empty .empty) .empty)
         (.node 2556 2556 1 (.node 2544 2545 1 .empty .empty) .empty))
        (.node 2602 2608 1
         (.node 2579 2600 1 (.node 2575 2576 1 .empty .empty) .empty)
         (.node 2613 2614 1 (.node 2610 2611 1 .empty .empty) .empty)))
       (.node 2703 2705 1
        (.node 2662 2671 2
         (.node 2654 2654 1 (.node 2649 2652 1 .empty .empty) .empty)
         (.node 2693 2701 1 (.node 2674 2676 1 .empty .empty) .empty))
        (.node 2738 2739 1
         (.node 2730 2736 1 (.node 2707 2728 1 .empty .empty) .empty)
         (.node 2749 2749 1 (.node 2741 2745 1 .empty .empty) .empty))))))
    (.node 3346 3386 1
     (.node 3024 3024 1
      (.node 2918 2927 2
       (.node 2858 2864 1
        (.node 2821 2828 1
         (.node 2790 2799 2 (.node 2784 2785 1 .empty .empty) (.node 2809 2809 1 .empty .empty))
         (.node 2835 2856 1 (.node 2831 2832 1 .empty .empty) .empty))
        (.node 2877 2877 1
         (.node 2869 2873 1 (.node 2866 2867 1 .empty .empty) .empty)
         (.node 2911 2913 1 (.node 2908 2909 1 .empty .empty) .empty)))
       (.node 2969 2970 1
        (.node 2949 2954 1
         (.node 2947 2947 1 (.node 2929 2929 1 .empty .empty) .empty)
         (.node 2962 2965 1 (.node 2958 2960 1 .empty .empty) .empty))
        (.node 2979 2980 1
         (.node 2974 2975 1 (.node 2972 2972 1 .empty .empty) .empty)
         (.node 2990 3001 1 (.node 2984 2986 1 .empty .empty) .empty))))
      (.node 3205 3212 1
       (.node 3133 3133 1
        (.node 3086 3088 1
         (.node 3077 3084 1 (.node 3046 3055 2 .empty .empty) .empty)
         (.node 3114 3129 1 (.node 3090 3112 1 .empty .empty) .empty))
        (.node 3168 3169 1
         (.node 3164 3165 1 (.node 3160 3162 1 .empty .empty) .empty)
         (.node 3200 3200 1 (.node 3174 3183 2 .empty .empty) .empty)))
       (.node 3292 3294 1
        (.node 3242 3251 1
         (.node 3218 3240 1 (.node 3214 3216 1 .empty .empty) .empty)
         (.node 3261 3261 1 (.node 3253 3257 1 .empty .empty) .empty))
        (.node 3313 3314 1
         (.node 3302 3311 2 (.node 3296 3297 1 .empty .empty) .empty)
         (.node 3342 3344 1 (.node 3332 3340 1 .empty .empty) .empty)))))
     (.node 3776 3780 1
      (.node 3585 3632 1
       (.node 3461 3478 1
        (.node 3423 3425 1
         (.node 3406 3406 1 (.node 3389 3389 1 .empty .empty) (.node 3412 3414 1 .empty .empty))
         (.node 3450 3455 1 (.node 3430 3439 2 .empty .empty) .empty))
        (.node 3517 3517 1
         (.node 3507 3515 1 (.node 3482 3505 1 .empty .empty) .empty)
         (.node 3558 3567 2 (.node 3520 3526 1 .empty .empty) .empty)))
       (.node 3718 3722 1
        (.node 3664 3673 2
         (.node 3648 3654 1 (.node 3634 3635 1 .empty .empty) .empty)
         (.node 3716 3716 1 (.node 3713 3714 1 .empty .empty) .empty))
        (.node 3751 3760 1
         (.node 3749 3749 1 (.node 3724 3747 1 .empty .empty) .empty)
         (.node 3773 3773 1 (.node 3762 3763 1 .empty .empty) .empty))))
      (.node 4176 4181 1
       (.node 3904 3911 1
        (.node 3804 3807 1
         (.node 3792 3801 2 (.node 3782 3782 1 .empty .empty) .empty)
         (.node 3872 3881 2 (.node 3840 3840 1 .empty .empty) .empty))
        (.node 4096 4138 1
         (.node 3976 3980 1 (.node 3913 3948 1 .empty .empty) .empty)
         (.node 4160 4169 2 (.node 4159 4159 1 .empty .empty) .empty)))
       (.node 4238 4238 1
        (.node 4197 4198 1
         (.node 4193 4193 1 (.node 4186 4189 1 .empty .empty) .empty)
         (.node 4213 4225 1 (.node 4206 4208 1 .empty .empty) .empty))
        (.node 4295 4295 1
         (.node 4256 4293 1 (.node 4240 4249 2 .empty .empty) .empty)
         (.node 4304 4346 1 (.node 4301 4301 1 .empty .empty) .empty)))))))
   (.node 8455 8455 1
    (.node 6784 6793 2
     (.node 5888 5905 1
      (.node 4824 4880 1
       (.node 4752 4784 1
        (.node 4698 4701 1
         (.node 4688 4694 1 (.node 4682 4685 1 .empty .empty) (.node 4696 4696 1 .empty .empty))
         (.node 4746 4749 1 (.node 4704 4744 1 .empty .empty) .empty))
        (.node 4800 4800 1
         (.node 4792 4798 1 (.node 4786 4789 1 .empty .empty) .empty)
         (.node 4808 4822 1 (.node 4802 4805 1 .empty .empty) .empty)))
       (.node 5112 5117 1
        (.node 4969 4977 2
         (.node 4888 4954 1 (.node 4882 4885 1 .empty .empty) .empty)
         (.node 5024 5109 1 (.node 4992 5007 1 .empty .empty) .empty))
        (.node 5761 5786 1
         (.node 5743 5759 1 (.node 5121 5740 1 .empty .empty) .empty)
         (.node 5873 5880 1 (.node 5792 5866 1 .empty .empty) .empty))))
      (.node 6279 6312 1
       (.node 6103 6103 1
        (.node 5984 5996 1
         (.node 5952 5969 1 (.node 5919 5937 1 .empty .empty) .empty)
         (.node 6016 6067 1 (.node 5998 6000 1 .empty .empty) .empty))
        (.node 6160 6169 2
         (.node 6112 6121 2 (.node 6108 6108 1 .empty .empty) .empty)
         (.node 6272 6276 1 (.node 6176 6264 1 .empty .empty) .empty)))
       (.node 6512 6516 1
        (.node 6400 6430 1
         (.node 6320 6389 1 (.node 6314 6314 1 .empty .empty) .empty)
         (.node 6480 6509 1 (.node 6470 6479 2 .empty .empty) .empty))
        (.node 6608 6618 2
         (.node 6576 6601 1 (.node 6528 6571 1 .empty .empty) .empty)
         (.node 6688 6740 1 (.node 6656 6678 1 .empty .empty) .empty)))))
     (.node 7968 8005 1
      (.node 7248 7257 2
       (.node 7086 7087 1
        (.node 6981 6988 1
         (.node 6823 6823 1 (.node 6800 6809 2 .empty .empty) (.node 6917 6963 1 .empty .empty))
         (.node 7043 7072 1 (.node 6992 7001 2 .empty .empty) .empty))
        (.node 7168 7203 1
         (.node 7098 7141 1 (.node 7088 7097 2 .empty .empty) .empty)
         (.node 7245 7247 1 (.node 7232 7241 2 .empty .empty) .empty)))
       (.node 7406 7411 1
        (.node 7312 7354 1
         (.node 7296 7306 1 (.node 7258 7293 1 .empty .empty) .empty)
         (.node 7401 7404 1 (.node 7357 7359 1 .empty .empty) .empty))
        (.node 7424 7615 1
         (.node 7418 7418 1 (.node 7413 7414 1 .empty .empty) .empty)
         (.node 7960 7965 1 (.node 7680 7957 1 .empty .empty) .empty))))
      (.node 8144 8147 1
       (.node 8031 8061 1
        (.node 8025 8025 1
         (.node 8016 8023 1 (.node 8008 8013 1 .empty .empty) .empty)
         (.node 8029 8029 1 (.node 8027 8027 1 .empty .empty) .empty))
        (.node 8126 8126 1
         (.node 8118 8124 1 (.node 8064 8116 1 .empty .empty) .empty)
         (.node 8134 8140 1 (.node 8130 8132 1 .empty .empty) .empty)))
       (.node 8305 8305 1
        (.node 8178 8180 1
         (.node 8160 8172 1 (.node 8150 8155 1 .empty .empty) .empty)
         (.node 8304 8304 2 (.node 8182 8188 1 .empty .empty) .empty))
        (.node 8320 8329 2
         (.node 8319 8319 1 (.node 8308 8313 2 .empty .empty) .empty)
         (.node 8450 8450 1 (.node 8336 8348 1 .empty .empty) .empty))))))
    (.node 12549 12591 1
     (.node 11499 11502 1
      (.node 8579 8580 1
       (.node 8490 8493 1
        (.node 8484 8484 1
         (.node 8469 8469 1 (.node 8458 8467 1 .empty .empty) (.node 8473 8477 1 .empty .empty))
         (.node 8488 8488 1 (.node 8486 8486 1 .empty .empty) .empty))
        (.node 8517 8521 1
         (.node 8508 8511 1 (.node 8495 8505 1 .empty .empty) .empty)
         (.node 8544 8575 1 (.node 8526 8526 1 .empty .empty) .empty)))
       (.node 9461 9469 2
        (.node 9352 9360 2
         (.node 9332 9340 2 (.node 9312 9320 2 .empty .empty) .empty)
         (.node 9450 9450 2 (.node 9398 9449 1 .empty .empty) .empty))
        (.node 10112 10120 2
         (.node 10102 10110 2 (.node 9471 9471 2 .empty .empty) .empty)
         (.node 11264 11492 1 (.node 10122 10130 2 .empty .empty) .empty))))
      (.node 11712 11718 1
       (.node 11631 11631 1
        (.node 11559 11559 1
         (.node 11520 11557 1 (.node 11506 11507 1 .empty .empty) .empty)
         (.node 11568 11623 1 (.node 11565 11565 1 .empty .empty) .empty))
        (.node 11688 11694 1
         (.node 11680 11686 1 (.node 11648 11670 1 .empty .empty) .empty)
         (.node 11704 11710 1 (.node 11696 11702 1 .empty .empty) .empty)))
       (.node 12337 12341 1
        (.node 11736 11742 1
         (.node 11728 11734 1 (.node 11720 11726 1 .empty .empty) .empty)
         (.node 12293 12294 1 (.node 11823 11823 1 .empty .empty) .empty))
        (.node 12445 12447 1
         (.node 12353 12438 1 (.node 12347 12348 1 .empty .empty) .empty)
         (.node 12540 12543 1 (.node 12449 12538 1 .empty .empty) .empty)))))
     (.node 43259 43259 1
      (.node 42656 42725 1
       (.node 42240 42508 1
        (.node 13312 19903 1
         (.node 12704 12735 1 (.node 12593 12686 1 .empty .empty) (.node 12784 12799 1 .empty .empty))
         (.node 42192 42237 1 (.node 19968 42124 1 .empty .empty) .empty))
        (.node 42538 42539 1
         (.node 42528 42537 2 (.node 42512 42527 1 .empty .empty) .empty)
         (.node 42623 42653 1 (.node 42560 42606 1 .empty .empty) .empty)))
       (.node 43015 43018 1
        (.node 42891 42972 1
         (.node 42786 42888 1 (.node 42775 42783 1 .empty .empty) .empty)
         (.node 43011 43013 1 (.node 42993 43009 1 .empty .empty) .empty))
        (.node 43138 43187 1
         (.node 43072 43123 1 (.node 43020 43042 1 .empty .empty) .empty)
         (.node 43250 43255 1 (.node 43216 43225 2 .empty .empty) .empty))))
      (.node 43514 43518 1
       (.node 43396 43442 1
        (.node 43274 43301 1
         (.node 43264 43273 2 (.node 43261 43262 1 .empty .empty) .empty)
         (.node 43360 43388 1 (.node 43312 43334 1 .empty .empty) .empty))
        (.node 43488 43492 1
         (.node 43472 43481 2 (.node 43471 43471 1 .empty .empty) .empty)
         (.node 43504 43513 2 (.node 43494 43503 1 .empty .empty) .empty)))
       (.node 43642 43642 1
        (.node 43588 43595 1
         (.node 43584 43586 1 (.node 43520 43560 1 .empty .empty) .empty)
         (.node 43616 43638 1 (.node 43600 43609 2 .empty .empty) .empty))
        (.node 43701 43702 1
         (.node 43697 43697 1 (.node 43646 43695 1 .empty .empty) .empty)
         (.node 43712 43712 1 (.node 43705 43709 1 .empty .empty) .empty))))))))
  (.node 71957 71958 1
   (.node 68160 68163 2
    (.node 66176 66204 1
     (.node 64320 64321 1
      (.node 44032 55203 1
       (.node 43808 43814 1
        (.node 43777 43782 1
         (.node 43744 43754 1 (.node 43739 43741 1 .empty .empty) (.node 43762 43764 1 .empty .empty))
         (.node 43793 43798 1 (.node 43785 43790 1 .empty .empty) .empty))
        (.node 43868 43881 1
         (.node 43824 43866 1 (.node 43816 43822 1 .empty .empty) .empty)
         (.node 44016 44025 2 (.node 43888 44002 1 .empty .empty) .empty)))
       (.node 64275 64279 1
        (.node 63744 64109 1
         (.node 55243 55291 1 (.node 55216 55238 1 .empty .empty) .empty)
         (.node 64256 64262 1 (.node 64112 64217 1 .empty .empty) .empty))
        (.node 64298 64310 1
         (.node 64287 64296 1 (.node 64285 64285 1 .empty .empty) .empty)
         (.node 64318 64318 1 (.node 64312 64316 1 .empty .empty) .empty))))
      (.node 65382 65470 1
       (.node 65008 65019 1
        (.node 64467 64829 1
         (.node 64326 64433 1 (.node 64323 64324 1 .empty .empty) .empty)
         (.node 64914 64967 1 (.node 64848 64911 1 .empty .empty) .empty))
        (.node 65296 65305 2
         (.node 65142 65276 1 (.node 65136 65140 1 .empty .empty) .empty)
         (.node 65345 65370 1 (.node 65313 65338 1 .empty .empty) .empty)))
       (.node 65549 65574 1
        (.node 65490 65495 1
         (.node 65482 65487 1 (.node 65474 65479 1 .empty .empty) .empty)
         (.node 65536 65547 1 (.node 65498 65500 1 .empty .empty) .empty))
        (.node 65599 65613 1
         (.node 65596 65597 1 (.node 65576 65594 1 .empty .empty) .empty)
         (.node 65664 65786 1 (.node 65616 65629 1 .empty .empty) .empty)))))
     (.node 67392 67413 1
      (.node 66816 66855 1
       (.node 66464 66499 1
        (.node 66370 66377 1
         (.node 66304 66335 1 (.node 66208 66256 1 .empty .empty) (.node 66349 66368 1 .empty .empty))
         (.node 66432 66461 1 (.node 66384 66421 1 .empty .empty) .empty))
        (.node 66720 66729 2
         (.node 66560 66717 1 (.node 66504 66511 1 .empty .empty) .empty)
         (.node 66776 66811 1 (.node 66736 66771 1 .empty .empty) .empty)))
       (.node 66967 66977 1
        (.node 66940 66954 1
         (.node 66928 66938 1 (.node 66864 66915 1 .empty .empty) .empty)
         (.node 66964 66965 1 (.node 66956 66962 1 .empty .empty) .empty))
        (.node 67003 67004 1
         (.node 66995 67001 1 (.node 66979 66993 1 .empty .empty) .empty)
         (.node 67072 67382 1 (.node 67008 67059 1 .empty .empty) .empty))))
      (.node 67712 67742 1
       (.node 67592 67592 1
        (.node 67463 67504 1
         (.node 67456 67461 1 (.node 67424 67431 1 .empty .empty) .empty)
         (.node 67584 67589 1 (.node 67506 67514 1 .empty .empty) .empty))
        (.node 67644 67644 1
         (.node 67639 67640 1 (.node 67594 67637 1 .empty .empty) .empty)
         (.node 67680 67702 1 (.node 67647 67669 1 .empty .empty) .empty)))
       (.node 67968 68023 1
        (.node 67840 67861 1
         (.node 67828 67829 1 (.node 67808 67826 1 .empty .empty) .empty)
         (.node 67904 67929 1 (.node 67872 67897 1 .empty .empty) .empty))
        (.node 68112 68115 1
         (.node 68096 68096 1 (.node 68030 68031 1 .empty .empty) .empty)
         (.node 68121 68149 1 (.node 68117 68119 1 .empty .empty) .empty))))))
    (.node 70272 70278 1
     (.node 69552 69572 1
      (.node 68912 68921 2
       (.node 68448 68466 1
        (.node 68297 68324 1
         (.node 68224 68252 1 (.node 68192 68220 1 .empty .empty) (.node 68288 68295 1 .empty .empty))
         (.node 68416 68437 1 (.node 68352 68405 1 .empty .empty) .empty))
        (.node 68736 68786 1
         (.node 68608 68680 1 (.node 68480 68497 1 .empty .empty) .empty)
         (.node 68864 68899 1 (.node 68800 68850 1 .empty .empty) .empty)))
       (.node 69296 69297 1
        (.node 68975 68997 1
         (.node 68938 68965 1 (.node 68928 68937 2 .empty .empty) .empty)
         (.node 69248 69289 1 (.node 69216 69224 2 .empty .empty) .empty))
        (.node 69415 69415 1
         (.node 69376 69404 1 (.node 69314 69319 1 .empty .empty) .empty)
         (.node 69488 69505 1 (.node 69424 69445 1 .empty .empty) .empty))))
      (.node 69956 69956 1
       (.node 69749 69749 1
        (.node 69714 69722 2
         (.node 69635 69687 1 (.node 69600 69622 1 .empty .empty) .empty)
         (.node 69745 69746 1 (.node 69734 69743 2 .empty .empty) .empty))
        (.node 69872 69881 2
         (.node 69840 69864 1 (.node 69763 69807 1 .empty .empty) .empty)
         (.node 69942 69951 2 (.node 69891 69926 1 .empty .empty) .empty)))
       (.node 70096 70105 2
        (.node 70006 70006 1
         (.node 69968 70002 1 (.node 69959 69959 1 .empty .empty) .empty)
         (.node 70081 70084 1 (.node 70019 70066 1 .empty .empty) .empty))
        (.node 70144 70161 1
         (.node 70108 70108 1 (.node 70106 70106 1 .empty .empty) .empty)
         (.node 70207 70208 1 (.node 70163 70187 1 .empty .empty) .empty)))))
     (.node 70736 70745 2
      (.node 70461 70461 1
       (.node 70405 70412 1
        (.node 70303 70312 1
         (.node 70282 70285 1 (.node 70280 70280 1 .empty .empty) (.node 70287 70301 1 .empty .empty))
         (.node 70384 70393 2 (.node 70320 70366 1 .empty .empty) .empty))
        (.node 70442 70448 1
         (.node 70419 70440 1 (.node 70415 70416 1 .empty .empty) .empty)
         (.node 70453 70457 1 (.node 70450 70451 1 .empty .empty) .empty)))
       (.node 70544 70581 1
        (.node 70528 70537 1
         (.node 70493 70497 1 (.node 70480 70480 1 .empty .empty) .empty)
         (.node 70542 70542 1 (.node 70539 70539 1 .empty .empty) .empty))
        (.node 70611 70611 1
         (.node 70609 70609 1 (.node 70583 70583 1 .empty .empty) .empty)
         (.node 70727 70730 1 (.node 70656 70708 1 .empty .empty) .empty))))
      (.node 71352 71352 1
       (.node 71040 71086 1
        (.node 70852 70853 1
         (.node 70784 70831 1 (.node 70751 70753 1 .empty .empty) .empty)
         (.node 70864 70873 2 (.node 70855 70855 1 .empty .empty) .empty))
        (.node 71236 71236 1
         (.node 71168 71215 1 (.node 71128 71131 1 .empty .empty) .empty)
         (.node 71296 71338 1 (.node 71248 71257 2 .empty .empty) .empty)))
       (.node 71680 71723 1
        (.node 71424 71450 1
         (.node 71376 71395 2 (.node 71360 71369 2 .empty .empty) .empty)
         (.node 71488 71494 1 (.node 71472 71481 2 .empty .empty) .empty))
        (.node 71935 71942 1
         (.node 71904 71913 2 (.node 71840 71903 1 .empty .empty) .empty)
         (.node 71948 71955 1 (.node 71945 71945 1 .empty .empty) .empty)))))))
   (.node 120005 120069 1
    (.node 90416 90425 2
     (.node 72971 73008 1
      (.node 72284 72329 1
       (.node 72161 72161 1
        (.node 72016 72025 2
         (.node 71999 71999 1 (.node 71960 71983 1 .empty .empty) (.node 72001 72001 1 .empty .empty))
         (.node 72106 72144 1 (.node 72096 72103 1 .empty .empty) .empty))
        (.node 72203 72242 1
         (.node 72192 72192 1 (.node 72163 72163 1 .empty .empty) .empty)
         (.node 72272 72272 1 (.node 72250 72250 1 .empty .empty) .empty)))
       (.node 72714 72750 1
        (.node 72640 72672 1
         (.node 72368 72440 1 (.node 72349 72349 1 .empty .empty) .empty)
         (.node 72704 72712 1 (.node 72688 72697 2 .empty .empty) .empty))
        (.node 72818 72847 1
         (.node 72784 72793 2 (.node 72768 72768 1 .empty .empty) .empty)
         (.node 72968 72969 1 (.node 72960 72966 1 .empty .empty) .empty))))
      (.node 73476 73488 1
       (.node 73112 73112 1
        (.node 73056 73061 1
         (.node 73040 73049 2 (.node 73030 73030 1 .empty .empty) .empty)
         (.node 73066 73097 1 (.node 73063 73064 1 .empty .empty) .empty))
        (.node 73184 73193 2
         (.node 73136 73179 1 (.node 73120 73129 2 .empty .empty) .empty)
         (.node 73474 73474 1 (.node 73440 73458 1 .empty .empty) .empty)))
       (.node 77712 77808 1
        (.node 73648 73648 1
         (.node 73552 73561 2 (.node 73490 73523 1 .empty .empty) .empty)
         (.node 74880 75075 1 (.node 73728 74649 1 .empty .empty) .empty))
        (.node 78944 82938 1
         (.node 78913 78918 1 (.node 77824 78895 1 .empty .empty) .empty)
         (.node 90368 90397 1 (.node 82944 83526 1 .empty .empty) .empty)))))
     (.node 101760 101874 1
      (.node 93552 93561 2
       (.node 92928 92975 1
        (.node 92784 92862 1
         (.node 92736 92766 1 (.node 92160 92728 1 .empty .empty) (.node 92768 92777 2 .empty .empty))
         (.node 92880 92909 1 (.node 92864 92873 2 .empty .empty) .empty))
        (.node 93027 93047 1
         (.node 93008 93017 2 (.node 92992 92995 1 .empty .empty) .empty)
         (.node 93504 93548 1 (.node 93053 93071 1 .empty .empty) .empty)))
       (.node 94099 94111 1
        (.node 93883 93907 1
         (.node 93856 93880 1 (.node 93760 93823 1 .empty .empty) .empty)
         (.node 94032 94032 1 (.node 93952 94026 1 .empty .empty) .empty))
        (.node 94194 94195 1
         (.node 94179 94179 1 (.node 94176 94177 1 .empty .empty) .empty)
         (.node 101631 101662 1 (.node 94208 101589 1 .empty .empty) .empty))))
      (.node 113792 113800 1
       (.node 110928 110930 1
        (.node 110589 110590 1
         (.node 110581 110587 1 (.node 110576 110579 1 .empty .empty) .empty)
         (.node 110898 110898 1 (.node 110592 110882 1 .empty .empty) .empty))
        (.node 110960 111355 1
         (.node 110948 110951 1 (.node 110933 110933 1 .empty .empty) .empty)
         (.node 113776 113788 1 (.node 113664 113770 1 .empty .empty) .empty)))
       (.node 119970 119970 1
        (.node 119808 119892 1
         (.node 118000 118009 2 (.node 113808 113817 1 .empty .empty) .empty)
         (.node 119966 119967 1 (.node 119894 119964 1 .empty .empty) .empty))
        (.node 119982 119993 1
         (.node 119977 119980 1 (.node 119973 119974 1 .empty .empty) .empty)
         (.node 119997 120003 1 (.node 119995 119995 1 .empty .empty) .empty))))))
    (.node 125259 125259 1
     (.node 123136 123180 1
      (.node 120572 120596 1
       (.node 120134 120134 1
        (.node 120094 120121 1
         (.node 120077 120084 1 (.node 120071 120074 1 .empty .empty) (.node 120086 120092 1 .empty .empty))
         (.node 120128 120132 1 (.node 120123 120126 1 .empty .empty) .empty))
        (.node 120488 120512 1
         (.node 120146 120485 1 (.node 120138 120144 1 .empty .empty) .empty)
         (.node 120540 120570 1 (.node 120514 120538 1 .empty .empty) .empty)))
       (.node 120746 120770 1
        (.node 120656 120686 1
         (.node 120630 120654 1 (.node 120598 120628 1 .empty .empty) .empty)
         (.node 120714 120744 1 (.node 120688 120712 1 .empty .empty) .empty))
        (.node 122624 122654 1
         (.node 120782 120831 2 (.node 120772 120779 1 .empty .empty) .empty)
         (.node 122928 122989 1 (.node 122661 122666 1 .empty .empty) .empty))))
      (.node 124608 124638 1
       (.node 123632 123641 2
        (.node 123214 123214 1
         (.node 123200 123209 2 (.node 123191 123197 1 .empty .empty) .empty)
         (.node 123584 123627 1 (.node 123536 123565 1 .empty .empty) .empty))
        (.node 124368 124397 1
         (.node 124144 124153 2 (.node 124112 124139 1 .empty .empty) .empty)
         (.node 124401 124410 2 (.node 124400 124400 1 .empty .empty) .empty)))
       (.node 124896 124902 1
        (.node 124647 124653 1
         (.node 124644 124645 1 (.node 124640 124642 1 .empty .empty) .empty)
         (.node 124670 124671 1 (.node 124656 124660 1 .empty .empty) .empty))
        (.node 124912 124926 1
         (.node 124909 124910 1 (.node 124904 124907 1 .empty .empty) .empty)
         (.node 125184 125251 1 (.node 124928 125124 1 .empty .empty) .empty)))))
     (.node 126564 126564 1
      (.node 126535 126535 1
       (.node 126503 126503 1
        (.node 126469 126495 1
         (.node 126464 126467 1 (.node 125264 125273 2 .empty .empty) .empty)
         (.node 126500 126500 1 (.node 126497 126498 1 .empty .empty) .empty))
        (.node 126521 126521 1
         (.node 126516 126519 1 (.node 126505 126514 1 .empty .empty) .empty)
         (.node 126530 126530 1 (.node 126523 126523 1 .empty .empty) .empty)))
       (.node 126551 126551 1
        (.node 126541 126543 1
         (.node 126539 126539 1 (.node 126537 126537 1 .empty .empty) .empty)
         (.node 126548 126548 1 (.node 126545 126546 1 .empty .empty) .empty))
        (.node 126557 126557 1
         (.node 126555 126555 1 (.node 126553 126553 1 .empty .empty) .empty)
         (.node 126561 126562 1 (.node 126559 126559 1 .empty .empty) .empty))))
      (.node 127280 127305 1
       (.node 126592 126601 1
        (.node 126580 126583 1
         (.node 126572 126578 1 (.node 126567 126570 1 .empty .empty) .empty)
         (.node 126590 126590 1 (.node 126585 126588 1 .empty .empty) .empty))
        (.node 126629 126633 1
         (.node 126625 126627 1 (.node 126603 126619 1 .empty .empty) .empty)
         (.node 127232 127242 2 (.node 126635 126651 1 .empty .empty) .empty)))
       (.node 178208 183981 1
        (.node 130032 130041 2
         (.node 127344 127369 1 (.node 127312 127337 1 .empty .empty) .empty)
         (.node 173824 178205 1 (.node 131072 173791 1 .empty .empty) .empty))
        (.node 194560 195101 1
         (.node 191472 192093 1 (.node 183984 191456 1 .empty .empty) .empty)
         (.node 201552 210041 1 (.node 196608 201546 1 .empty .empty) .empty)))))))))

end ThorFrontAlphabet
