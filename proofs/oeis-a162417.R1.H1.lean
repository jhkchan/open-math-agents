import OMAReductions.R_oeis_a162417_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a162417_R1.H1 := by
  intro n p q h2 h100 hp hq
  have key : ∀ a b : ℕ, a.Prime ∧ b.Prime ∧ a < n ^ 2 ∧ n ^ 2 < b ∧ b < a + 2 * n →
      q - p < 2 * n := by
    rintro a b ⟨ha, hb, han, hbn, hab⟩
    have h1 : a ≤ p := hp.2 (show a ∈ {r : ℕ | r.Prime ∧ r < n ^ 2} from ⟨ha, han⟩)
    have h2' : p < n ^ 2 := hp.1.2
    have h3 : q ≤ b := hq.2 (show b ∈ {r : ℕ | r.Prime ∧ p < r} from ⟨hb, by omega⟩)
    omega
  interval_cases n
  exacts [
      key 3 5 (by norm_num), key 7 11 (by norm_num), key 13 17 (by norm_num), key 23 29 (by norm_num), key 31 37 (by norm_num),
      key 47 53 (by norm_num), key 61 67 (by norm_num), key 79 83 (by norm_num), key 97 101 (by norm_num), key 113 127 (by norm_num),
      key 139 149 (by norm_num), key 167 173 (by norm_num), key 193 197 (by norm_num), key 223 227 (by norm_num), key 251 257 (by norm_num),
      key 283 293 (by norm_num), key 317 331 (by norm_num), key 359 367 (by norm_num), key 397 401 (by norm_num), key 439 443 (by norm_num),
      key 479 487 (by norm_num), key 523 541 (by norm_num), key 571 577 (by norm_num), key 619 631 (by norm_num), key 673 677 (by norm_num),
      key 727 733 (by norm_num), key 773 787 (by norm_num), key 839 853 (by norm_num), key 887 907 (by norm_num), key 953 967 (by norm_num),
      key 1021 1031 (by norm_num), key 1087 1091 (by norm_num), key 1153 1163 (by norm_num), key 1223 1229 (by norm_num), key 1291 1297 (by norm_num),
      key 1367 1373 (by norm_num), key 1439 1447 (by norm_num), key 1511 1523 (by norm_num), key 1597 1601 (by norm_num), key 1669 1693 (by norm_num),
      key 1759 1777 (by norm_num), key 1847 1861 (by norm_num), key 1933 1949 (by norm_num), key 2017 2027 (by norm_num), key 2113 2129 (by norm_num),
      key 2207 2213 (by norm_num), key 2297 2309 (by norm_num), key 2399 2411 (by norm_num), key 2477 2503 (by norm_num), key 2593 2609 (by norm_num),
      key 2699 2707 (by norm_num), key 2803 2819 (by norm_num), key 2909 2917 (by norm_num), key 3023 3037 (by norm_num), key 3121 3137 (by norm_num),
      key 3229 3251 (by norm_num), key 3361 3371 (by norm_num), key 3469 3491 (by norm_num), key 3593 3607 (by norm_num), key 3719 3727 (by norm_num),
      key 3833 3847 (by norm_num), key 3967 3989 (by norm_num), key 4093 4099 (by norm_num), key 4219 4229 (by norm_num), key 4349 4357 (by norm_num),
      key 4483 4493 (by norm_num), key 4621 4637 (by norm_num), key 4759 4783 (by norm_num), key 4889 4903 (by norm_num), key 5039 5051 (by norm_num),
      key 5179 5189 (by norm_num), key 5323 5333 (by norm_num), key 5471 5477 (by norm_num), key 5623 5639 (by norm_num), key 5749 5779 (by norm_num),
      key 5927 5939 (by norm_num), key 6079 6089 (by norm_num), key 6229 6247 (by norm_num), key 6397 6421 (by norm_num), key 6553 6563 (by norm_num),
      key 6719 6733 (by norm_num), key 6883 6899 (by norm_num), key 7043 7057 (by norm_num), key 7219 7229 (by norm_num), key 7393 7411 (by norm_num),
      key 7561 7573 (by norm_num), key 7741 7753 (by norm_num), key 7919 7927 (by norm_num), key 8093 8101 (by norm_num), key 8273 8287 (by norm_num),
      key 8461 8467 (by norm_num), key 8647 8663 (by norm_num), key 8831 8837 (by norm_num), key 9013 9029 (by norm_num), key 9209 9221 (by norm_num),
      key 9403 9413 (by norm_num), key 9601 9613 (by norm_num), key 9791 9803 (by norm_num), key 9973 10007 (by norm_num)]
