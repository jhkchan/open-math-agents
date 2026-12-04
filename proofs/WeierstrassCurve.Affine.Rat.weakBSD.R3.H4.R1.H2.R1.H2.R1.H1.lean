import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1_H2_R1.H1 := by
  intro p k A s β hper hhecke hβ w n a
  show (if p ∣ a then (0 : ZMod (p^k)) else
      β^(n+1)*(s (n+1) a : ZMod (p^k)) - β^(n+2)*(s n a : ZMod (p^k)))
    = ∑ b : Fin p, (if p ∣ a + p^(n+1)*b.val then (0 : ZMod (p^k)) else
      β^(n+2)*(s (n+2) (a + p^(n+1)*b.val) : ZMod (p^k)) -
        β^(n+3)*(s (n+1) (a + p^(n+1)*b.val) : ZMod (p^k)))
  have hdiv : ∀ b : Fin p, p ∣ p^(n+1)*b.val := fun b =>
    dvd_mul_of_dvd_left (dvd_pow_self p n.succ_ne_zero) _
  by_cases hpa : p ∣ a
  · rw [if_pos hpa]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [if_pos (dvd_add hpa (hdiv b))]
  · rw [if_neg hpa]
    have hnd : ∀ b : Fin p, ¬ p ∣ a + p^(n+1)*b.val := fun b h =>
      hpa ((Nat.dvd_add_left (hdiv b)).mp h)
    have hterm : ∀ b : Fin p, (if p ∣ a + p^(n+1)*b.val then (0 : ZMod (p^k)) else
        β^(n+2)*(s (n+2) (a + p^(n+1)*b.val) : ZMod (p^k)) -
          β^(n+3)*(s (n+1) (a + p^(n+1)*b.val) : ZMod (p^k)))
        = β^(n+2)*(s (n+2) (a + p^(n+1)*b.val) : ZMod (p^k)) -
          β^(n+3)*(s (n+1) a : ZMod (p^k)) := by
      intro b
      rw [if_neg (hnd b), hper (n+1) a b.val]
    rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hh := congrArg (Int.cast : ℤ → ZMod (p^k)) (hhecke n a)
    push_cast at hh
    linear_combination (-(β^(n+2))) * hh + (-(β^(n+1) * (s (n+1) a : ZMod (p^k)))) * hβ
