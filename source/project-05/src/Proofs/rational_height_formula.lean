module
public import Proofs.homogenized_polynomial_height

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3

open NumberField

namespace rational_height_formula

theorem coprime_rat_num_den {a b : ℤ} (h : IsCoprime a b) (hb : 0 < b) :
    ((a / b : ℚ).num.natAbs = a.natAbs ∧ (a / b : ℚ).den = b.natAbs) := by
  have hc : Nat.Coprime a.natAbs b.natAbs := Int.isCoprime_iff_gcd_eq_one.mp h
  refine ⟨by rw [Rat.num_div_eq_of_coprime hb hc], ?_⟩
  have := Rat.den_div_eq_of_coprime hb hc
  omega

theorem coprime_rat_max_num_den {a b : ℤ} (h : IsCoprime a b) (hb : b ≠ 0) :
    max (a / b : ℚ).num.natAbs (a / b : ℚ).den = max a.natAbs b.natAbs := by
  rcases hb.lt_or_gt with hb | hb
  · have h' : IsCoprime (-a) (-b) := h.neg_neg
    have hq : ((-a : ℤ) / (-b : ℤ) : ℚ) = (a / b : ℚ) := by push_cast; exact neg_div_neg_eq _ _
    obtain ⟨h1, h2⟩ := coprime_rat_num_den h' (by omega)
    rw [hq] at h1 h2
    rw [h1, h2, Int.natAbs_neg, Int.natAbs_neg]
  · obtain ⟨h1, h2⟩ := coprime_rat_num_den h hb
    rw [h1, h2]

end rational_height_formula

theorem opaque_theorem_7 : rational_height_formula := by
  intro a b h hb
  have ha : ((a : 𝓞 ℚ) : ℚ) = (a : ℚ) := rfl
  have hb' : ((b : 𝓞 ℚ) : ℚ) = (b : ℚ) := rfl
  rw [diophantine_approximation_height_bounds.ht, ha, hb', Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
    rational_height_formula.coprime_rat_max_num_den h hb, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

end bounded_height_framework.squarefree_value_density_3
