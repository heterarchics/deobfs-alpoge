module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped NNReal ENNReal

public theorem valuation_tower_bound {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ} {s : ultrametric_data} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t) : (t : ℝ≥0∞) ≤ dual_supremum_level s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t => (t : ℝ≥0∞)) h)

public theorem dual_lift_implies_monotonicity_dual_space_heights_2 : dual_lift_implies_monotonicity_dual_space_heights_3 := by
  intro lift E F _ _ _ _ _ _ s l g φ x σ hl hd hσ
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb => ?_
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v, t, ρ, hn, h₁, h₂, -⟩ := lift E F s l g φ x σ b hl hd hσ hb
  refine (mul_le_mul_left ha.le _).trans (le_trans ?_ (valuation_tower_bound hn))
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_comm]
  exact (mul_le_mul_right h₂ _).trans h₁

end bounded_height_framework_2.gaussian_theta_transformations.Dual
