module
public import Proofs.height_bound_conjecture_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_system

namespace determinant_height_bound_statement

private theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem lift_is_pointwise_bounded {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (h.2 b)
  rw [Function.iterate_succ_apply']
  exact h.1.1 (Function.id_le_iterate_of_id_le (growth_function_lower_bound_b h.1) 98 b)

private theorem property_monotone_in_b {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {H : MvPolynomial ι ℤ}
    (h : choice_admissibility β m H) (hmn : m ≤ n) : choice_admissibility β n H :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

private theorem discriminant_log_bound_field_degree_monotonicity_and_bounds (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end determinant_height_bound_statement

open determinant_height_bound_statement in
theorem implication_chain_step_6_result : bounded_height_lift := by
  intro h_intro_var_10 G G' hL hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ x v h0 det_bound_divisibility boolean_component_weight h_weight_cond
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : S.height_bounded_by (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    h_intro_var_10 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 n)) (fun d => by positivity)
      fun lead hlead => hN S lead n hlead hn hρ
  rcases hB F x v ⟨h0, det_bound_divisibility, boolean_component_weight, h_weight_cond⟩ with ⟨H, hH, hs, hx⟩ | hle
  · exact Or.inl ⟨H, hH, property_monotone_in_b hs (lift_is_pointwise_bounded hL n), hx⟩
  · refine Or.inr (hle.trans ?_)
    simp only [System.rhs, shifted_bound_function_algebraic_independence_bounding]
    gcongr
    · exact discriminant_log_bound_field_degree_monotonicity_and_bounds F
    · exact_mod_cast lift_is_pointwise_bounded hL _

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
