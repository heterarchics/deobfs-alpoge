import Proofs.derivation_height_bundle
import Proofs.valuation_conductor_properties

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle
namespace minpoly_height_bound_property

open MvPolynomial Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.matrix_reduction_step

theorem property_monotone_in_b {ι F τ : Type} [Fintype ι] [Field F] [NumberField F] {Λ Λ' : ℝ} {x : ι → F} {u : τ → ι → F}
    (h : MainHypothesis Λ x u) (hΛ : Λ ≤ Λ') : MainHypothesis Λ' x u :=
  ⟨fun v a l => (h.1 v a l).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem monotone_lower_matrix_valuation_growth_bounds {ι F : Type} [Fintype ι] [Field F] {g g' : ℕ} {x u : ι → F} (h : tangent_direction_condition g' x u)
    (hg : g ≤ g') : tangent_direction_condition g x u :=
  fun p hp hx => h p (height_bound_framework_2.weighted_family.valuation_conductor_and_jacobian.degree_monotone_predicate hg hp) hx

theorem formal_derivative_eval_finset_sum {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] (x : ι → F) (c : τ → F) (v : τ → ι → F)
    (p : MvPolynomial ι ℤ) : one_point_from_gamma x (fun l => ∑ b, c b * v b l) p = ∑ b, c b * one_point_from_gamma x (v b) p := by
  unfold one_point_from_gamma
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

theorem linear_combination_matrix_valuation_growth_bounds {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] {g : ℕ} {x : ι → F} (c : τ → F)
    {v : τ → ι → F} (h : ∀ b, tangent_direction_condition g x (v b)) : tangent_direction_condition g x fun l => ∑ b, c b * v b l :=
  fun p hp hx => by
    rw [formal_derivative_eval_finset_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [h b p hp hx, mul_zero]

theorem matrix_transform {ι τ σ F : Type} [Fintype ι] [Fintype σ] [Field F] {x : ι → F} {v : σ → ι → F}
    (M : τ → σ → ℚ) (frame_derivative_formula : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (v b l) = v b l') :
    galois_compatibility x fun a l => ∑ b, (M a b : F) * v b l := by
  intro φ l l' h a
  simp only [map_sum, map_mul, map_ratCast, frame_derivative_formula φ l l' h]


end minpoly_height_bound_property
end bounded_height_framework.height_conjecture_bundle
