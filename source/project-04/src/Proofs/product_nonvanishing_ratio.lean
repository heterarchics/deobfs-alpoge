import Proofs.det_continuity_quotient
import Proofs.implicit_function_jacobian
import Proofs.biholomorphism_smoothness
import Proofs.branch_chart_nonvanishing

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.local_biholomorphism_and_approximability
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {f : Fin n → X → ℂ} {g h : X → ℂ}

private theorem product_nonvanishing_on_open_set (sh : covering_basic_properties) (hU : U.connected_branch_chart) (hg : U.polynomial_growth_holomorphic g) (hh : U.polynomial_growth_holomorphic h)
    (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (h₀ : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ U.Ω, g x * h x ≠ 0 :=
  (nonzero_intersection sh hU hg.1 hh.1 g₀ h₀).imp fun _ hx => ⟨hx.1, mul_ne_zero hx.2.1 hx.2.2⟩

theorem ratio_construction_on_open_set (hl : main_multivariable_approximation.cauchy_integral_torus) (sh : covering_basic_properties) (deg_lex_monomial_order : covering_algebraic_closure_properties) (al : hypothesis_bundle_discriminant_height_main)
    (pa : local_derivative_factorization) (hU : U.connected_branch_chart) (hg : U.polynomial_growth_holomorphic g) (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hf : ∀ i, U.polynomial_growth_holomorphic (f i))
    (hh : U.polynomial_growth_holomorphic h) (hi : U.Indep f h) :
    ∃ V J, U.graded_automorphism V J ∧ (V.p = fun x i => f i x / h x) ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 := by
  obtain ⟨K, hK, det_bound_divisibility⟩ := fderiv_det_quotient_local_bound pa hU.1 hf hh
  obtain ⟨h_valuation_subring_5, σ₀, h_convolution, poly_family, h_aeval_eq_4, hh₀, hd₀⟩ := exists_nonsingular_sigma sh al hU hf hh hi
  have K₀ : ∃ x ∈ U.Ω, K x ≠ 0 :=
    ⟨σ₀ poly_family, (h_convolution.2.2 _ h_aeval_eq_4).1, fun e => hd₀ (by rw [det_bound_divisibility h_valuation_subring_5 σ₀ h_convolution poly_family h_aeval_eq_4 hh₀, e, zero_mul])⟩
  have hH : U.polynomial_growth_holomorphic fun x => h x * (g x * K x) := bounded_product_v2 hh (bounded_product_v2 hg hK)
  have H₀ : ∃ x ∈ U.Ω, h x * (g x * K x) ≠ 0 := product_nonvanishing_on_open_set sh hU hh (bounded_product_v2 hg hK)
    ⟨σ₀ poly_family, (h_convolution.2.2 _ h_aeval_eq_4).1, hh₀⟩ (product_nonvanishing_on_open_set sh hU hg hK g₀ K₀)
  obtain ⟨D, C, M, hD, hc⟩ := denominator_growth_bound al hU hf hh hi hH H₀
  obtain ⟨N, G, hG, const_fn_bound⟩ := eval_ratio_mv_poly_admissible hf hh D
  have G₀ : ∃ x ∈ U.Ω, G x ≠ 0 := by
    obtain ⟨x, hx, h₁, h₂⟩ := hi D hD
    exact ⟨x, hx, by rw [const_fn_bound x hx h₁]; exact mul_ne_zero (pow_ne_zero _ h₁) h₂⟩
  let V : structure_with_polynomial_data X n := ⟨{x ∈ U.Ω | h x * (g x * K x) * G x ≠ 0}, fun x i => f i x / h x, D⟩
  have sym_implies : V.Ω = {x ∈ U.Ω | h x * (g x * K x) ≠ 0 ∧ MvPolynomial.eval (V.p x) V.Δ ≠ 0} := by
    refine Set.ext fun x => and_congr_right fun hx => mul_ne_zero_iff.trans (and_congr_right fun h₁ => ?_)
    rw [const_fn_bound x hx (left_ne_zero_of_mul h₁), mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (left_ne_zero_of_mul h₁))]
  have h_apply_9 : ∀ x ∈ V.Ω, h x * (g x * K x) ≠ 0 := fun x hx => left_ne_zero_of_mul hx.2
  have hh' : ∀ x ∈ V.Ω, h x ≠ 0 := fun x hx => left_ne_zero_of_mul (h_apply_9 x hx)
  have hK' : ∀ x ∈ V.Ω, K x ≠ 0 := fun x hx => right_ne_zero_of_mul (right_ne_zero_of_mul (h_apply_9 x hx))
  have left_kernel_of_one_minus_eps : ∀ x ∈ V.Ω, K x * (h x)⁻¹ ^ (2 * n) ≠ 0 := fun x hx =>
    mul_ne_zero (hK' x hx) (pow_ne_zero _ (inv_ne_zero (hh' x hx)))
  have hs : V.Ω ⊆ U.Ω := fun x hx => hx.1
  have hE : local_biholomorphism_structure U V :=
    { subset := hs
      mem_nhdsWithin := fun x hx => nonzero_locally sh hU.1 (bounded_product_v2 hH hG).1 hx.1 hx.2
      structure_diff_at_zero_2 := fun i => analytic_on_congr (analytic_on_mul (restrict_preserves_smooth hs (hf i).1) (analytic_on_inv (restrict_preserves_smooth hs hh.1) hh'))
        fun x _ => (div_eq_mul_inv _ _).symm
      det_ne_zero := fun O σ hσ ξ hξ hx => (det_bound_divisibility O σ hσ ξ hξ (hh' _ hx)).trans_ne (left_kernel_of_one_minus_eps _ hx) }
  have hC : ∀ x ∈ V.Ω, bounded_growth_condition_local_biholomorphism_and_approximability U (fun x => h x * (g x * K x)) V.Δ C M (V.p x) x := fun x hx =>
    hc x hx.1 (hh' x hx) (h_apply_9 x hx)
  have hcont : ∀ u, U.polynomial_growth_holomorphic u → ContinuousOn u U.Ω := fun u hu => (sh n X U hU.1).2.2.2.2.2.1 u hu.1
  have hV : V.valid_branch_chart := restriction_preserves_local_biholomorphism_and_approximability sh hU.1 hH.1 hD sym_implies
    (fun x hx h₁ => continuousWithinAt_pi.2 fun i =>
      (hcont _ (hf i) x hx).div (hcont _ hh x hx) (left_ne_zero_of_mul h₁))
    (hE.local_homeomorph_V_chart hl sh hU.1) hC
  have infimum_related_value : ∀ u, U.polynomial_growth_holomorphic u → V.polynomial_growth_holomorphic u := fun u hu => restriction_preserves_smoothness hs
    (fun x hx => hU.1.2.1 x hx.1)
    (fun j => analytic_on_of_growth_bound (a := 1) (hE.V_smoothness_of_coordinate sh hU.1 j) fun x hx => by
      rw [pow_one]; exact (hC x hx).1 j)
    (analytic_on_of_growth_bound (a := 1) (hE.V_smoothness_transfer sh hU.1 (regular_inverse_nonvanishing hU.1.2.1).1) fun x hx => by
      rw [pow_one]; exact (hC x hx).2.1) hu (hE.V_smoothness_transfer sh hU.1 hu.1)
  refine ⟨V, fun x => K x * (h x)⁻¹ ^ (2 * n), ⟨hV, product_nonvanishing_on_open_set sh hU hH hG H₀ G₀,
    ⟨_, bounded_product_v2 hH hG, rfl, fun i => ⟨fun x => f i x * (g x * K x * G x),
      bounded_product_v2 (hf i) (bounded_product_v2 (bounded_product_v2 hg hK) hG), fun x hx => ?_⟩⟩, infimum_related_value,
    bounded_product_v2 (infimum_related_value K hK) (regular_pow ((deg_lex_monomial_order n X V hV).2.2.2.2.1 h (infimum_related_value h hh) hh') _), left_kernel_of_one_minus_eps,
    fun O σ hσ ξ hξ hx => det_bound_divisibility O σ hσ ξ hξ (hh' _ hx)⟩, rfl,
    fun x hx => ⟨left_ne_zero_of_mul (right_ne_zero_of_mul (h_apply_9 x hx)), hh' x hx⟩⟩
  change f i x / h x * (h x * (g x * K x) * G x) = f i x * (g x * K x * G x)
  rw [mul_assoc (h x), ← mul_assoc, div_mul_cancel₀ _ (hh' x hx)]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.local_biholomorphism_and_approximability
