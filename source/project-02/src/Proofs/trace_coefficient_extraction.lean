module
public import Proofs.valuation_threshold_function

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendence_cone_data k F]

variable (k) in
def def_coefficient_extraction (x : F) (n : ℕ) (t γ : F) (i : ℕ) : place_type_measure_minkowski_constructions k F → F :=
  indicator_threshold_function t (-(γ * (t ^ (i + 1))⁻¹ * dual_derivation k x t * (dual_derivation k x t ^ n)⁻¹))

theorem coefficient_extraction_in_poly_ring (x : F) (n : ℕ) (t γ : F) (i : ℕ) : def_coefficient_extraction k x n t γ i ∈ valuation_module k F := by
  exact indicator_threshold_membership t _

theorem trace_coefficient_extraction {x t : F} (hx : transcendental_separable_field_extension_valuation k x) (ht : transcendental_separable_field_extension_valuation k t) {n : ℕ}
    {h h' γ : F} (hh : h = h' * dual_derivation k x t ^ n) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    eval_finite_support_sum k x (h • def_coefficient_extraction k x n t γ i) = Q.coeff i := by
  have hD : dual_derivation k x t ≠ 0 := (tangent_vector_iff_differential_nonzero hx).1 ht
  have pred_trace : Algebra.trace k⟮t⟯ F (-(h' * γ)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have e : h * -(γ * (t ^ (i + 1))⁻¹ * dual_derivation k x t * (dual_derivation k x t ^ n)⁻¹) =
      -(h' * γ) * (t ^ (i + 1))⁻¹ * dual_derivation k x t := by
    rw [hh]
    field_simp
  rw [def_coefficient_extraction, indicator_threshold_smul, e, trace_coefficient_identity hx ht pred_trace, coeff_neg, neg_neg]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

theorem trace_coefficient_extraction_pth_power {x t : F} (hx : transcendental_separable_field_extension_valuation k x) (ht : transcendental_separable_field_extension_valuation k t) {n M : ℕ}
    (hM : M + p = p * n + 1) {h h' γ : F} (hh : h = h' * dual_derivation k x t ^ M) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ ^ p) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    eval_finite_support_sum k x (h • def_coefficient_extraction k x n t γ i ^ p) = Q.coeff (p * (i + 1) - 1) := by
  have hD : dual_derivation k x t ≠ 0 := (tangent_vector_iff_differential_nonzero hx).1 ht
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have pred_trace : Algebra.trace k⟮t⟯ F (-(h' * γ ^ p)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have h_mult_jacobian : dual_derivation k x t ^ M * dual_derivation k x t ^ p = dual_derivation k x t ^ (p * n) * dual_derivation k x t := by
    rw [← pow_add, hM, pow_succ]
  have e : h * (-(γ * (t ^ (i + 1))⁻¹ * dual_derivation k x t * (dual_derivation k x t ^ n)⁻¹)) ^ p =
      -(h' * γ ^ p) * (t ^ (p * (i + 1) - 1 + 1))⁻¹ * dual_derivation k x t := by
    rw [hh, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp (Nat.succ_ne_zero i))),
      mul_comm p (i + 1), pow_mul, neg_pow, neg_one_pow_char F p, mul_pow, mul_pow, mul_pow,
      inv_pow, inv_pow, ← pow_mul (dual_derivation k x t) n p, ← pow_mul t, mul_comm n p]
    generalize (t ^ ((i + 1) * p))⁻¹ = s
    have h_clearable_product : dual_derivation k x t ^ (p * n) ≠ 0 := pow_ne_zero _ hD
    field_simp
    linear_combination (-(h' * γ ^ p)) * s * h_mult_jacobian
  rw [def_coefficient_extraction, indicator_threshold_pow _ _ hp, indicator_threshold_smul, e, trace_coefficient_identity hx ht pred_trace, coeff_neg, neg_neg]

theorem trace_extraction_additive {x : F} (hx : transcendental_separable_field_extension_valuation k x) {ι : Type} [Fintype ι]
    {α : ι → place_type_measure_minkowski_constructions k F → F} (hα : ∀ l, α l ∈ valuation_module k F) (c : ι → k) (h : F) :
    eval_finite_support_sum k x (h • ∑ l, c l • α l) = ∑ l, c l * eval_finite_support_sum k x (h • α l) := by
  have hmem : ∀ l ∈ Finset.univ, c l • h • α l ∈ valuation_module k F := fun l _ =>
    bounded_set_closed_smul ((valuation_module k F).smul_mem h (hα l)) (c l)
  rw [Finset.smul_sum]
  simp_rw [smul_comm h]
  rw [derivation_finset_sum hx _ hmem]
  exact Finset.sum_congr rfl fun l _ => eval_smul_on_bounded hx ((valuation_module k F).smul_mem h (hα l)) (c l)

theorem frobenius_linear_combination_pow {x : F} (hx : transcendental_separable_field_extension_valuation k x) {ι : Type} [Fintype ι]
    {α : ι → place_type_measure_minkowski_constructions k F → F} (hα : ∀ l, α l ∈ valuation_module k F) (c : ι → k) (h : F) :
    eval_finite_support_sum k x (h • (∑ l, c l • α l) ^ p) = ∑ l, c l ^ p * eval_finite_support_sum k x (h • α l ^ p) := by
  have e : (∑ l, c l • α l) ^ p = ∑ l, c l ^ p • α l ^ p := by
    funext P
    simp only [Pi.pow_apply, Finset.sum_apply, Pi.smul_apply]
    rw [sum_pow_char]
    exact Finset.sum_congr rfl fun l _ => smul_pow _ _ _
  rw [e]
  exact trace_extraction_additive hx (fun l => bounded_set_closed_pow (hα l) p) _ h

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
