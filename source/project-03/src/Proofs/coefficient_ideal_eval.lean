module
public import Proofs.valuation_subring_charpoly
import Proofs.adjoin_integral_degree

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)} {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem valuation_subring_condition_Frame.aeval_t_in_adjoin_t (h : η.valuation_subring_condition_Frame l W y G) {Q : F[X]} (hQ : coeffs_bounded_by_valuation l Q) :
    aeval η.T Q ∈ W :=
  h.unit_in_subring (aeval_of_integral_poly_in_integral_extension hQ)

private theorem valuation_subring_condition_Frame.coefficients_in_ideal (h : η.valuation_subring_condition_Frame l W y G) (j : ℕ) : coeffs_bounded_by_valuation l (G.coeff j) := by
  have hP := h.half_module
  have hlt : (G - X ^ G.natDegree).natDegree < η.intermediate_bound := by
    rw [Frame.intermediate_bound, ← hP.natDegree_eq]
    by_cases h0 : G - X ^ G.natDegree = 0
    · rw [h0, natDegree_zero]
      exact hP.power_basis_setup_degree_positive
    · rw [natDegree_lt_iff_degree_lt h0, ← degree_eq_natDegree hP.monic.ne_zero]
      exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hP.monic.ne_zero]) hP.monic.ne_zero
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
  have hW : aevalAeval η.T y (G - X ^ G.natDegree) ∈ W := by
    rw [map_sub, hP.aeval_eq_zero, map_pow, aevalAeval_Y, zero_sub]
    exact neg_mem (pow_mem h.member_y_in_module _)
  have hc := h.valuation_subring_cond _ hlt hW j
  by_cases hj : j = G.natDegree
  · intro i
    rw [hj, hP.monic.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · simpa [coeff_X_pow, hj] using hc

theorem valuation_subring_condition_Frame.element_in_module_from_coefficient_condition (h : η.valuation_subring_condition_Frame l W y G) {u : K} (hu : η.is_integral_over_adjoin u)
    (ht : ∀ j, j < η.intermediate_bound → coeffs_bounded_by_valuation l (η.trace_polynomial (u * y ^ j))) : u ∈ η.padic_integral_closure l := by
  have hP := h.half_module
  have hy : η.is_integral_over_adjoin y := integral_extension_element_satisfies_bounded_holomorphic h.relation_implies_membership_dup
  refine h.element_in_set_via_relation hu ?_
  obtain ⟨pb, hgen, hdim⟩ := hP.power_basis_exists_linear_recurrence_and_polynomial_bounds
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have log_height_division_bound : ∀ i, (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W := by
    set N := (minpolyDiv F⟮η.T⟯ y).natDegree + 1
    suffices ∀ k i, N ≤ i + k → (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W from fun i => this N i (by omega)
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv, hP.power_basis_setup_minpoly_eq, coeff_map]
      refine add_mem ?_ (mul_mem (ih (i + 1) (by omega)) h.member_y_in_module)
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      exact h.aeval_t_in_adjoin_t (h.coefficients_in_ideal _)
  rw [← pb.basis.traceDual.sum_repr u]
  refine Subring.sum_mem W.toSubring fun i _ => ?_
  rw [Basis.traceDual_repr_apply, Basis.traceDual_powerBasis_eq, Algebra.smul_def,
    Algebra.traceForm_apply, PowerBasis.coe_basis, hgen, hP.power_basis_setup_minpoly_eq, derivative_map, aeval_aeval_map_compat,
    div_eq_mul_inv]
  refine mul_mem ?_ (mul_mem (log_height_division_bound _) h.inv_in_subring)
  have hi : (i : ℕ) < η.intermediate_bound := by
    have h2 := i.2
    rw [Frame.intermediate_bound, ← hP.natDegree_eq, ← hdim]
    exact h2
  rw [is_integral_over_adjoin.trace_eq_aeval_minpoly (IsIntegral.mul hu (IsIntegral.pow hy _)), ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]
  exact h.aeval_t_in_adjoin_t (ht _ hi)

omit [NumberField F] in
theorem frame_eval_one_eq (h : transcendental_pair_structure η.T y G) (hG : poly_degree_le G.natDegree G) : η.frame_condition_D 1 y := by
  refine valuation_of_monic_poly_root h.monic h.aeval_eq_zero fun j => ?_
  rcases eq_or_ne (G.coeff j) 0 with h0 | h0
  · simp [h0]
  · have := hG _ j (leadingCoeff_ne_zero.2 h0)
    omega

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
