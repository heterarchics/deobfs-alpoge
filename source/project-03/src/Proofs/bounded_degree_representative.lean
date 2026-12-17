module
public import Proofs.valuation_polynomial_roots

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]
variable {x y : L} {G : k[X][Y]}

theorem transcendental_pair_structure.frame_derivative_decomposition (h : transcendental_pair_structure x y G) (hd : poly_degree_le G.natDegree G)
    (hx : dual_separation_condition k x) {m : ℕ} {w : L} (hw : w ∈ bounded_element_submodule ((m : ℤ) • (monomial_weight k x)⁻)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ poly_degree_le (m + G.natDegree - 1) q ∧
      w * aevalAeval x y (derivative G) = aevalAeval x y q := by
  have := h.finite_dimensional_extension_adjoin_eval_coefficients
  have := hx.2
  have quadratic_form_real_part_nonnegativity := h.power_basis_setup_degree_positive
  have hx0 : x ≠ 0 := by rintro rfl; exact h.transcendental isAlgebraic_zero
  have hy := monic_root_in_valuation_ball hx0 h.monic hd h.aeval_eq_zero
  obtain ⟨pb, hgen, hdim⟩ := h.power_basis_exists_linear_recurrence_and_polynomial_bounds
  have exists_orthogonal_nilpotent_element := h.power_basis_setup_minpoly_eq
  have hcoeff : ∀ j : ℕ, aeval x (G.coeff j) ∈ bounded_element_submodule (((G.natDegree : ℤ) - j) • (monomial_weight k x)⁻) := by
    intro j
    rcases le_or_gt j G.natDegree with hj | hj
    · have := aeval_preserves_valuation_ball hx0 hy (C_degree_bound (hd.coeff_natDegree_bound_linear_recurrence_and_polynomial_bounds j))
      rw [aevalAeval_C] at this
      convert this using 3
      omega
    · rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]
      exact zero_mem _
  have hnm : (minpoly k⟮x⟯ y).natDegree = G.natDegree := by
    rw [← hgen, pb.natDegree_minpoly, hdim]
  have hlt : (minpolyDiv k⟮x⟯ y).natDegree < G.natDegree := by
    have := natDegree_minpolyDiv_lt (Algebra.IsIntegral.isIntegral (R := k⟮x⟯) y)
    rwa [hnm] at this
  have hc : ∀ d i, G.natDegree ≤ i + d →
      (minpolyDiv k⟮x⟯ y).coeff i ∈ bounded_element_submodule (((G.natDegree : ℤ) - 1 - i) • (monomial_weight k x)⁻) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ d ih =>
      intro i hi
      rw [coeff_minpolyDiv, exists_orthogonal_nilpotent_element, coeff_map]
      refine add_mem ?_ ?_
      · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
          AdjoinSimple.algebraMap_gen]
        convert hcoeff (i + 1) using 3
        push_cast
        ring
      · convert valuation_set_mul_closed_valuation_derivation_degree (ih (i + 1) (by omega)) hy using 2
        rw [show ((G.natDegree : ℤ) - 1 - i) = ((G.natDegree : ℤ) - 1 - ↑(i + 1)) + 1 by
          push_cast; ring, add_smul, one_smul]
  have hmem : ∀ i : Fin pb.dim, w * (minpolyDiv k⟮x⟯ y).coeff i ∈
      bounded_element_submodule (((m + G.natDegree - 1 - i : ℕ) : ℤ) • (monomial_weight k x)⁻) := by
    intro i
    convert valuation_set_mul_closed_valuation_derivation_degree hw (hc _ i (le_add_self)) using 2
    rw [← add_smul]
    congr 1
    have := i.2
    omega
  choose Q hQ trace_bound using fun i => trace_bounded_degree_representation hx _ _ (hmem i)
  refine ⟨∑ i : Fin pb.dim, C (Q i) * Y ^ (i : ℕ), ?_, ?_, ?_⟩
  · rw [← hdim]
    exact degree_sum_fin_lt Q
  · refine poly_degree_le.finsum_x _ fun i _ => ((C_degree_bound (hQ i)).mul (Y_degree_one.pow (i : ℕ))).mono ?_
    have := i.2
    omega
  · have hg0 : aevalAeval x y (derivative G) ≠ 0 := h.minimal_poly_derivative_nonzero_iff.2 hx
    have hg : aeval y (derivative (minpoly k⟮x⟯ y)) = aevalAeval x y (derivative G) := by
      rw [exists_orthogonal_nilpotent_element, derivative_map, aeval_aeval_map_compat]
    rw [← pb.basis.sum_repr (w * aevalAeval x y (derivative G))]
    simp only [map_sum, map_mul, aevalAeval_C, map_pow, aevalAeval_Y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
    congr 1
    rw [← pb.basis.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
      Basis.traceDual_powerBasis_eq, hgen, hg, mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hg0, trace_bound,
      ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
