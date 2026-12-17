import Proofs.valuation_factorial_bounds
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] (v : Val K)
end
section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K]
variable [CharZero K]
end
section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K)
variable (c : ℕ) (V : Submodule K (vec_2 n K)) (H : vec_2 n K)
variable {c V H}
end
section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
instance [fast_growing_bounds_algebraic.T.Sc] {S : fast_growing_bounds_algebraic.T.bound_predicate} {i : ℕ} (c g k : ℕ) [fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds ((3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k)) i] :
    fast_growing_bounds_algebraic.T.shift_le_out S (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds (iterate_from_step_bound c g k)) i := divisibility_mono_coefficient_bounds (b := (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k) (by
  clear * -
  induction k with
  | zero => exact Nat.zero_le _
  | succ k h =>
    rw [iterate_from_step_bound, Function.iterate_succ_apply', ← iterate_from_step_bound, step_bound_formula, pow_succ]
    have : 1 ≤ (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_right (2 * c + 3) h, Nat.mul_le_mul_right (3 + (2 + g) * (2 * c + 1) + g) this])
theorem main_result_from_hypotheses_weight_decomposition_proximity [fast_growing_bounds_algebraic.T.Sc] (hG : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.axiom_set_for_main_theorem) (hE : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.filtered_lifting_statement := by
  intro c
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_16⟩ := hG c
  obtain ⟨extend_graph_with_multiplicities, hCE⟩ := hE c
  refine ⟨max (1 + shifted_distance_log_sum_bound + iterate_from_step_bound c shifted_distance_log_sum_bound c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b h_theta_param V h r hz hh hV h_not_in_ideal_2 h0 hr
  have hb := bound_at_least_one_weight_decomposition_proximity L v h_theta_param
  have hz' := bounded_by_neg L hz
  have special_repr_impl : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie, Matrix.neg_mulVec]; exact V.neg_mem (hV h h_not_in_ideal_2 x hx)
  have holo_deriv_eq := h_obtained_16 n L K v b h_theta_param (-h) hz' (bound_neg_weight_decomposition_proximity v hh)
  obtain ⟨h_unipotent_radical_subgroup, -, -⟩ := hCE n L K v b h_theta_param
  refine ⟨fun m hm h_m_le_n_2 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation⟩ := main_construction_theorem_weight_decomposition_proximity L v h_theta_param hV hz' special_repr_impl holo_deriv_eq h0 hr hm h_m_le_n_2
    exact ⟨s.prod, ⟨s, hs1.le, rfl, condition_monotone_in_r L v pfaffian_as_determinant_of_submatrix
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, h_unit_valuation⟩
  obtain ⟨s, hs1, rfl, pfaffian_as_determinant_of_submatrix⟩ := hu
  have h_respects_complexes : list_val_condition L v V (-h) r s := pfaffian_as_determinant_of_submatrix
  have hinv : list_val_condition L v V (-h) r (s.map (·⁻¹)).reverse := inverse_list_satisfies_condition L v h_respects_complexes
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨prod_in_group L v h_respects_complexes, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => prod_action_decreases_lo L v hz' h_respects_complexes hy, ?_⟩
  · refine matrix_val_monotone_radius v (prod_minus_one_bounded L v hz' h_theta_param h0 hr h_respects_complexes) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => list_prod_gl_preserves_submodule L v hV hz' h_respects_complexes hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact list_prod_gl_preserves_submodule L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : list_val_condition L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ unipotent_radical_subgroup L K :=
        (unipotent_radical_subgroup L K).mul_mem ((unipotent_radical_subgroup L K).inv_mem (prod_in_group L v h_respects_complexes)) (prod_in_group L v hs'')
      have hm : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (h_unipotent_radical_subgroup hmem).1).1
      refine fixed_element_is_trivial L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := prod_action_decreases_lo L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact prod_action_decreases_lo L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact prod_action_decreases_lo L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (lo_monotone L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)
end almost_complex_lattice_automorphic.weight_decomposition_proximity
