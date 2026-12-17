module
public import Proofs.main_construction_data
public import Proofs.lattice_point_sum_bound
public import Proofs.residual_pairing_preservation
public import Proofs.repr_coefficient_house_bound
public import Proofs.independent_family_props
public import Proofs.kernel_equivariance_local
public import Proofs.event_probability_bounds
public import Proofs.finset_sum_pair_ops
public import Proofs.zmod_lift_independence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.orthogonality_scaled_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_element_orthogonality_existence (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {T : ℝ} {N : ℕ} [NeZero N] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data]
    [Fintype hp_decomp] (X : product_finite_type → vec_mod_q w.D N) (T₀ : product_finite_type → witt_vector_root_data) (T₁ : product_finite_type → hp_decomp) (h_norm_le_t : uniform_random_variable fun o => (X o, T₀ o, T₁ o))
    (hN : (Fintype.card w.D : ℝ) * Real.log N ≤ T) (h_diff_in_ideal_2 : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp T)
    (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp T) (U : product_finite_type → 𝓞 L) (hU : measurable_wrt U T₁) :
    ∃ matrix_block_diagonal_support : partition_block, norm_from_origin (matrix_block_diagonal_support.top w.W) ^ 2 ≤ 3 * T ∧
      (w.res p).field_map (matrix_block_diagonal_support.top w.W) ⊞₂ (w.res p).field_map (matrix_block_diagonal_support.tag_negate w.W) = 0 ∧
      ∀ u : 𝓞 L, uniform_random_variable (fun o => (w.elementary_row_map 1 X (fun o => u * U o) o, T₀ o)) ∧
        (w.res p).field_map (kernel_quotient_path_construction w.W T₁) ⊞₂ (w.res p).field_map (kernel_quotient_path_construction w.W fun o => (w.elementary_row_map 1 X (fun o => u * U o) o, T₀ o)) =
          (w.res p).field_map (matrix_block_diagonal_support.top w.W) := by
  classical
  obtain ⟨matrix_block_diagonal_support, hb_cast_k, -⟩ := uniform_random_variable.indep_implies_exists_basis h_norm_le_t (modular_update_probability.indep_trivial h_norm_le_t.1)
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have valuation_subring_integral : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1)) hN
  refine ⟨matrix_block_diagonal_support, ?_, ?_, ?_⟩
  · rw [partition_block.Is.top hb_cast_k, norm_sq_W_eq_H h_norm_le_t.1]
    refine (additive_combinatorics_sieve.entropy_upper_bound_log_card h_norm_le_t.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (vec_mod_q w.D N × witt_vector_root_data × hp_decomp)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [valuation_subring_integral]
    · have h_det_nonzero : ((N : ℝ) ^ Fintype.card w.D) ≤ Real.exp T := by
        rw [← Real.exp_log (pow_pos h_pos_n _), Real.log_pow]
        exact Real.exp_le_exp.2 hN
      have hc : (Fintype.card (vec_mod_q w.D N × witt_vector_root_data × hp_decomp) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, w.card_finite_type_eq_q_pow]
        push_cast
        have eval_rename_sum_inr_eq_aeval_map : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [eval_rename_sum_inr_eq_aeval_map]
        have h_coeff_eq_5 : (0 : ℝ) ≤ (Fintype.card hp_decomp : ℝ) := by positivity
        exact mul_le_mul h_det_nonzero (mul_le_mul h_diff_in_ideal_2 h_one_le_norm h_coeff_eq_5 (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (vec_mod_q w.D N × witt_vector_root_data × hp_decomp)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · show w.tomasking_structure.field_map p (matrix_block_diagonal_support.top w.W) ⊞₂ w.tomasking_structure.field_map p (matrix_block_diagonal_support.tag_negate w.W) = 0
    rw [main_existence_theorem.residual_preserves_top, main_existence_theorem.residual_preserves_bottom, normed_smul_metric_space.op_commutativity]
    exact modular_pair_constructions.add_top_eq_zero matrix_block_diagonal_support
  · intro u
    have hE : uniform_random_variable (shifted_pair (fun o => (X o, T₀ o)) T₁) :=
      independent_family_measure.indep_equiv_map h_norm_le_t (Equiv.prodAssoc (vec_mod_q w.D N) witt_vector_root_data hp_decomp).symm
    obtain ⟨h_e_eq_zero, analytic_approx, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
    let f : hp_decomp → 𝓞 L := fun t => if h : ∃ o, T₁ o = t then U h.choose else 0
    have hf : ∀ o, U o = f (T₁ o) := by
      intro o
      have h : ∃ o', T₁ o' = T₁ o := ⟨o, rfl⟩
      simp only [f, h, dite_true]
      exact hU o h.choose h.choose_spec.symm
    let e : hp_decomp → (vec_mod_q w.D N × witt_vector_root_data) ≃ (vec_mod_q w.D N × witt_vector_root_data) := fun t =>
      (Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term 1) N (u * f t))).prodCongr (Equiv.refl witt_vector_root_data)
    obtain ⟨h_det_is_unit_2, h_diag_nonneg⟩ := Indep.rel_update h_e_eq_zero hind e
    have hY : (fun o => (e (T₁ o)) (X o, T₀ o)) = fun o => (w.elementary_row_map 1 X (fun o => u * U o) o, T₀ o) := by
      funext o
      simp [e, main_construction_data_additive_combinatorics_sieve.elementary_row_map, add_basis_repr_to_zmod, hf o]
    rw [hY] at h_det_is_unit_2 h_diag_nonneg
    refine ⟨h_det_is_unit_2, ?_⟩
    show w.tomasking_structure.field_map p (kernel_quotient_path_construction w.W T₁) ⊞₂ w.tomasking_structure.field_map p (kernel_quotient_path_construction w.W fun o => (w.elementary_row_map 1 X (fun o => u * U o) o, T₀ o)) =
      w.tomasking_structure.field_map p (matrix_block_diagonal_support.top w.W)
    rw [main_existence_theorem.projection_commutes_with_local_section _ p analytic_approx.1, main_existence_theorem.projection_commutes_with_local_section _ p h_det_is_unit_2.1, partition_block.Is.top hb_cast_k, main_existence_theorem.projection_commutes_with_local_section _ p h_norm_le_t.1,
      ← (indep_pair_map_add_and_orthogonal (W := w.A.res p.1.P) h_diag_nonneg.symm).1]
    apply W_eq_of_mutual_equiv
    · intro o o' h
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [main_construction_data_additive_combinatorics_sieve.elementary_row_map, add_basis_repr_to_zmod, hf o, hf o', hX, h1]
    · intro o o' h
      simp only [shifted_pair, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [main_construction_data_additive_combinatorics_sieve.elementary_row_map, add_basis_repr_to_zmod, hf o, hf o', h1] at hX
      exact add_right_cancel hX

end additive_combinatorics_sieve.Field.field_galois_approximation.orthogonality_scaled_bound
