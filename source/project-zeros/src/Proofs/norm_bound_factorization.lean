module

public import Proofs.combined_shifted_map_entropy

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.distribution_approximation_estimates

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_bound_power_of_Z (E : main_structure_spectral_character_approximation L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q)
    (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') (infinite_place_coefficient_data : ℕ) (hF : E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle) (r N : ℕ)
    (hq : q' = N * E.P ^ r) : norm_from_origin (E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure N X full_theorem_hypotheses_bundle) ≤ 2 * E.Z ^ infinite_place_coefficient_data := by
  obtain ⟨hm1, witt_map_eq, hU, -, -, h_last_condition, h_eighth_comp, -⟩ := hF
  have hcard : ∀ (n : ℕ) [NeZero n], Fintype.card (vec_mod_q E.w.D n) = n ^ Fintype.card E.w.D := by
    intro n _
    simp only [vec_mod_q, Fintype.card_fun, ZMod.card]
  have h_witness_59 : uniform_random_variable (fun o => fun b => full_theorem_hypotheses_bundle b o) :=
    pair_independent_snd (E := fun o => fun k => X k o) (E' := fun o => fun b => full_theorem_hypotheses_bundle b o) hU
  have eA : (fun o => fun k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) =
      (fun u : (κ → vec_mod_q E.w.D q) × (ι → vec_mod_q E.w.D q') =>
        fun k => add_basis_repr_to_zmod (E.w.basis_poly_term 1) (u.1 k) (-lift_vec_to_O (E.w.basis_poly_term 1) (u.2 (block_diagonal_matrix_house_bound_infrastructure k)))) ∘
        (fun o => ((fun k => X k o), fun b => full_theorem_hypotheses_bundle b o)) := rfl
  have denominator_bound_bound_expression_positivity : (fun o => fun b => basis_repr_to_zmod (E.w.basis_poly_term 1) N (E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)) =
      (fun t : ι → vec_mod_q E.w.D q' => fun b => basis_repr_to_zmod (E.w.basis_poly_term 1) N (lift_vec_to_O (E.w.basis_poly_term 1) (t b))) ∘
        (fun o => fun b => full_theorem_hypotheses_bundle b o) := rfl
  have hA : Loc (fun o => fun k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) := by
    rw [eA]; exact Loc.comp hU.1 _
  have hN : Loc (fun o => fun b => basis_repr_to_zmod (E.w.basis_poly_term 1) N (E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)) := by
    rw [denominator_bound_bound_expression_positivity]; exact Loc.comp h_witness_59.1 _
  have one_le_h : H (fun o => fun b => basis_repr_to_zmod (E.w.basis_poly_term 1) N (E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)) ≤ E.entropy_bound_diophantine_approximation_main_10 ι q' := by
    have hf : measurable_wrt (fun o => fun b => basis_repr_to_zmod (E.w.basis_poly_term 1) N (E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)) (fun o => fun b => full_theorem_hypotheses_bundle b o) := by
      rw [denominator_bound_bound_expression_positivity]
      exact fun ω ω' h =>
        congrArg (fun t : ι → vec_mod_q E.w.D q' => fun b => basis_repr_to_zmod (E.w.basis_poly_term 1) N (lift_vec_to_O (E.w.basis_poly_term 1) (t b))) h
    refine (entropy_deterministic_map h_witness_59.1 hf).trans (le_of_eq ?_)
    rw [h_witness_59.H, main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have h_coeff_vanishes_2 : H (fun o => fun k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) ≤ E.entropy_bound_diophantine_approximation_main_10 κ q := by
    obtain ⟨I, hI⟩ := id hA
    rw [entropy_depends_on_restriction hI]
    refine (gl_index_type.entropy_upper_bound_log_card _).trans (le_of_eq ?_)
    rw [main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have hsq : norm_from_origin (E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure N X full_theorem_hypotheses_bundle) ^ 2 ≤ 2 * E.Z ^ infinite_place_coefficient_data := by
    have e : E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure N X full_theorem_hypotheses_bundle = kernel_quotient_path_construction E.w.W (shifted_pair (fun o => fun b => basis_repr_to_zmod (E.w.basis_poly_term 1) N (E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o))
        (fun o => fun k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o)) := rfl
    rw [e, norm_sq_W_eq_H (Loc.shifted_pair hN hA)]
    linarith [entropy_pair_subadditivity hN hA]
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hm1) witt_map_eq
  have h_set_eq_2 : (1 : ℝ) ≤ E.Z ^ infinite_place_coefficient_data := one_le_pow₀ jac_det_field
  by_contra hc
  push_neg at hc
  have h2 := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 2 * E.Z ^ infinite_place_coefficient_data) hc
  nlinarith

end spectral_character_approximation.distribution_approximation_estimates

end
