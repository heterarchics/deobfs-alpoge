module

public import Proofs.combined_shifted_map_entropy
public import Proofs.crt_independence_lift
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.approximation_decomposition_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem sum_elim_family_construction (E : main_structure_spectral_character_approximation L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q)
    (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') (infinite_place_coefficient_data : ℕ) (hF : E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle) :
    uniform_random_variable (fun o => ((fun b => full_theorem_hypotheses_bundle b o), fun k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o)) ∧
    ∀ k : κ, measurable_wrt (X k) (shifted_pair (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k)) (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k)) ∧
      probability_x (fun o => E.w.twisted_module_map 1 (X k) o ≠ E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k)) o + E.w.twisted_module_map 1 (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k) o) ≤
        E.sc.τ / 32 ∧
      ∀ r : ℕ, probability_x (fun o => E.lift_to_power r (X k) o ≠ E.lift_to_power r (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k)) o + E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k) o) ≤
        E.sc.τ / 32 := by
  obtain ⟨-, -, hU, -, -, -, -, -, -, h_q_in_omega_set, -, -⟩ := hF
  have hA : ∀ k o, E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o =
      X k o + basis_repr_to_zmod (E.w.basis_poly_term 1) q (-lift_vec_to_O (E.w.basis_poly_term 1) (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k) o)) := fun _ _ => rfl
  refine ⟨?_, fun k => ?_⟩
  ·
    let s : (ι → vec_mod_q E.w.D q') → κ → vec_mod_q E.w.D q :=
      fun weighted_assignment_eval k => basis_repr_to_zmod (E.w.basis_poly_term 1) q (-lift_vec_to_O (E.w.basis_poly_term 1) (weighted_assignment_eval (block_diagonal_matrix_house_bound_infrastructure k)))
    let e : (κ → vec_mod_q E.w.D q) × (ι → vec_mod_q E.w.D q') ≃ (ι → vec_mod_q E.w.D q') × (κ → vec_mod_q E.w.D q) :=
      { toFun := fun p => (p.2, p.1 + s p.2)
        invFun := fun p => (p.2 - s p.1, p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact independent_family_measure.indep_equiv_map hU e
  · have h_lift_preserves_pair : uniform_random_variable (shifted_pair (X k) (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k))) := by
      have h := independent_family_measure.indep_equiv_map hU
        ((Equiv.prodCongr (Equiv.piSplitAt k fun _ => vec_mod_q E.w.D q)
          (Equiv.piSplitAt (block_diagonal_matrix_house_bound_infrastructure k) fun _ => vec_mod_q E.w.D q')).trans (Equiv.prodProdProdComm _ _ _ _))
      exact independent_family_measure.indep_fst h
    have hB : ∀ c : vec_mod_q E.w.D q', basis_repr_max_nat_abs (E.w.basis_poly_term 1) ((fun c => -lift_vec_to_O (E.w.basis_poly_term 1) c) c) ≤ q' := by
      intro c
      have h := field_repr_coeff_lt_q (E.w.basis_poly_term 1) c
      have he : basis_repr_max_nat_abs (E.w.basis_poly_term 1) (-lift_vec_to_O (E.w.basis_poly_term 1) c) = basis_repr_max_nat_abs (E.w.basis_poly_term 1) (lift_vec_to_O (E.w.basis_poly_term 1) c) := by
        unfold basis_repr_max_nat_abs; simp
      simp only [he]
      omega
    obtain ⟨-, hpr⟩ := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.fiberwise_degree_bound (X k) (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k)) h_lift_preserves_pair (fun c => -lift_vec_to_O (E.w.basis_poly_term 1) c) hB
    have homogeneous_form_eval_diophantine_approximation_main_2 : probability_x (fun o => E.w.twisted_module_map 1 (X k) o ≠ E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k)) o + E.w.twisted_module_map 1 (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k) o) =
        probability_x (fun o => E.w.twisted_module_map 1 (E.w.elementary_row_map 1 (X k) ((fun c => -lift_vec_to_O (E.w.basis_poly_term 1) c) ∘ full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k))) o ≠
          E.w.twisted_module_map 1 (X k) o + (fun c => -lift_vec_to_O (E.w.basis_poly_term 1) c) (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k) o)) := by
      refine independent_family_measure.probability_congr fun o => ?_
      change _ ≠ _ ↔ E.w.twisted_module_map 1 (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k) o ≠ _
      constructor <;> intro h h' <;> apply h <;> linear_combination -h'
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : (Fintype.card E.w.D : ℝ) * q' / q ≤ E.sc.τ / 32 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]; linarith
    have multivariable_approx := homogeneous_form_eval_diophantine_approximation_main_2 ▸ hpr.trans homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    refine ⟨?_, multivariable_approx, fun r => ?_⟩
    · intro ω ω' h
      have h1 : full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k) ω = full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k) ω' := congrArg Prod.fst h
      have h2 : E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k ω = E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k ω' := congrArg Prod.snd h
      have key : ∀ o, X k o = E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o - basis_repr_to_zmod (E.w.basis_poly_term 1) q (-lift_vec_to_O (E.w.basis_poly_term 1) (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k) o)) :=
        fun o => by rw [hA, add_sub_cancel_right]
      rw [key ω, key ω', h2, h1]
    · refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event ?_) multivariable_approx
      intro o h h'
      apply h
      show basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (E.w.twisted_module_map 1 (X k) o) =
        basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k)) o) +
          basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (E.w.twisted_module_map 1 (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k) o)
      rw [h', encode_additive]

end spectral_character_approximation.approximation_decomposition_bounds

end
