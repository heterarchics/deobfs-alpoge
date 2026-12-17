module

public import Proofs.combined_shifted_map_entropy
public import Proofs.decomposition_approximation
public import Proofs.zmod_surjection_bounds_2
public import Proofs.event_probability_bounds
public import Proofs.independent_family_props

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.approximation_decomposition_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_good_approximation_approximation_decomposition_bounds : ∀ infinite_place_coefficient_data : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ r : ℕ, E.good_norm_condition m r q' → ∀ k : κ, ∃ Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r),
      uniform_random_variable (fun o => (Ê o, (fun k' => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k' o), fun b : {b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k} => full_theorem_hypotheses_bundle b.1 o)) ∧
      probability_x (fun o => Ê o ≠ E.lift_to_power r (X k) o) ≤ E.sc.τ / 8 := by
  intro infinite_place_coefficient_data
  obtain ⟨c, hc⟩ := main_structure_spectral_character_approximation.reduce_single_box_modulus_with_error (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF r hS k
  obtain ⟨hU, hV⟩ := sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF
  have hU' : uniform_random_variable (fun o => (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k) o, ((fun k' => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k' o),
      fun b : {b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k} => full_theorem_hypotheses_bundle b.1 o))) := by
    have h1 := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hU
      ((Equiv.prodCongr (Equiv.piSplitAt (block_diagonal_matrix_house_bound_infrastructure k) fun _ : ι => vec_mod_q E.w.D q') (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))
    exact h1
  obtain ⟨W, hWU, hW⟩ := hc E hE r q' (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k))
    (fun o => ((fun k' => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k' o), fun b : {b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k} => full_theorem_hypotheses_bundle b.1 o)) hU' hS.2.1
  let G : ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k} → vec_mod_q E.w.D q')) → vec_mod_q E.w.D (E.P ^ r) :=
    fun v => basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (lift_vec_to_O (E.w.basis_poly_term 1) (v.1 k))
  let e : vec_mod_q E.w.D (E.P ^ r) × ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k} → vec_mod_q E.w.D q')) ≃
      vec_mod_q E.w.D (E.P ^ r) × ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k} → vec_mod_q E.w.D q')) :=
    { toFun := fun p => (p.1 + G p.2, p.2)
      invFun := fun p => (p.1 - G p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun o => W o + E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k) o, ?_, ?_⟩
  · exact entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hWU e
  · have hk := (hV k).2.2 r
    have h0 := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.nonneg_modular_update_probability fun o => W o ≠ E.lift_to_power r (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k)) o
    have hle := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union (A := fun o => W o + E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k) o ≠ E.lift_to_power r (X k) o)
      (B := fun o => W o ≠ E.lift_to_power r (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k)) o)
      (C := fun o => E.lift_to_power r (X k) o ≠ E.lift_to_power r (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k)) o + E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k) o)
      (fun o hB hC hA => by
        push_neg at hB hC
        exact hA (by rw [hB, hC]))
    linarith

end spectral_character_approximation.approximation_decomposition_bounds

end
