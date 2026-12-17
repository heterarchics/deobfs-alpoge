module
public import Proofs.weight_profile_sieve
public import Proofs.frequency_window_major_arc
public import Proofs.weight_sieve_construction
public import Proofs.equivariance_invariants

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem type_equiv_invariance {sc : sieve_parameter_context} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ' ≃ σ) {g : σ → ℤ → ℕ} {q : ℕ} [NeZero q] {D R o ε lo U δ : ℝ}
    (S : approximation_data_structure_sieve_construction_estimates w sc h η σ g q D R o ε lo U δ) :
    Nonempty (approximation_data_structure_sieve_construction_estimates w sc h η σ' (fun α => g (e α)) q D R o ε lo U δ) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr e]
  have hb : uniform_fiber_cardinality (equivariance_and_type_transport.box_congr_left e q) := matrix_word_data.equiv_is_valid _
  refine ⟨⟨⟨fun α => S.st.ζ (e α), fun α => S.st.good (e α), preimage_2 (equivariance_and_type_transport.box_congr_left e q) hb S.st.y,
    predicate_preserved_under_map hb S.st.rat, ?_⟩, ?_⟩⟩
  · intro X hX
    have h2 : (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ => (S.st.ζ (e (e.symm k))).toapproximation_data_field_sieve_construction).Y (fun o => equivariance_and_type_transport.box_congr_left e q (X o)) =
        (approximation_data_field_sieve_construction.iInf_mem_x fun i : σ' => (S.st.ζ (e i)).toapproximation_data_field_sieve_construction).Y X :=
      pi_congr_invariance.pi_congr_equiv_invariance e (fun i => (S.st.ζ (e i)).toapproximation_data_field_sieve_construction) X hX
    have h_sum_elim_eq : (fun k : σ => (S.st.ζ (e (e.symm k))).toapproximation_data_field_sieve_construction) = fun k => (S.st.ζ k).toapproximation_data_field_sieve_construction := by
      funext k
      rw [e.apply_symm_apply]
    rw [h_sum_elim_eq] at h2
    have h1 := S.st.Z_satisfies_relation (fun o => equivariance_and_type_transport.box_congr_left e q (X o)) (composition_preserves_property_predicate_height_bounds hb _ hX)
    rw [hcard]
    calc _ = dist (S.st.y.Y fun o => equivariance_and_type_transport.box_congr_left e q (X o))
          ((approximation_data_field_sieve_construction.iInf_mem_x fun k : σ => (S.st.ζ k).toapproximation_data_field_sieve_construction).Y fun o => equivariance_and_type_transport.box_congr_left e q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ nonvanishing_log_representation J'
    let J : ∀ k : σ, w.field_sieve_data sc (Q' (e.symm k)) ((grid_function_type.exists_J_prime_halved (g k)).iterative_join h η) := fun k =>
      cast (congrArg (fun u => w.field_sieve_data sc (Q' (e.symm k)) ((grid_function_type.exists_J_prime_halved (g u)).iterative_join h η)) (e.apply_symm_apply k))
        (J' (e.symm k))
    have hL := S.abv (fun k => Q' (e.symm k)) (fun k => hQ (e.symm k)) (fun k => nonvanishing_log_representation (e.symm k)) J
    have hL2 := equivariance_and_type_transport.le_preserved_under_equiv (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e) (equivariance_and_type_transport.box_congr_left e q)
      (act' := zmod_shift_add) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine equivariance_and_type_transport.le_witness_independence (fun A hA => ?_) hL2
    have h_sum_elim_eq : (fun k : σ => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) = fun k => (J' (e.symm k)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
      funext k
      exact equivariance_and_type_transport.cast_congruence_trivial (a := fun u => grid_function_type.exists_J_prime_halved (g u)) (e.apply_symm_apply k) (J' (e.symm k))
    show (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e (A o)) = _
    rw [h_sum_elim_eq]
    exact pi_congr_invariance.pi_congr_equiv_invariance e (fun i => (J' i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) A hA

def prod_equiv_with_fin {Φ Φ' : Type} (e : Φ' ≃ Φ) (r : ℕ) : Φ' × Fin (r + 1) ≃ Φ × Fin (r + 1) where
  toFun α := (e α.1, α.2)
  invFun α := (e.symm α.1, α.2)
  left_inv α := by simp
  right_inv α := by simp

theorem structure_equiv_transfer {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ Φ' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype Φ']
    [DecidableEq Φ'] (e : Φ' ≃ Φ) {q q₁ : ℕ} [NeZero q] [NeZero q₁] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ em : ℝ} (I : weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ em) :
    ∃ I' : weight_structure_sieve_construction_estimates w sc h η β r Φ' q q₁ (fun α => local_embedding (e α.1, α.2)) k₀ D R o ν lo U δ δ₁ S Λ em,
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), structure_with_cell_distance_bound w sc q ((local_embedding α).iterative_join h η)) (e' : ℝ),
        corner_distance_structure I.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e' →
          corner_distance_structure I'.y (approximation_data_field_sieve_construction.iInf_mem_x fun α : Φ' × Fin (r + 1) => (ζ (e α.1, α.2)).toapproximation_data_field_sieve_construction) e' := by
  have hcard : Real.sqrt (Fintype.card (Φ' × Fin (r + 1))) = Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Fintype.card_congr (prod_equiv_with_fin e r)]
  have hb : uniform_fiber_cardinality (equivariance_and_type_transport.box_congr_left (prod_equiv_with_fin e r) q) := matrix_word_data.equiv_is_valid _
  refine ⟨⟨fun α j k => I.h_weight_ineq (e α.1, α.2) j k, fun α j k => I.weight_bound (e α.1, α.2) j k,
    fun α j k hk => I.support_outside_range (e α.1, α.2) j k hk, fun α j k hk => I.weight_eq_log_growth (e α.1, α.2) j k hk,
    preimage_2 (equivariance_and_type_transport.box_congr_left (prod_equiv_with_fin e r) q) hb I.y, predicate_preserved_under_map hb I.rat, ?_, ?_, ?_, pullback_predicate_height_bounds hb I.mod,
    I.q1_t_pow_le_q⟩, ?_⟩
  · have h0 : 0 ≤ y_common_value I.y := by
      unfold y_common_value
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold y_common_value
    split_ifs with hx
    · exact (y_common_value_witness I.y _ (composition_preserves_property_predicate_height_bounds hb _ hx.choose_spec)).symm.le.trans I.ball_bounds
    · exact h0.trans I.ball_bounds
  · intro Q' _ hQ nonvanishing_log_representation J'
    let J : ∀ k : Φ × Fin (r + 1), w.field_sieve_data sc (Q' ((prod_equiv_with_fin e r).symm k)) ((local_embedding k).iterative_join h η) := fun k =>
      cast (congrArg (fun u => w.field_sieve_data sc (Q' ((prod_equiv_with_fin e r).symm k)) ((local_embedding u).iterative_join h η))
        ((prod_equiv_with_fin e r).apply_symm_apply k)) (J' ((prod_equiv_with_fin e r).symm k))
    have hL := I.abv (fun k => Q' ((prod_equiv_with_fin e r).symm k)) (fun k => hQ ((prod_equiv_with_fin e r).symm k))
      (fun k => nonvanishing_log_representation ((prod_equiv_with_fin e r).symm k)) J
    have hL2 := equivariance_and_type_transport.le_preserved_under_equiv (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (prod_equiv_with_fin e r))
      (equivariance_and_type_transport.box_congr_left (prod_equiv_with_fin e r) q) (act' := zmod_shift_add) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine equivariance_and_type_transport.le_witness_independence (fun A hA => ?_) hL2
    have h_sum_elim_eq : (fun k : Φ × Fin (r + 1) => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) =
        fun k => (J' ((prod_equiv_with_fin e r).symm k)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
      funext k
      exact equivariance_and_type_transport.cast_congruence_trivial (a := local_embedding) ((prod_equiv_with_fin e r).apply_symm_apply k) (J' ((prod_equiv_with_fin e r).symm k))
    show (approximation_data_field_sieve_construction.iInf_mem_x fun k : Φ × Fin (r + 1) => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (prod_equiv_with_fin e r) (A o)) = _
    rw [h_sum_elim_eq]
    exact pi_congr_invariance.pi_congr_equiv_invariance (prod_equiv_with_fin e r) (fun i => (J' i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) A hA
  · intro h_27 hG'
    have hU := I.upper (fun k => h_27 ((prod_equiv_with_fin e r).symm k)) (fun k => hG' ((prod_equiv_with_fin e r).symm k))
    have threshold_bound_indexing_construction := equivariance_and_type_transport.le_preserved_under_equiv (equivariance_and_type_transport.box_congr_left (prod_equiv_with_fin e r) q) (equivariance_and_type_transport.box_congr_left (prod_equiv_with_fin e r) q₁)
      (act' := zmod_shift_add) (fun _ _ => rfl) hU
    rw [← hcard] at threshold_bound_indexing_construction
    refine equivariance_and_type_transport.le_congr_right_x (fun X hX => ?_) threshold_bound_indexing_construction
    exact pi_congr_invariance.pi_congr_equiv_invariance (prod_equiv_with_fin e r) (fun i => (h_27 i).toapproximation_data_field_sieve_construction) X hX
  · intro ζ e' hN X hX
    have h2 : (approximation_data_field_sieve_construction.iInf_mem_x fun k => (ζ ((prod_equiv_with_fin e r) ((prod_equiv_with_fin e r).symm k))).toapproximation_data_field_sieve_construction).Y
        (fun o => equivariance_and_type_transport.box_congr_left (prod_equiv_with_fin e r) q (X o)) =
        (approximation_data_field_sieve_construction.iInf_mem_x fun i => (ζ (prod_equiv_with_fin e r i)).toapproximation_data_field_sieve_construction).Y X :=
      pi_congr_invariance.pi_congr_equiv_invariance (prod_equiv_with_fin e r) (fun i => (ζ (prod_equiv_with_fin e r i)).toapproximation_data_field_sieve_construction) X hX
    have h_sum_elim_eq : (fun k => (ζ ((prod_equiv_with_fin e r) ((prod_equiv_with_fin e r).symm k))).toapproximation_data_field_sieve_construction) =
        fun k => (ζ k).toapproximation_data_field_sieve_construction := by
      funext k
      rw [(prod_equiv_with_fin e r).apply_symm_apply]
    rw [h_sum_elim_eq] at h2
    have h1 := hN (fun o => equivariance_and_type_transport.box_congr_left (prod_equiv_with_fin e r) q (X o)) (composition_preserves_property_predicate_height_bounds hb _ hX)
    calc _ = dist (I.y.Y fun o => equivariance_and_type_transport.box_congr_left (prod_equiv_with_fin e r) q (X o))
          ((approximation_data_field_sieve_construction.iInf_mem_x fun k => (ζ k).toapproximation_data_field_sieve_construction).Y fun o => equivariance_and_type_transport.box_congr_left (prod_equiv_with_fin e r) q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework

