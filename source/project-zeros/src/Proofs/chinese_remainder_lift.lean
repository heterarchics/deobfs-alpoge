module
public import Proofs.lwe_rounding_error
public import Proofs.sum_type_zmod_gauss
public import Proofs.foldr_sum_decomposition
public import Proofs.free_lattice_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem bijective_2 {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => zmod_shift_add a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [zmod_shift_add] using this
  · funext i
    simp [zmod_shift_add]

theorem lifting_approximation_sum_type {sc : sieve_parameter_context} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {N : ℕ}
    {q : σ₁ ⊕ σ₀ → ℕ} [∀ α, NeZero (q α)] {p : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}
    (y : approximation_data_field_sieve_construction w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)))
    (h : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun k : (σ₁ ⊕ σ₀) × Fin N => p k.1) y lo U δ)
    {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)] (prod_monic : ∀ j, (q (Sum.inr j) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (h_log_ineq_7 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U) (J₀ : ∀ j, w.field_sieve_data sc (Q₀ j) (p (Sum.inr j)))
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (hQ : ∀ k, (q (Sum.inl k.1) : ℝ) * sc.T ^ 10 ≤ Q k)
    (hQl : ∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) (J : ∀ k, w.field_sieve_data sc (Q k) (p (Sum.inl k.1))) :
    Le main_sieve_estimate.zmod_sum_type_constructions.zmod_add_projection (approximation_data_field_sieve_construction.iInf_mem_x fun k => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y
      (δ * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N))) := by
  let quadratic_form_eval_sieve_constructions : (σ₁ ⊕ σ₀) × Fin N → ℕ := fun k => Sum.elim (fun s => Q (s, k.2)) Q₀ k.1
  have hQf : ∀ k, NeZero (quadratic_form_eval_sieve_constructions k) := fun k => by
    rcases k with ⟨s | j, i⟩
    · exact (inferInstance : NeZero (Q (s, i)))
    · exact (inferInstance : NeZero (Q₀ j))
  let congruence_vanishing_with_moment_data : ∀ k, w.field_sieve_data sc (quadratic_form_eval_sieve_constructions k) (p k.1) := fun k =>
    Prod.rec (motive := fun k => w.field_sieve_data sc (quadratic_form_eval_sieve_constructions k) (p k.1))
      (fun s i => Sum.rec (motive := fun s => w.field_sieve_data sc (quadratic_form_eval_sieve_constructions (s, i)) (p s)) (fun s => J (s, i)) (fun j => J₀ j) s) k
  have q_pow_t_bound : ∀ k, (q k.1 : ℝ) * sc.T ^ 10 ≤ quadratic_form_eval_sieve_constructions k := by
    rintro ⟨s | j, i⟩
    · exact hQ (s, i)
    · exact prod_monic j
  have log_bounds : ∀ k, lo ≤ Real.log (quadratic_form_eval_sieve_constructions k) ∧ Real.log (quadratic_form_eval_sieve_constructions k) ≤ U := by
    rintro ⟨s | j, i⟩
    · exact hQl (s, i)
    · exact h_log_ineq_7 j
  have h_measure_bound_4 := h quadratic_form_eval_sieve_constructions q_pow_t_bound log_bounds congruence_vanishing_with_moment_data
  let d : (σ₁ × Fin N) ⊕ (σ₀ × Fin N) ≃ (σ₁ ⊕ σ₀) × Fin N := (Equiv.sumProdDistrib σ₁ σ₀ (Fin N)).symm
  let e := (zmod_equidistribution_main.pi_zmod_sum_equiv_prod d.symm quadratic_form_eval_sieve_constructions).symm
  have h3 := le_equiv_reindex h_measure_bound_4 e
  have hfst : ∀ (pr : (∀ a, ZMod (quadratic_form_eval_sieve_constructions (d (Sum.inl a)))) × (∀ b, ZMod (quadratic_form_eval_sieve_constructions (d (Sum.inr b)))))
      (shifted_val_difference : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)),
      (e.symm (zmod_shift_add (e pr) shifted_val_difference)).1 = main_sieve_estimate.zmod_sum_type_constructions.zmod_add_projection (Q := Q) pr.1 shifted_val_difference := by
    intro pr shifted_val_difference
    funext a
    have h1 : e pr (d (Sum.inl a)) = pr.1 a :=
      congrArg (fun z => z.1 a) ((zmod_equidistribution_main.pi_zmod_sum_equiv_prod d.symm quadratic_form_eval_sieve_constructions).apply_symm_apply pr)
    show e pr (d (Sum.inl a)) + ((shifted_val_difference (d (Sum.inl a))).val : ZMod (quadratic_form_eval_sieve_constructions (d (Sum.inl a)))) = _
    rw [h1]
    rfl
  have h4 := le_fst_projection (fst_projection_fn := fun (B : ∀ a, ZMod (Q a)) (shifted_val_difference : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)) =>
      main_sieve_estimate.zmod_sum_type_constructions.zmod_add_projection (Q := Q) B shifted_val_difference)
    (fun shifted_val_difference => bijective_2 (fun a : σ₁ × Fin N => shifted_val_difference (Sum.inl a.1, a.2))) hfst h3
  have hn : matrix_word_data.corner_distance_structure (push (preimage_2 e (matrix_word_data.equiv_is_valid e) (approximation_data_field_sieve_construction.iInf_mem_x fun k => (congruence_vanishing_with_moment_data k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (approximation_data_field_sieve_construction.iInf_mem_x fun k => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) 0 := by
    intro X hX
    have h_push_eq : push (preimage_2 e (matrix_word_data.equiv_is_valid e) (approximation_data_field_sieve_construction.iInf_mem_x fun k => (congruence_vanishing_with_moment_data k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) =
        canonical_submodule_pair.map_box_to_summand d (approximation_data_field_sieve_construction.iInf_mem_x fun k => (congruence_vanishing_with_moment_data k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) := by
      unfold canonical_submodule_pair.map_box_to_summand
      congr 1
      exact canonical_submodule_pair.map_congruence_equal_functions (canonical_submodule_pair.box_map_inverse_characterization d).symm _ _ _
    rw [h_push_eq, canonical_submodule_pair.y_component_sum_decomposition d (fun k => (congruence_vanishing_with_moment_data k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) X hX]
    exact le_of_eq (dist_self _)
  have reduction_coordinate_height_dichotomy := le_approximate_triangle h4 hn
  exact le_monotone_in_delta reduction_coordinate_height_dichotomy (le_of_eq (by ring))

end spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly
