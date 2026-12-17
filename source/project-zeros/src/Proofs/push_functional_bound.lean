module

public import Proofs.sum_type_zmod_gauss
public import Proofs.zmod_cast_combined_modulus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.independence_and_le_transport

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.main_sieve_estimate.zmod_sum_type_constructions

variable {w : main_construction_data_additive_combinatorics_sieve} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem push_functional_bound (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (F₀ : ∀ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ right_injections_finset σ₁ σ₀}, approximation_data_field_sieve_construction w (ZMod (extend_q_by_qprime q q' k.1.1)))
    (F₁ : ∀ α, approximation_data_field_sieve_construction w (ZMod (q α))) :
    corner_distance_structure (push (preimage_2 (sum_type_zmod_inclusion N q q') (sum_type_zmod_isometry N q q')
        ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x F₀) (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ right_injections_finset σ₁ σ₀} => F₁ k.1.1)).preimage_2
          (zmod_pair_embedding N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q')) (preserves_coprime_condition N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q')))))
      (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)) 0 := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := exists_independent_rename (∀ k : σ₀ × Fin N, ZMod (q' k.1)) hX.1
  have h_x_le_u : uniform_random_variable (shifted_pair X U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hUX.symm⟩
  rw [push_y_evaluates_component _ X U h_x_le_u]
  set b : product_finite_type → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (spectral_character_approximation.combined_modulus N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') k) :=
    fun o => sum_type_zmod_inclusion N q q' (shifted_pair X U o)
  have h_exists_3 : uniform_random_variable b := composition_preserves_property_predicate_height_bounds (sum_type_zmod_isometry N q q') _ h_x_le_u
  set Z₂ := fun o => (spectral_character_approximation.zmod_pair_embedding N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') (b o)).1
  set Z₃ := fun o => (spectral_character_approximation.zmod_pair_embedding N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') (b o)).2
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (shifted_pair Z₂ Z₃) := preserves_coprime_condition N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') b h_exists_3
  obtain ⟨h_indep_pair_29, indep_pair_component, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 one_point_weighted_sum_probabilistic_independence_bounds
  have h_approx_bound_23 : ∀ o (k : σ₁ × Fin N), Z₃ o (equiv_sigma1_fin_to_complement N k) = X o k := by
    intro o k
    exact zmod_cast_roundtrip_eq_id (inl_eval N q q' k.1 k.2) (X o k)
  have h_sum_elim_eq : measurable_wrt X Z₃ := by
    intro ω ω' h
    funext k
    rw [← h_approx_bound_23 ω k, ← h_approx_bound_23 ω' k, h]
  have hY : ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x F₀) (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ right_injections_finset σ₁ σ₀} =>
      F₁ k.1.1))).Y (shifted_pair Z₂ Z₃) = (approximation_data_field_sieve_construction.iInf_mem_x F₀).Y Z₂ ⊞₂
        (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ right_injections_finset σ₁ σ₀} => F₁ k.1.1).Y Z₃ := rfl
  change dist (preserves_truncation X ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x F₀) (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ right_injections_finset σ₁ σ₀} =>
      F₁ k.1.1)).Y (shifted_pair Z₂ Z₃))) _ ≤ 0
  rw [hY, projection_ignores_independent_summand hI h_sum_elim_eq (zero_implies_vanishing_under_hypothesis w.A.prod ((approximation_data_field_sieve_construction.iInf_mem_x F₀).mean Z₂ h_indep_pair_29))
    ((approximation_data_field_sieve_construction.iInf_mem_x F₀).fix Z₂ h_indep_pair_29) ((approximation_data_field_sieve_construction.iInf_mem_x _).fix Z₃ indep_pair_component)]
  obtain ⟨hypothesis_name_2, hindep⟩ := indep_pi_iff.1 indep_pair_component
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family hindep (x := fun k => (F₁ k.1.1).Y fun o => Z₃ o k)
    fun k => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((F₁ k.1.1).mean _ (hypothesis_name_2 k)), (F₁ k.1.1).fix _ (hypothesis_name_2 k)⟩
  have hasFDeriv_re_of_hasDerivAt : (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ right_injections_finset σ₁ σ₀} => F₁ k.1.1).Y Z₃ =
      (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X := by
    change span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
    rw [← Finset.map_univ_equiv (equiv_sigma1_fin_to_complement (σ₀ := σ₀) N),
      convex_finset_sum_and_digit_independence.sum_embedding_map cone_indep_bounds (equiv_sigma1_fin_to_complement N).toEmbedding fun k _ => hmem _]
    refine finset_sum_congr_modular_pair_constructions fun k _ => ?_
    change (F₁ (Sum.inl k.1)).Y (fun o => Z₃ o (equiv_sigma1_fin_to_complement N k)) = _
    simp only [h_approx_bound_23]
  have hfix : preserves_truncation X ((approximation_data_field_sieve_construction.iInf_mem_x fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X) =
      (approximation_data_field_sieve_construction.iInf_mem_x fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X :=
    katet_metric_space.proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed X).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed X).2) ((approximation_data_field_sieve_construction.iInf_mem_x _).fix X hX)
  rw [hasFDeriv_re_of_hasDerivAt, hfix, dist_self]

end spectral_character_approximation.main_sieve_estimate.independence_and_le_transport
