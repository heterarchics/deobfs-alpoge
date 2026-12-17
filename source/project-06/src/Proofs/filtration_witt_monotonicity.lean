import Proofs.filtration_null_space

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace weight_monotonicity

theorem valuation_set_monotone_valuation_set_filtration_properties (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end weight_monotonicity

theorem filtration_evaluation_compatibility (h₁ : null_space_monotonicity) (h₂ : filtration_scaling_compatibility) (h₃ : witt_vector_eval_commute) (h₄ : witt_poly_ghost_components)
    (h₅ : evaluation_index_map_compatibility_filtration_height_bounds_3) (h₆ : variable_map_preserves_X) (h₇ : eval2_rename_witt_vector_compatibility_filtration_height_bounds_2) : null_space_halving_reduction := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Sum.inl : ι → triple_sum_type ι s) with hψ
  have degree_le_x : k ≤ k' := by omega
  have hd : (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k).map ψ.toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : triple_sum_type ι s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    have := (h₂ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (triple_sum_type ι s) n Sum.inl 1 1 1 k zero_le_one (fun _ => by simp)).1
    simpa using this
  have hd' : (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k).map ψ.toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : triple_sum_type ι s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k' :=
    hd.trans (weight_monotonicity.valuation_set_monotone_valuation_set_filtration_properties p _ _ _ (by exact_mod_cast degree_le_x))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : triple_sum_type ι s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (quadratic_aux_polynomial ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)) := fun i =>
    h₇ p ι (triple_sum_type ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (triple_sum_type ι s) κ (pair_sum_type κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : triple_sum_type ι s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (quadratic_aux_polynomial ρ u m i))
    degree_le_x hr
  have is_unit_preserved_under_ring_map := h₁ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (triple_sum_type ι s) κ (pair_sum_type κ s) Unit n k k' s ψ _ _ τ (weight_function_triple τ) γ
    (fun j => γ j / 2) (fun j _ => map_stab p _ _ (X (u j)) ^ g j)
    (fun j _ => map_stab p _ _ (X (variable_index_map_filtration_height_bounds u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ Witt_null_submodule_construction p n k' (quadratic_aux_polynomial ρ u m) (variable_index_map_filtration_height_bounds u s) g (weight_function_triple τ) (fun j => γ j / 2) s :=
      is_unit_preserved_under_ring_map (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι (triple_sum_type ι s) n Sum.inl τ (weight_function_triple τ) (1 / 2) (γ j) (by norm_num)
      (fun l => by simp [weight_function_triple]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (map_stab p _ _ (X (u j)) ^ g j) = map_stab p (fun _ : triple_sum_type ι s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : variable_index_map_filtration_height_bounds u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [variable_index_map_filtration_height_bounds, hj]
    rw [hb]
    refine h₄ p (triple_sum_type ι s) (pair_sum_type κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩) (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [quadratic_aux_polynomial]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
