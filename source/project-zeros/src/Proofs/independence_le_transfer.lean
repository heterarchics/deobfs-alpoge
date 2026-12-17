module

public import Proofs.sum_type_zmod_gauss
public import Proofs.free_lattice_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.independence_and_le_transport

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.main_sieve_estimate.zmod_sum_type_constructions

private theorem independence_preserved_under_composition_independence_and_le_transport {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {A : product_finite_type → Γ}
    {X : product_finite_type → Δ'} (f : Δ' → Δ) (h : uniform_random_variable (shifted_pair A X)) (hf : uniform_random_variable fun o => f (X o)) :
    uniform_random_variable (shifted_pair A fun o => f (X o)) := by
  rw [indep_pair_iff_probabilistic_independence_bounds_3] at h ⊢
  exact ⟨h.1, hf, h.2.2.mono (fun _ _ e => e) (fun _ _ e => by rw [e])⟩

private theorem independence_is_symmetric {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : product_finite_type → Γ} {B : product_finite_type → Δ}
    (h : uniform_random_variable (shifted_pair A B)) : uniform_random_variable (shifted_pair B A) := by
  rw [indep_pair_iff_probabilistic_independence_bounds_3] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem le_transported_through_map {w : main_construction_data_additive_combinatorics_sieve} {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (f : Δ' → Δ)
    (hf : ∀ X : product_finite_type → Δ', uniform_random_variable X → uniform_random_variable fun o => f (X o)) (y' : approximation_data_field_sieve_construction w Δ')
    (hy : ∀ X : product_finite_type → Δ', uniform_random_variable X → y'.Y X = y.Y fun o => f (X o)) :
    Le (fun a d => act a (f d)) ξ y' δ := by
  refine ⟨fun d => h.1 (f d), fun A X h_mul_le_16 => ?_⟩
  have hX : uniform_random_variable X := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_mul_le_16).2.1
  rw [hy X hX]
  exact h.2 A (fun o => f (X o)) (independence_preserved_under_composition_independence_and_le_transport f h_mul_le_16 (hf X hX))

private theorem proj_commutes_with_swap {w : main_construction_data_additive_combinatorics_sieve} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : approximation_data_field_sieve_construction w (Γ × Δ))
    (X : product_finite_type → Δ) :
    (approximation_data_field_sieve_construction.proj y).Y X = (push (matrix_word_data.preimage_2 (Equiv.prodComm Δ Γ) (entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid _) y)).Y X := by
  by_cases hU : ∃ U : product_finite_type → Γ, uniform_random_variable (shifted_pair X U)
  · rw [approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj y hU.choose X (independence_is_symmetric hU.choose_spec)]
    show _ = pushforward_map_predicate_height_bounds _ X
    unfold pushforward_map_predicate_height_bounds
    rw [dite_eq_left hU]
    rfl
  · show approximation_data_field_sieve_construction.conditional_operator y X = pushforward_map_predicate_height_bounds _ X
    unfold approximation_data_field_sieve_construction.conditional_operator pushforward_map_predicate_height_bounds
    have hC : ¬∃ C : product_finite_type → Γ, uniform_random_variable (shifted_pair C X) := fun ⟨C, hC⟩ => hU ⟨C, independence_is_symmetric hC⟩
    rw [dite_eq_right hU, dite_eq_right hC]

theorem le_preserved_under_mixture_construction {w : main_construction_data_additive_combinatorics_sieve} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀]
    [DecidableEq σ₀] (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (ceiling_of_N : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)]
    [∀ i, NeZero (q' i)] [∀ α, NeZero (ceiling_of_N α)] (y : approximation_data_field_sieve_construction w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : approximation_data_field_sieve_construction w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le zmod_add_projection ξ y δ) :
    Le zmod_add_projection ξ (lifted_approximation_map N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N y ρ) δ := by
  have hk : ∀ k : σ₁ × Fin N, ((Sum.inl k.1, k.2) : (σ₁ ⊕ σ₀) × Fin N).1 ∉ right_injections_finset σ₁ σ₀ := by
    intro k; simp [right_injections_finset]
  have key : ∀ (C : chinese_remainder_ch_type N (right_injections_finset σ₁ σ₀) q ceiling_of_N) (K : complement_crt_type N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q'))
      (k : σ₁ × Fin N), crt_combine_spectral_character_approximation N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N (C, K) (Sum.inl k.1, k.2) =
        K.2 ⟨(Sum.inl k.1, k.2), hk k⟩ := by
    intro C K k
    unfold crt_combine_spectral_character_approximation
    rw [dite_eq_right (hk k)]
  have h1 := le_transported_through_map h (crt_combine_spectral_character_approximation N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N)
    (crt_combine_preserves_property N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N)
    (y.preimage_2 (crt_combine_spectral_character_approximation N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N) (crt_combine_preserves_property N _ q _ ceiling_of_N)) (fun _ _ => rfl)
  have h2 := le_monotone_under_add_right h1 ((approximation_data_field_sieve_construction.scaled_cycle (Γ := chinese_remainder_ch_type N (right_injections_finset σ₁ σ₀) q ceiling_of_N) ρ).preimage_2 Prod.fst
    (fst_preserves_property_spectral_character_approximation N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N))
  have h3 := le_map_index h2 (entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid
    (Equiv.prodComm (complement_crt_type N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q')) (chinese_remainder_ch_type N (right_injections_finset σ₁ σ₀) q ceiling_of_N)))
  have h4 := le_snd_projection
    (fst_projection_fn := fun (a : ∀ k, ZMod (Q k)) (K : complement_crt_type N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q')) (k : σ₁ × Fin N) =>
      a k + ((K.2 ⟨(Sum.inl k.1, k.2), hk k⟩).val : ZMod (Q k)))
    (fun a p => by
      funext k
      simp only [zmod_add_projection, Equiv.prodComm_apply]
      rw [show p.swap = (p.2, p.1) from rfl, key]) h3
  have h5 := le_transported_through_map h4 (zmod_pair_embedding N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q'))
    (preserves_coprime_condition N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q')) (lifted_approximation_map N (right_injections_finset σ₁ σ₀) q (extend_q_by_qprime q q') ceiling_of_N y ρ)
    (fun X _ => proj_commutes_with_swap _ _)
  convert h5 using 1
  funext a d k
  simp only [zmod_add_projection, zmod_pair_embedding]
  congr 2
  rw [ZMod.val_natCast_of_lt]
  have hl := ZMod.val_lt (d (Sum.inl k.1, k.2))
  simpa [combined_modulus, right_injections_finset] using hl

end spectral_character_approximation.main_sieve_estimate.independence_and_le_transport
