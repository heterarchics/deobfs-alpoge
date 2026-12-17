module

public import Proofs.diophantine_approximation_stability
public import Proofs.exchange_lemma_bound
public import Proofs.local_exchange_main_bound
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem swap (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r₁ F → E.bounded_increment_path m r₂ F' → E.distinct_indexed_pairs (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.good_norm_condition m (r₁ + r₂) Q →
      E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 2) → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, is_admissible_packing E.w E.sc m (q z)) → E.family_independence X →
      E.pairwise_inner_product F F' t q X ≤
        E.pairwise_inner_product F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := exchange_lemma_bound hH κ k
  obtain ⟨c₂, h₂⟩ := local_exchange_main_bound hH κ k
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104 hle hQ hS1 hS2 alg_dep_matroid_closure
    q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps
  have hi : i < r₁ := by
    have h := (hle x).1
    rw [htx] at h
    exact h
  have hj : j < r₂ := by
    have h := (hle x).2
    rw [htx] at h
    exact h
  obtain ⟨τ, j₁, hj₁, reduce_polynomial_identity_to_S⟩ := hF.2.1 i hi
  obtain ⟨τ', j₂, hj₂, h_index_bound_2⟩ := hF'.2.1 j hj
  by_cases hk : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
  · exact h₁ E (valid_encoding_structure_conditional_midpoint_protocol.mono (le_max_left _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF
      hF' h_mem_4 hxy htx h_bound_104 hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ reduce_polynomial_identity_to_S h_index_bound_2 hk
  · exact h₂ E (valid_encoding_structure_conditional_midpoint_protocol.mono (le_max_right _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF
      hF' h_mem_4 hxy htx h_bound_104 hle hQ hS1 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 left_kernel_of_one_minus_eps hj₁ hj₂ reduce_polynomial_identity_to_S h_index_bound_2 hk

end spectral_character_approximation.main_structure_spectral_character_approximation

end
