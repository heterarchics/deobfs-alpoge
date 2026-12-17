module

public import Proofs.approximation_error_bounds_6
public import Proofs.covering_contraction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.rational_approximation_existence_2.approximation_error_bound_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

theorem approximation_error_bound_approximation_error_bound_3 {m q n : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) (hn : n ≤ m) {C_valuation_submodule_constructions_2 q_expansion_image_ball e₁ τ₁ ε₁ : ℝ}
    (J : ∀ τ : L ≃ₐ[ℚ] L, w.approximation_structure_field_sieve_construction sc.ω τ q n (a τ) C_valuation_submodule_constructions_2 q_expansion_image_ball e₁ τ₁ ε₁)
    (hst : ∀ τ, decreasing_truncated_sequence_prop n (a τ)) (he₁ : e₁ ≤ 1) {G' : ℝ} (hG : sc.G ≤ G') (hΛ : (G' / sc.e) ^ 20 ≤ sc.ω.Λ)
    (hR : C_valuation_submodule_constructions_2 ≤ G') (h_extra_bound_3 : q_expansion_image_ball ≤ G') (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : product_finite_type → vec_mod_q w.D q}
    (hX : uniform_random_variable X)
    (apply_extension : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : product_finite_type → ZMod ((P : ℕ) ^ n), w.good_reduction_condition_field_sieve_construction P n τ₁ E (w.twisted_module_map τ X)) :
    dist (span_of_finset_pairwise Finset.univ fun τ => (J τ).Y X) (R.sieve_map_definition a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * entropy_growth_bound (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  have hmono : ∀ {x : w.W.M.F} {e : ℝ}, w.approximation_sequence x sc.G sc.G e → w.approximation_sequence x G' G' e := fun h =>
    additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono (h := h) (hR := hG) (hB := hG) (he := le_rfl)
  let sc' : sieve_parameter_context := { sc with G := G', t_upper_bound := sc.t_upper_bound.trans hG, scale_bound := hΛ }
  let R' : sieve_data_structure_spectral_character_approximation w sc' c B :=
    { sieve_map_definition := R.sieve_map_definition
      eqv := fun ha hq => R.eqv ha hq
      apply_satisfies := fun X ha hq hX => R.apply_satisfies X ha hq hX
      fix := fun X ha hq hX => R.fix X ha hq hX
      approx := fun X ha hq hX => hmono (R.approx X ha hq hX)
      zero := R.zero
      h_main_bound_8 := fun m a q _ X κ hν ha hq hX hκ => by
        have h := R.h_main_bound_8 m a q X κ hν ha hq hX hκ
        unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.good_reduction_element at h ⊢
        exact ⟨h.1, hmono h.2.1, h.2.2⟩ }
  exact R'.averaged_approximation_error_bound hc ha hq hn J hst he₁ hR h_extra_bound_3 hε hX apply_extension

end spectral_character_approximation.rational_approximation_existence_2.approximation_error_bound_2

end
