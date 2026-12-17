module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.diophantine_approximation_data
public import Proofs.galois_field_decomposition
public import Proofs.normed_cone_integral_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_major_arc_estimate
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem main_estimate_2 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r₁ F → E.bounded_increment_path m r₂ F' → E.distinct_indexed_pairs (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.good_norm_condition m (r₁ + r₂) Q →
      E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 2) → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, is_admissible_packing E.w E.sc m (q z)) → E.family_independence X → j₁ < E.alg_closure_zmod_p_unitary_approximation_setup → j₂ < E.alg_closure_zmod_p_unitary_approximation_setup →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
  intro κ
  obtain ⟨cN, hN⟩ := norm_integral_bounds.main_norm_bound_norm_integral_bounds_3 (L := L) κ
  refine ⟨cN, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104 hle hQ
    hS0 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 h_x_le_u hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  have parameter_size_bound : ∀ n ≤ r₁, ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (hF.2.2 n hn), h_sieve_bound_4 z⟩
  have h_size_constraints : ∀ n ≤ r₂, ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (hF'.2.2 n hn), h_sieve_bound_4 z⟩
  exact ⟨hN E hE m (fun z => E.mk_word (F (t z).1)) q X hcard (fun z => parameter_size_bound _ (hle z).1 z) h_x_le_u,
    hN E hE m (fun z => E.mk_word (F' (t z).2)) q X hcard (fun z => h_size_constraints _ (hle z).2 z) h_x_le_u⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_major_arc_estimate

end
