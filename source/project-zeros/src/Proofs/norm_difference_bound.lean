module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.diophantine_approximation_data
public import Proofs.galois_field_decomposition
public import Proofs.zmod_covering_preservation
public import Proofs.reduction_distance_bounds
public import Proofs.product_pairwise_distance
public import Proofs.operator_norm_and_concentration
public import Proofs.indexed_set_disjointness

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.squared_norm_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem squared_norm_difference_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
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
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    |norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X)) ^ 2 - norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨pi_form_sum, h_ce_upper⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.cone_foldr_summability.inverse_power_dominates_error (L := L) (κ + k + 1)
  refine ⟨pi_form_sum + 2, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hch h_second_component_11 hap hxy htx h_bound_104 hle hQ
    hS1 hS2 alg_dep_matroid_closure q_pair hqz hadm hX hj₁ hj₂ hF hF' existence_of_differentiable_determinant_function
  have norm_inv_two_complex_le_one : 2 ≤ E.nat_matrix_to_real := (hE.mono (by omega)).1
  have h_ramification_tower := h_ce_upper E (hE.mono (by omega))
  have hchain : ∀ l, l ≤ r₂ → E.filtration_data_field_galois_approximation m l (F' l) := fun l hl =>
    ⟨F', ⟨h_second_component_11.1, fun i' hi' => h_second_component_11.2.1 i' (by omega), fun i' hi' => h_second_component_11.2.2 i' (by omega)⟩, rfl⟩
  have h_xc_apply : ∀ z, uniform_random_variable (X z) := fun z => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := X)).1 hX).1 z
  have key : ∀ b : ι → bounded_measurable_function L, (∀ z, bounded_measurable_function.is_pull_family E.g m (b z)) →
      |norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q X)) ^ 2 - ∑ z, spectral_character_approximation.automorphism_family_distance m (b z) (b z)| ≤
        (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    intro b hb
    have hT : ∀ z, spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (b z) := fun z => ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hb z⟩
    have hN : ∀ z, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (b z) (q z) (X z)) := fun z => E.ℛ.apply_satisfies _ (hT z) (hadm z) (h_xc_apply z)
    have h_nonzero_3 : ∀ z, stabilizer_of_coloring (X z) (E.ℛ.sieve_map_definition (b z) (q z) (X z)) := fun z => E.ℛ.fix _ (hT z) (hadm z) (h_xc_apply z)
    have h1 : norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q X)) ^ 2 =
        ∑ z, inner_product_form (E.ℛ.sieve_map_definition (b z) (q z) (X z)) (E.ℛ.sieve_map_definition (b z) (q z) (X z)) := by
      rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S, ← normed_smul_metric_space.norm_sq_eq_sq_norm]
      exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hX (fun z => E.ℛ.sieve_map_definition (b z) (q z) (X z)) (fun z => E.ℛ.sieve_map_definition (b z) (q z) (X z))
        hN hN h_nonzero_3 h_nonzero_3
    rw [h1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ =>
      spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ (by omega) norm_inv_two_complex_le_one (hT z) (hT z) (hadm z) (h_xc_apply z)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hon : ∀ z, bounded_measurable_function.is_pull_family E.g m (E.mk_word (F' (t z).2)) := fun z =>
    spectral_character_approximation.indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E (hchain _ (hle z).2)
  have hswap : swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y =
      fun z => E.mk_word (F' (t (Equiv.swap x y z)).2) := by
    funext z
    simp only [swap_two_indices, Equiv.swap_apply_def]
    split_ifs <;> rfl
  have hA := key _ hon
  have hB := key (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) (by rw [hswap]; exact fun z => hon _)
  have hsum : ∑ z, spectral_character_approximation.automorphism_family_distance m (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y z)
      (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y z) =
      ∑ z, spectral_character_approximation.automorphism_family_distance m (E.mk_word (F' (t z).2)) (E.mk_word (F' (t z).2)) := by
    rw [hswap]
    exact Equiv.sum_comp (Equiv.swap x y) (fun z => spectral_character_approximation.automorphism_family_distance m (E.mk_word (F' (t z).2)) (E.mk_word (F' (t z).2)))
  rw [hsum] at hB
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have sigma_zero_result : (0 : ℝ) ≤ (E.Z ^ (κ + k + 1))⁻¹ := by positivity
  have hb1 : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ :=
    (mul_le_mul_of_nonneg_left h_ramification_tower hcard0).trans (mul_le_mul_of_nonneg_right hcard sigma_zero_result)
  have hb2 : E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    rw [pow_add, pow_add, pow_one]
    field_simp
  have h_growth_bound_13 : 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have h_coeff_eq_5 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_z_nonneg]
      linarith
    calc 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = 2 * E.Z⁻¹ * (E.Z ^ k)⁻¹ := by ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := by gcongr
      _ = (E.Z ^ k)⁻¹ := one_mul _
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  rw [abs_le]
  constructor <;> linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.squared_norm_approximation

end
