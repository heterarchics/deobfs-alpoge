module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.diophantine_approximation_data
public import Proofs.galois_field_decomposition
public import Proofs.normed_cone_integral_bounds
public import Proofs.norm_difference_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem main_estimate_2 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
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
    |norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X)) ^ 2 - norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ ∧
      norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      norm_from_origin (E.S.field_access (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ norm_from_origin (E.S.field_access (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      automorphism_family_weight m (E.mk_word (F (i + 1))) + ∑ z : subtype_ne_two_elements_diophantine_approximation_main_10 x y, automorphism_family_weight m (E.mk_word (F (t z.1).1)) ≤ E.Z ^ (2 * κ + 8) ∧
      automorphism_family_weight m (E.mk_word (F' (j + 1))) + ∑ z : subtype_ne_two_elements_diophantine_approximation_main_10 x y, automorphism_family_weight m (E.mk_word (F' (t z.1).2)) ≤ E.Z ^ (2 * κ + 8) ∧
      automorphism_family_weight m (E.mk_word (F (i + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ automorphism_family_weight m (E.mk_word (F i)) ≤ E.Z ^ (2 * κ + 8) ∧
      automorphism_family_weight m (E.mk_word (F' (j + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ automorphism_family_weight m (E.mk_word (F' j)) ≤ E.Z ^ (2 * κ + 8) := by
  intro κ k
  obtain ⟨cN, hN⟩ := norm_integral_bounds.main_norm_bound_norm_integral_bounds_3 (L := L) κ
  obtain ⟨cS, hS⟩ := squared_norm_approximation.squared_norm_difference_bound hH κ k
  refine ⟨max cN cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104 hle hQ
    hS0 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 h_x_le_u hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  have h_nonneg_30 : E.valid_encoding_structure_conditional_midpoint_protocol cN := hE.mono (le_max_left _ _)
  have h_intro_39 : E.valid_encoding_structure_conditional_midpoint_protocol cS := hE.mono (le_max_right _ _)
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_four_le_b_pow : E.Z ^ 4 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ jac_det_field (by omega)
  have eight_ne_zero : E.Z ^ 8 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ jac_det_field (by omega)
  have parameter_size_bound : ∀ n ≤ r₁, ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (hF.2.2 n hn), h_sieve_bound_4 z⟩
  have h_size_constraints : ∀ n ≤ r₂, ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, witt_map_eq, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (hF'.2.2 n hn), h_sieve_bound_4 z⟩
  have hx := hle x
  have hy := hle y
  rw [htx] at hx
  rw [h_bound_104] at hy
  have hNF := hN E h_nonneg_30 m (fun z => E.mk_word (F (t z).1)) q X hcard (fun z => parameter_size_bound _ (hle z).1 z) h_x_le_u
  have bounded_height_ext := hN E h_nonneg_30 m (fun z => E.mk_word (F' (t z).2)) q X hcard (fun z => h_size_constraints _ (hle z).2 z) h_x_le_u
  have h_swap_bound := hN E h_nonneg_30 m (swap_two_indices (fun z => E.mk_word (F' (t z).2)) x y) q X hcard (fun z => by
    simp only [swap_two_indices]
    split_ifs
    · exact h_size_constraints _ (hle y).2 z
    · exact h_size_constraints _ (hle x).2 z
    · exact h_size_constraints _ (hle z).2 z) h_x_le_u
  have entry_valuation_bound : ∀ n : ℕ, (n * E.Υ ≤ E.top ∨ n = E.top) → n ≤ E.top := by
    intro n hn
    rcases hn with hn | hn
    · exact le_trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne _))) hn
    · exact hn.le
  have norm_sq_bound_5 : norm_from_origin (E.S.field_access (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (norm_integral_bounds.single_index_norm_bound E (X x) (norm_integral_bounds.X_z_satisfies E h_x_le_u x) ?_) eight_ne_zero
    rw [q_pair]
    exact entry_valuation_bound _ hS2.2.2
  have h_norm_bound_4 : norm_from_origin (E.S.field_access (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (norm_integral_bounds.single_index_norm_bound E (X y) (norm_integral_bounds.X_z_satisfies E h_x_le_u y) ?_) eight_ne_zero
    rw [hqz y (Ne.symm hxy)]
    exact entry_valuation_bound _ hS0.2.2
  have hM : ∀ n ≤ r₁, automorphism_family_weight m (E.mk_word (F n)) ≤ E.Z ^ 4 := fun n hn =>
    norm_integral_bounds.bounded_coefficient_power_bound E (hF.2.2 n hn) witt_map_eq
  have hM' : ∀ n ≤ r₂, automorphism_family_weight m (E.mk_word (F' n)) ≤ E.Z ^ 4 := fun n hn =>
    norm_integral_bounds.bounded_coefficient_power_bound E (hF'.2.2 n hn) witt_map_eq
  have hsum : ∀ (G : ι → ℝ) (a₀ : ℝ), a₀ ≤ E.Z ^ 4 → (∀ z, G z ≤ E.Z ^ 4) →
      a₀ + ∑ z : subtype_ne_two_elements_diophantine_approximation_main_10 x y, G z.1 ≤ E.Z ^ (2 * κ + 8) := by
    intro G a₀ ha hG
    have hc : (Fintype.card (subtype_ne_two_elements_diophantine_approximation_main_10 x y) : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hcard
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ jac_det_field
    have h2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
    have hp : 0 ≤ E.Z ^ κ * E.Z ^ 4 := by positivity
    have h4 : E.Z ^ 4 ≤ E.Z ^ κ * E.Z ^ 4 := le_mul_of_one_le_left (by positivity) h1
    calc a₀ + ∑ z : subtype_ne_two_elements_diophantine_approximation_main_10 x y, G z.1 ≤ E.Z ^ 4 + ∑ _z : subtype_ne_two_elements_diophantine_approximation_main_10 x y, E.Z ^ 4 :=
          add_le_add ha (Finset.sum_le_sum fun z _ => hG z.1)
      _ = E.Z ^ 4 + (Fintype.card (subtype_ne_two_elements_diophantine_approximation_main_10 x y) : ℝ) * E.Z ^ 4 := by
          simp [Finset.sum_const, Finset.card_univ]
      _ ≤ E.Z ^ 4 + E.Z ^ κ * E.Z ^ 4 := by
          gcongr
      _ ≤ 2 * (E.Z ^ κ * E.Z ^ 4) := by linarith
      _ ≤ E.Z * (E.Z ^ κ * E.Z ^ 4) := mul_le_mul_of_nonneg_right h2 hp
      _ = E.Z ^ (κ + 5) := by ring
      _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ jac_det_field (by omega)
  refine ⟨hS E h_intro_39 m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 witt_map_eq hmn hr hF hF' h_mem_4 hxy htx h_bound_104 hle hQ
      hS0 hS2 alg_dep_matroid_closure q_pair hqz h_sieve_bound_4 h_x_le_u hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function, hNF, bounded_height_ext, h_swap_bound, norm_sq_bound_5, h_norm_bound_4,
    hsum _ _ (hM _ hx.1) (fun z => hM _ (hle z).1), hsum _ _ (hM' _ hx.2) (fun z => hM' _ (hle z).2),
    (hM _ hx.1).trans h_four_le_b_pow, (hM _ hy.1).trans h_four_le_b_pow, (hM' _ hx.2).trans h_four_le_b_pow, (hM' _ hy.2).trans h_four_le_b_pow⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds

end
