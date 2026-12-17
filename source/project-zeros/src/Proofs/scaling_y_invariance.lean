module

public import Proofs.combined_jacobian_construction
public import Proofs.submodule_measure_validity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.rational_approximation_extension
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem extend_j_to_n_same_y {ω : prime_weight_structure} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {j n : ℕ}
    (ha : decreasing_truncated_sequence_prop j a) (hjn : j ≤ n) {R B e τ ε : ℝ} (J : w.approximation_structure_field_sieve_construction ω β q j a R B e τ ε) :
    ∃ J' : w.approximation_structure_field_sieve_construction ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, apply_satisfies := J.apply_satisfies, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have left_kernel_of_one_minus_eps := J.names X hX
  unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.permutation_encoding_structure at left_kernel_of_one_minus_eps ⊢
  refine prime_weight_structure.weight_exception_sum_bound.mono ω left_kernel_of_one_minus_eps le_rfl fun P _ hP E hE => ?_
  have h_k_exists_2 : uniform_random_variable E ∧ probability_x (fun o => E o ≠ w.sieve_map_definition P n (lift_vec_to_O (w.basis_poly_term β) (X o))) ≤ τ := hE
  have fourier_parity : uniform_random_variable (entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map (P : ℕ) j ∘ E) := h_k_exists_2.1.comp (reduction_injective_probabilistic_independence_bounds (p := (P : ℕ)) hjn)
  have h_main_bound_3 : ∀ o, E o = w.sieve_map_definition P n (lift_vec_to_O (w.basis_poly_term β) (X o)) →
      (entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map (P : ℕ) j ∘ E) o = w.sieve_map_definition P j (lift_vec_to_O (w.basis_poly_term β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.multiplicative_submultiplicative
    · rw [← w.reduction_compatible_with_projection hP' hjn, ZMod.castHom_apply]
    · simp [additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.sieve_map_definition, hP']
  have hpr : probability_x (fun o => (entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map (P : ℕ) j ∘ E) o ≠ w.sieve_map_definition P j (lift_vec_to_O (w.basis_poly_term β) (X o))) ≤
      probability_x (fun o => E o ≠ w.sieve_map_definition P n (lift_vec_to_O (w.basis_poly_term β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (h_main_bound_3 o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.omega_is_good.parallel_set P n a E = w.omega_is_good.parallel_set P j a (entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map (P : ℕ) j ∘ E) := by
    unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.cone_level_compatibility (w.omega_is_good.sys P h7) ha hjn h_k_exists_2.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.good_reduction_condition_field_sieve_construction P j τ (entropy_decomposition_determinant.probabilistic_independence_bounds.residual_map (P : ℕ) j ∘ E) (fun o => lift_vec_to_O (w.basis_poly_term β) (X o)) :=
    ⟨fourier_parity, hpr.trans h_k_exists_2.2⟩
  exact hP _ hH

theorem cast_Y_eq {ω : prime_weight_structure} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.approximation_structure_field_sieve_construction ω β q n a R B e τ ε) :
    (h ▸ J : w.approximation_structure_field_sieve_construction ω β q n a' R B e τ ε).Y = J.Y := by
  subst h
  rfl

theorem scaling_y_and_adjusting_parameters {ω : prime_weight_structure} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {b : ℕ → ℝ → ℝ≥0}
    {R B e τ ε e₁ : ℝ} (J : w.approximation_structure_field_sieve_construction ω β q n b R B e τ ε) (hb : decreasing_truncated_sequence_prop n b) (κ : ℝ≥0) (hκ : κ ≤ 1)
    (hω : w.tendsto_to_zero_transverse_tendsto ω) (hε : 0 ≤ ε) (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (he₁ : 0 < e₁)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (R + 2) * (B + w.supported_by_K_only * (R + 2) * Real.log (2 * (R + 2) / e))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.approximation_structure_field_sieve_construction ω β q n (κ • b) (2 * (R + 2)) (B + w.supported_by_K_only * (R + 2) * Real.log (2 * (R + 2) / e))
        (30 * e + e₁) τ (ε + e₁), ∀ X, J'.Y X = κ • J.Y X := by
  classical
  obtain ⟨J', hJ'⟩ := w.sum_of_structures_existence (Finset.univ : Finset Unit) (N := 1) (by simp) le_rfl (fun _ => b)
    (fun _ => κ) (fun _ => J) hω hε (fun _ _ => hb) (fun _ _ => hκ) hR hB he he1 he₁ rfl
    (by simpa using hΛ)
  have hst : (fun m μ => ∑ i ∈ (Finset.univ : Finset Unit), (fun _ => κ) i * (fun _ => b) i m μ) = κ • b := by
    funext m μ
    simp
  obtain ⟨h_approx_field, h_step_mean⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w (R' := 2 * (R + 2))
    (B' := B + w.supported_by_K_only * (R + 2) * Real.log (2 * (R + 2) / e)) (e' := 30 * e + e₁) (τ' := τ) (ε' := ε + e₁) (hst ▸ J')
    (le_of_eq (by simp)) (le_of_eq (by simp)) (le_of_eq (by simp)) le_rfl (le_of_eq (by simp))
  refine ⟨h_approx_field, fun X => ?_⟩
  rw [h_step_mean, cast_Y_eq w hst J', hJ' X]
  show ((Finset.univ : Finset Unit).toList.map fun _ => κ • J.Y X).foldr (· ⊞₂ ·) 0 = κ • J.Y X
  simp [entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right]

theorem approx_of_default_is_zero {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.approximation_sequence (0 : w.W.M.F) R B e := by
  have hr : step_function_threshold_probabilistic_independence_bounds (0 : w.W.M.F) 0 := ⟨(zero_approximation one_pos).2.1, (zero_approximation one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).is_rat_of, (Ext.IsRat.is_rat_of (submodule_measure_validity.zero_is_valid_vertex _) hr).mono ?_ ?_, ?_⟩
  · simp [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]; linarith
  · rw [submodule_measure_validity.functional_zero]; linarith
  · have top_val_eq : entropy_decomposition_determinant.top_val (w.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact w.W.mass
    rw [symmetry_extension.dist_eq_abs_val top_val_eq, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, abs_zero];   exact he

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.rational_approximation_extension
