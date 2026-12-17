module

public import Proofs.sieve_cone_construction
public import Proofs.crt_approximation_existence
public import Proofs.sieve_cone_approximation
public import Proofs.galois_averaging_bound
public import Proofs.zmod_lift_independence
public import Proofs.modular_approximation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem monotone_in_parameters_sieve_cone_convolution_main_constructions {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e e' δ δ' : ℝ} (h : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x e δ) (he : e ≤ e') (hδ : δ ≤ δ') : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x e' δ' := by
  obtain ⟨g, hg0, independent_on_Z, hm⟩ := h
  exact ⟨g, hg0, independent_on_Z.trans he, prime_weight_structure.weight_exception_sum_bound.mono ω hm hδ fun P _ hP => hP.trans (by linarith)⟩

open Classical in
theorem enter {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n N k M r : ℕ}
    (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_c0_le_one_2 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (h_aeval_in_p_2 : ∀ P ∈ ω.S, r < (P : ℕ)) {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] (hq3_2 : q₃ = q₂ * m) (h_det_norm_lower_bound : valuation_and_integral_element_tools ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (hq₂ : w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂)
    (h_parameter_size_constraints : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₃)
    (hK : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • quaternion_lie_algebra_lift (n := k) f h η r ν.1 ν.2.1)
    {B₁ e₁ : ℝ} (hB : B₁ ≤ G) (he : e₁ ≤ 1)
    (hQ : w.omega_is_good.compatibility_condition_extension_data_boundedness ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • quaternion_lie_algebra_lift (n := k) f h η r ν.1 ν.2.1) (fun _ => q₃) B₁ e₁)
    (v : ℤ) (boolean_component_weight : 1 ≤ v ∧ v ≤ 3) :
    corner_distance_structure w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i) (fun P _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n)))
      (S ^ 5) (B₁ + S ^ 31) (e₁ + 1 / S) (S⁻¹ ^ 11) := by
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  haveI : NeZero m := ⟨fun h0 => by
    have h4 : (0 : ℝ) < 4 ^ r * S ^ 30 := by positivity
    rw [h0] at hm
    push_cast at hm
    linarith⟩
  obtain ⟨U₀, hU₀, hI⟩ := exists_independent_rename ((Fin N × Fin k × Fin M) × Fin (r + 1) → vec_mod_q w.D m) one_point_weighted_sum_probabilistic_independence_bounds.1
  have hZU : uniform_random_variable (shifted_pair (fun o ν => Z ν o) fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => U₀ o ν) := by
    have hZ' : uniform_random_variable (fun o (ν : (Fin N × Fin k × Fin M) × Fin (r + 1)) => Z ν o) :=
      ⟨one_point_weighted_sum_probabilistic_independence_bounds.1, fun c => (one_point_weighted_sum_probabilistic_independence_bounds.2 c).trans (by congr!)⟩
    have h2 := independent_family_measure.indep_equiv_map (sieve_projection_bounds.indep_pair_uniform hU₀ hZ' hI) (Equiv.prodComm _ _)
    exact ⟨h2.1, fun c => (h2.2 c).trans (by congr!)⟩
  obtain ⟨matrix_block_diagonal_support, hb_cast_k, hoff⟩ := hU₀.indep_implies_exists_basis hI
  have h_coe_to_nnreal_le : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0]
  have h_kernel_cond : ∀ P ∈ ω.S, ∀ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) μ,
      (c₀ • quaternion_lie_algebra_lift (n := k) f h η r ν.1 ν.2.1) 0 μ ≤ S.toNNReal := fun P hP ν μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]
    exact (hK.1 P hP).2 ν 0 μ
  have hX := crt_approximation_existence.combined_zmod_preserves_property w hq3_2 v Z (fun ν o => U₀ o ν) hZU
  obtain ⟨y, hy, h_approx_bound_11⟩ := existence_integer_valued hreg.2.1 (hQ _ hX)
  have hat : ∀ P, P ∈ ω.S → ∃ E' : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D → product_finite_type → ZMod ((P : ℕ) ^ n),
      additive_combinatorics_sieve.valid_modular_assignment (delta_i S) E' (fun ν => entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O (crt_approximation_existence.combine_zmod_values_via_crt w q₂ m q₃ v Z (fun ν o => U₀ o ν) ν)) ∧
      ∀ E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
        w.evasion_condition_field_sieve_construction_2 P n (delta_i S) E (fun ν => w.twisted_module_map 1 (Z ν)) →
        dist (spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.single_step (w.A.res P) matrix_block_diagonal_support S.toNNReal
            (w.omega_is_good.cone_module_from_family P n (fun ν => c₀ • quaternion_lie_algebra_lift (n := k) f h η r ν.1 ν.2.1) E'))
          (construct_modular_element w P n (fun β i => c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i)
            (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := fun P hP =>
    crt_approximation_existence.main_approximation_existence_crt_approximation_existence hreg (fun β i => c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i) hK hcard hq3_2 h_det_norm_lower_bound hm h_parameter_size_constraints v boolean_component_weight Z
      (fun ν o => U₀ o ν) hZU matrix_block_diagonal_support hb_cast_k hoff S.toNNReal h_coe_to_nnreal_le h_kernel_cond hP
  choose! E' exceptional_set_density h_e_def using hat
  have hc := h_approx_bound_11 E' exceptional_set_density
  have h_volume_ne_top : norm_from_origin (matrix_block_diagonal_support.top w.W) ^ 2 ≤ S ^ 2 := by
    rw [hb_cast_k.top, norm_sq_W_eq_H hb_cast_k.depends_on]
    refine (additive_combinatorics_sieve.entropy_upper_bound_log_card hb_cast_k.depends_on).trans ?_
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hd : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D ≤ S := by
      rw [← additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.galois_card_eq_D_card w]
      simpa [Fintype.card_prod, Nat.cast_mul] using hcard
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have h_log_nonneg_59 : 0 ≤ Real.log m := Real.log_nonneg hm1
    rcases isEmpty_or_nonempty ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) with hE | hN
    · have hc0 := Fintype.card_eq_zero (α := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D)
      have h0 : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D = 0 := by
        simp only [Fintype.card_prod] at hc0 ⊢
        have h_c0_ne_zero : ((Fintype.card (Fin N) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D) : ℕ) : ℝ) = 0 := by exact_mod_cast hc0
        push_cast at h_c0_ne_zero ⊢
        linarith [h_c0_ne_zero, show ((Fintype.card (Fin N) : ℝ) * (Fintype.card (Fin k) * Fintype.card (Fin M)) *
            (Fintype.card (Fin (r + 1)) * Fintype.card w.D)) = (Fintype.card (Fin N) : ℝ) *
            (Fintype.card (Fin k) * Fintype.card (Fin M) * Fintype.card (Fin (r + 1))) * Fintype.card w.D by ring]
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S ^ 2 := by rw [h0, zero_mul]; positivity
    · obtain ⟨α⟩ := hN
      have hq := (h_parameter_size_constraints α).1
      have integrality_iff_real_cast : (m : ℝ) ≤ q₃ := by
        rw [hq3_2]
        push_cast
        have : (1 : ℝ) ≤ q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
        nlinarith
      have nonvanishing_log_representation : Real.log m ≤ S := (Real.log_le_log (by linarith) integrality_iff_real_cast).trans hq
      calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * (Fintype.card w.D * Real.log m)
          = ((Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) : ℝ) * Fintype.card w.D) * Real.log m := by
            ring
        _ ≤ S * S := mul_le_mul hd nonvanishing_log_representation h_log_nonneg_59 hS0
        _ = S ^ 2 := by ring
  have h_fact_dvd : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨y', hy', hc'⟩ := approximation_bound_exists_sieve_cone_convolution_main_constructions.single_step hreg hy h_fact_dvd hB hc matrix_block_diagonal_support h_volume_ne_top h_coe_to_nnreal_le
  refine ⟨y', ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩, fun E hE => ?_⟩
  · have im_lower_bound_relaxation : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_iterate_product_bound : 2 * S ^ 4 ≤ S ^ 5 := by
      rw [pow_succ]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 4]
    linarith
  · have h_pow_le_8 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  · have alg_hom_result := approximation_bound_exists_sieve_cone_convolution_main_constructions.move hc' (η := 1 / (2 * S)) (by positivity) fun P hP => h_e_def P hP (E P) (hE P hP)
    refine monotone_in_parameters_sieve_cone_convolution_main_constructions alg_hom_result ?_ ?_
    · have : 1 / (2 * S) ≤ 1 / S := by gcongr; linarith
      linarith
    · have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ S⁻¹ := inv_nonneg.mpr hS0
      have hi1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have := pow_le_pow_of_le_one kernel_preservation_bounded_height_polynomials_and_eigenform_exi hi1 (show 11 ≤ 12 by norm_num)
      linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
