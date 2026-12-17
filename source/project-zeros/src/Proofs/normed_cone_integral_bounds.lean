module

public import Proofs.diophantine_approximation_stability
public import Proofs.energy_residual_bounds
public import Proofs.index_restriction_decomposition
public import Proofs.reduction_map_monotonicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.norm_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_of_s_eq_norm (E : main_structure_spectral_character_approximation L) (y : E.w.W.M.F) : norm_from_origin (E.S.residual_map y) = norm_from_origin y :=
  (additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.restriction_preserves_invariants E.S.res y).2

theorem X_z_satisfies (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    [∀ z, NeZero (q z)] {X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)} (h : E.family_independence X) (z : ι) : uniform_random_variable (X z) :=
  (indep_pi_iff.mp h).1 z

theorem main_norm_bound_norm_integral_bounds_3 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → bounded_measurable_function L) (q : ι → ℕ) [∀ z, NeZero (q z)]
      (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (a z) (q z)) →
      E.family_independence X → norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
  intro κ
  obtain ⟨c, hc⟩ := exists_multi_dimensional_residual_bound (L := L) κ
  refine ⟨c, fun E hE ι _ _ m a q _ X hcard h_good_regime hX => ?_⟩
  have h1 := hc E hE m a q X hcard h_good_regime (X_z_satisfies E hX)
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  rw [norm_of_s_eq_norm]
  have h0 : 0 ≤ norm_from_origin (E.product_construction_diophantine_approximation_main_10 a q X) := dist_nonneg
  calc norm_from_origin (E.product_construction_diophantine_approximation_main_10 a q X) ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = E.Z ^ (2 * κ + 2) := by rw [← pow_mul]; ring_nf
    _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds (by omega)

theorem single_index_norm_bound (E : main_structure_spectral_character_approximation L) {q : ℕ} [NeZero q] (X : product_finite_type → vec_mod_q E.w.D q) (hX : uniform_random_variable X)
    (hq : q ≤ E.top) : norm_from_origin (E.S.field_access X) ^ 2 ≤ E.Z ^ 8 := by
  show norm_from_origin (E.S.residual_map (kernel_quotient_path_construction E.w.W X)) ^ 2 ≤ E.Z ^ 8
  rw [norm_of_s_eq_norm, residual_squared_equals_log_card E X hX]
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast (by omega : 1 < E.P)
  have zero_character_bounded_denominator : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (vec_mod_q E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [vec_mod_q, ZMod.card]
  set d := Fintype.card E.w.D
  set N := ⌈E.Z ^ 5⌉₊
  have hqt : (q : ℝ) ≤ (E.P : ℝ) ^ N := by
    have : q ≤ E.P ^ N := hq
    exact_mod_cast this
  have hlq : Real.log q ≤ N * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log zero_character_bounded_denominator hqt
  have hdP : (d : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have log_witness_bound : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1.le
  have h_log_bound_166 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hN : (N : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [hcard, Real.log_pow]
  have h_log_nonneg_35 : 0 ≤ Real.log E.Z := Real.log_nonneg (by linarith)
  calc (d : ℝ) * Real.log q ≤ d * (N * Real.log E.P) := mul_le_mul_of_nonneg_left hlq moller_character_formula
    _ = N * (d * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hN (hdP.trans h_log_bound_166) (mul_nonneg moller_character_formula log_witness_bound) (by positivity)
    _ ≤ E.Z ^ 8 := by
        have reduction_coordinate_height_dichotomy : E.Z ^ 5 + 1 ≤ E.Z ^ 7 := by
          have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
          have h7 : E.Z ^ 7 = E.Z ^ 5 * E.Z ^ 2 := by ring
          have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ E.Z ^ 5 by positivity)]
        calc (E.Z ^ 5 + 1) * E.Z ≤ E.Z ^ 7 * E.Z := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by linarith)
          _ = E.Z ^ 8 := by ring

theorem integral_bound_by_K_eta_norm_integral_bounds_3 (g : Parameters) (a : ℝ → ℝ≥0) (h1 : ∀ μ, a μ ≤ 1)
    (h0 : ∀ μ, (∀ i < g.K, μ ∉ g.pairing_map i) → a μ = 0) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with b_def
  have hβ := g.beta_pos_x
  have hB : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.h_eta_pos_4; positivity))
  have hsupp : ∀ μ, μ ∉ Set.Ioc g.β B → a μ = 0 := by
    intro μ hμ
    apply h0
    intro i hi hmem
    apply hμ
    obtain ⟨hl, hr⟩ := hmem
    refine ⟨lt_of_le_of_lt ?_ hl, le_trans hr ?_⟩
    · exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.h_eta_pos_4; positivity))
    · apply mul_le_mul_of_nonneg_left _ hβ.le
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ g.h_eta_pos_4.le
      exact_mod_cast hi
  have hg : Integrable ((Set.Ioc g.β B).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc g.β B) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_) hg
          (Filter.Eventually.of_forall fun μ => ?_)
        · by_cases hμ : μ ∈ Set.Ioc g.β B
          · exact div_nonneg (by positivity) (by linarith [hμ.1])
          · simp [hsupp μ hμ]
        · by_cases hμ : μ ∈ Set.Ioc g.β B
          · rw [Set.indicator_of_mem hμ]
            show (a μ : ℝ) / μ ≤ μ⁻¹
            rw [div_eq_mul_inv]
            have : 0 < μ := by linarith [hμ.1]
            calc (a μ : ℝ) * μ⁻¹ ≤ 1 * μ⁻¹ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast h1 μ) (by positivity)
              _ = μ⁻¹ := one_mul _
          · simp [hsupp μ hμ, hμ]
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (show Set.Ioc g.β B ⊆ Set.Ioi (0 : ℝ) from fun μ hμ => lt_trans hβ hμ.1)]
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le hB, integral_inv_of_pos hβ (lt_of_lt_of_le hβ hB)]
    _ = g.K * g.η := by
        rw [show B / g.β = Real.exp (g.K * g.η) by rw [b_def]; field_simp, Real.log_exp]

theorem card_aut_le_Z (E : main_structure_spectral_character_approximation L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have h2 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ E.P)) _
  exact h2.trans (h3.trans E.pow_le)

theorem bounded_coefficient_power_bound (E : main_structure_spectral_character_approximation L) {m : ℕ} {f : quotient_valid_sections L} (hf : ∀ τ j, f τ j ≤ m) (hm : (m : ℝ) ≤ E.Z) :
    automorphism_family_weight m (E.mk_word f) ≤ E.Z ^ 4 := by
  have hon := approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hf
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have k_eta_bound_2 : (E.g.K : ℝ) * E.g.η ≤ E.Z := by
    have h1 := E.exp_neg_keta_le_three_pow
    have h2 := Real.add_one_le_exp ((E.g.K : ℝ) * E.g.η)
    linarith
  have h_gamma_bound_3 : ∀ τ, single_weight_integral_sum m (E.mk_word f τ) ≤ m * E.Z := by
    intro τ
    obtain ⟨-, hT, h1⟩ := hon τ
    unfold single_weight_integral_sum
    calc ∑ k ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (E.mk_word f τ k μ : ℝ) / μ
        ≤ ∑ _k ∈ Finset.range m, E.Z :=
          Finset.sum_le_sum fun k _ => (integral_bound_by_K_eta_norm_integral_bounds_3 E.g (E.mk_word f τ k) (h1 k) (hT.2 k)).trans k_eta_bound_2
      _ = m * E.Z := by simp
  have hd := card_aut_le_Z E
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  unfold automorphism_family_weight
  calc ∑ τ, single_weight_integral_sum m (E.mk_word f τ) ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, (m : ℝ) * E.Z :=
        Finset.sum_le_sum fun τ _ => h_gamma_bound_3 τ
    _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (m * E.Z) := by simp
    _ ≤ E.Z * (E.Z * E.Z) :=
        mul_le_mul hd (mul_le_mul_of_nonneg_right hm (by linarith)) (by positivity) (by linarith)
    _ = E.Z ^ 3 := by ring
    _ ≤ E.Z ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)

end spectral_character_approximation.main_structure_spectral_character_approximation.norm_integral_bounds

end
