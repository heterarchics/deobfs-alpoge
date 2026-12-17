module
public import Proofs.extended_index_valuation
public import Proofs.combined_jacobian_sieve
public import Proofs.bounded_orbit_measure_convexity
public import Proofs.step_function_integration_2
public import Proofs.projection_module_properties
public import Proofs.field_approximation_condition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure.field_sum_quality_preservation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_vanishing_preservation (w : main_construction_data_additive_combinatorics_sieve L) {ι : Type} (s : Finset ι) (x : ι → w.W.M.F)
    (hx : ∀ i ∈ s, (x i).step_mean = 0) : (span_of_finset_pairwise s x).step_mean = 0 := by
  unfold span_of_finset_pairwise
  have h0 : (0 : w.W.M.F).step_mean = 0 := (Ext.IsRat.integrable_zero_2 : w.IsRat 0 0 0).mean
  have key : ∀ l : List ι, (∀ i ∈ l, (x i).step_mean = 0) → ((l.map x).foldr (· ⊞₂ ·) 0).step_mean = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hx i (Finset.mem_toList.1 hi)

theorem approx_of_default_is_zero (w : main_construction_data_additive_combinatorics_sieve L) {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.approximation_sequence (0 : w.W.M.F) R B e :=
  ⟨0, (Ext.IsRat.integrable_zero_2 : w.IsRat 0 0 0).mono hR hB, by simpa using he⟩

theorem sum_quality_amplification (w : main_construction_data_additive_combinatorics_sieve L) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {X β R₀ B₀ e₀ : ℝ} (hX : 100 ≤ X) (hβ : 1 ≤ β)
    (hR₀ : 1 ≤ R₀) (h_r0_le_x : R₀ ≤ X) (hNX : (N : ℝ) ≤ X) (h_diff_at_zero : (Fintype.card w.D : ℝ) ≤ X)
    (c_le_x : w.supported_by_K_only ≤ X) (he₀ : 0 < e₀) (h_one_le_half_div : e₀ ≤ 1) (h_inv_e0_le_x : e₀⁻¹ ≤ X) (hB₀ : 0 ≤ B₀)
    (h_b0_le_beta_x8 : B₀ ≤ β * X ^ 8) (hΛ : β * X ^ 20 ≤ ω.Λ) (hx0 : ∀ i ∈ s, (x i).step_mean = 0)
    (hx : ∀ i ∈ s, w.approximation_sequence (x i) R₀ B₀ e₀) :
    w.approximation_sequence (span_of_finset_pairwise s x) (X ^ 3) (β * X ^ 10) (20 * N * e₀) := by
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hc1 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans w.card_D_le_bound
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith
  set S : ℝ := N * (R₀ + 2) with h_s_def_3
  have hS0 : 0 ≤ S := by positivity
  have hS : S ≤ 2 * X ^ 2 := by
    have : S ≤ X * (X + 2) := mul_le_mul hNX (by linarith) (by linarith) h_log_height_nonneg_3
    nlinarith [mul_nonneg h_log_height_nonneg_3 (show 0 ≤ X - 2 by linarith)]
  have zero_character_bounded_denominator : 0 ≤ 2 * S / e₀ := by positivity
  have hq : 2 * S / e₀ ≤ X ^ 4 := by
    rw [div_eq_mul_inv]
    have : 2 * S * e₀⁻¹ ≤ (4 * X ^ 2) * X := mul_le_mul (by linarith) h_inv_e0_le_x (by positivity) (by positivity)
    have h3 : 0 ≤ X ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h3]
  have h_indicator_sum : Real.log (2 * S / e₀) ≤ X ^ 4 := (Real.log_le_self zero_character_bounded_denominator).trans hq
  have H_product_rule : w.supported_by_K_only * N * S ≤ X * X * (2 * X ^ 2) :=
    mul_le_mul (mul_le_mul c_le_x hNX valuation_bound_submodule_2 h_log_height_nonneg_3) hS hS0 (by positivity)
  have log_height_bound_2 : w.supported_by_K_only * N * S * Real.log (2 * S / e₀) ≤ X * X * (2 * X ^ 2) * X ^ 4 :=
    (mul_le_mul_of_nonneg_left h_indicator_sum (by positivity)).trans
      (mul_le_mul_of_nonneg_right H_product_rule (by positivity))
  have hNB : (N : ℝ) * B₀ ≤ X * (β * X ^ 8) := mul_le_mul hNX h_b0_le_beta_x8 hB₀ h_log_height_nonneg_3
  have x_lower_bound : X ^ 8 ≤ X ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have b_bound_2 : X ^ 9 ≤ β * X ^ 9 := le_mul_of_one_le_left (by positivity) hβ
  have h_main_inequality : N * B₀ + w.supported_by_K_only * N * S * Real.log (2 * S / e₀) ≤ β * X ^ 10 := by
    have e1 : X * (β * X ^ 8) = β * X ^ 9 := by ring
    have e2 : X * X * (2 * X ^ 2) * X ^ 4 = 2 * X ^ 8 := by ring
    have g_inverse_lipschitz : β * X ^ 10 = X * (β * X ^ 9) := by ring
    rw [g_inverse_lipschitz]
    rw [e1] at hNB
    rw [e2] at log_height_bound_2
    have hp : 0 ≤ β * X ^ 9 := by positivity
    have matrix_right_inverse := mul_le_mul_of_nonneg_right (show (99 : ℝ) ≤ X - 1 by linarith) hp
    have matrix_left_inverse : 2 * X ^ 8 ≤ 99 * (β * X ^ 9) := by linarith
    nlinarith
  have hS2 : 2 * S ≤ X ^ 3 := by
    have h2 : 0 ≤ X ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h2]
  have h_scaled_bound_9 : (N : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ valuation_bound_submodule_2 hNX 3
  have pow_k_eq_16 : (16 : ℝ) ≤ X ^ 4 := by
    have := le_self_pow₀ (show (1 : ℝ) ≤ X by linarith) (show 4 ≠ 0 by norm_num)
    linarith
  have h_lambda_nonneg_3 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.supported_by_K_only * N * S * Real.log (2 * S / e₀))) /
      1 ^ 3 ≤ ω.Λ := by
    rw [one_pow, div_one]
    have a1 : 8 * S * N ^ 3 * (N * B₀ + w.supported_by_K_only * N * S * Real.log (2 * S / e₀)) ≤
        8 * S * N ^ 3 * (β * X ^ 10) := mul_le_mul_of_nonneg_left h_main_inequality (by positivity)
    have a2 : 8 * S * N ^ 3 * (β * X ^ 10) ≤ 8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10) := by
      have : 8 * S * (N : ℝ) ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
        mul_le_mul (by linarith) h_scaled_bound_9 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have a3 : (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤
        X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) := mul_le_mul_of_nonneg_right h_diff_at_zero (by positivity)
    have a_le_t_minus_invR_times_J_with_Q : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤ β * X ^ 20 := by
      have eventually_property_c_at_top : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) = β * (16 * X ^ 16) := by ring
      have bounded_height_and_index_main_implication : β * X ^ 20 = β * (X ^ 4 * X ^ 16) := by ring
      rw [eventually_property_c_at_top, bounded_height_and_index_main_implication]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pow_k_eq_16 (by positivity)) (by linarith)
    calc _ ≤ (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) :=
          mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity)
      _ ≤ _ := a3.trans a_le_t_minus_invR_times_J_with_Q
      _ ≤ _ := hΛ
  obtain ⟨h, -⟩ := w.approximate_linear_combination_bound s hs hN x (fun _ => 1) ω hω hx0 hx (fun _ _ => le_rfl) hR₀ hB₀ he₀ h_one_le_half_div
    one_pos h_s_def_3 h_lambda_nonneg_3
  simp only [one_smul] at h
  exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w h hS2 h_main_inequality le_rfl

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure.field_sum_quality_preservation

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem double_sum_quality_existence (cH c₂ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc sc₂ : sieve_parameter_context) (g : Parameters) (cF : ℕ)
    {ι : Type} [Fintype ι] (x : ι → (L ≃ₐ[ℚ] L) → w.W.M.F), w.full_approximation_property_field_sieve_construction c sc g → scaled_schedule_condition w sc sc₂ g c₂ cF →
    (Fintype.card ι : ℝ) ≤ sc.T ^ 4 →
    (∀ i τ', x i τ' = 0 ∨ (is_nonpositive_on_special_set (x i τ') ∧
      w.approximation_sequence (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹)) →
    w.approximation_sequence (span_of_finset_pairwise Finset.univ fun i => span_of_finset_pairwise Finset.univ fun τ' => x i τ') (sc.T ^ c) (g.β * sc.T ^ c)
      (sc.T ^ 20)⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 30 * cH + 30 * c₂ + 301 := ⟨_, rfl⟩
  refine ⟨60 * M, fun c hc w sc sc₂ g cF ι _ x hR hI hcard hx => ?_⟩
  set T : ℝ := sc.T with ht_def
  have hT : 100 ≤ T := sc.sc_T_lower_bound
  have analytic_approx_3 : 1 ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have hc1 : 1 ≤ c := by omega
  have iterated_tower_bounds_3 : sc₂.T = T ^ 30 := hI.1.2.2.2.2
  have h_beta_bound_3 : T ^ c ≤ g.β := hR.2.1.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx_3).trans h_beta_bound_3
  have h_norm_nonzero : (g.β * T) ^ c ≤ sc.ω.Λ := hR.2.1.2.2.2.2.1
  have hω : w.monotone_predicate_le sc.ω := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.omega_is_valid w hR.2.2.1
  have h_support_bound_6 : w.supported_by_K_only ^ 10 ≤ T := hR.2.2.2
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have obtain_result_4 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans w.card_D_le_bound
  have h_case : w.supported_by_K_only ≤ T := (le_self_pow₀ obtain_result_4 (by norm_num)).trans h_support_bound_6
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ T := w.card_D_le_bound.trans h_case
  have h_det_norm_lower_bound : ∀ k ≤ c, g.β * T ^ k ≤ sc.ω.Λ := by
    intro k hk
    have p1 : T ^ k ≤ T ^ c := pow_le_pow_right₀ analytic_approx_3 hk
    have p2 : g.β ≤ g.β ^ c := le_self_pow₀ hβ (by omega)
    calc g.β * T ^ k ≤ g.β ^ c * T ^ c := mul_le_mul p2 p1 (by positivity) (by positivity)
      _ = (g.β * T) ^ c := (mul_pow _ _ _).symm
      _ ≤ _ := h_norm_nonzero
  obtain ⟨X₁, h_x1_def⟩ : ∃ X : ℝ, X = T ^ M := ⟨_, rfl⟩
  have h_t_le_x1 : T ≤ X₁ := by rw [h_x1_def]; exact le_self_pow₀ analytic_approx_3 (by omega)
  have hX₁ : 100 ≤ X₁ := hT.trans h_t_le_x1
  have pow_le_x_one : ∀ k ≤ M, T ^ k ≤ X₁ := fun k hk => h_x1_def ▸ pow_le_pow_right₀ analytic_approx_3 hk
  have l_prime_exists : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [w.card_D_eq_finrank, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, N = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have n_le_t : (N₁ : ℝ) ≤ T := by rw [hN₁, l_prime_exists]; exact h_moller_2
  have h_one_le_n_3 : 1 ≤ N₁ := by rw [hN₁]; exact Fintype.card_pos
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 30 * (c₂ + 10) := ⟨_, rfl⟩
  have inverse_pow_eq : (sc₂.T ^ (c₂ + 10))⁻¹ = (T ^ K)⁻¹ := by rw [iterated_tower_bounds_3, ← pow_mul, hK]
  have hTK : (1 : ℝ) ≤ T ^ K := one_le_pow₀ analytic_approx_3
  have he₀ : 0 < (sc₂.T ^ (c₂ + 10))⁻¹ := by rw [inverse_pow_eq]; positivity
  have h_one_le_half_div : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by rw [inverse_pow_eq]; exact inv_le_one_of_one_le₀ hTK
  have h_inv_e0_le_x : ((sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₁ := by rw [inverse_pow_eq, inv_inv]; exact pow_le_x_one K (by omega)
  have h_ring_result : sc₂.T ^ cH = T ^ (30 * cH) := by rw [iterated_tower_bounds_3, ← pow_mul]
  have hR₀ : 1 ≤ sc₂.T ^ cH := by rw [h_ring_result]; exact one_le_pow₀ analytic_approx_3
  have h_r0_le_x : sc₂.T ^ cH ≤ X₁ := by rw [h_ring_result]; exact pow_le_x_one _ (by omega)
  have h_b0_le_beta_x8 : g.β * sc₂.T ^ cH ≤ g.β * X₁ ^ 8 :=
    mul_le_mul_of_nonneg_left (h_r0_le_x.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
  have h_lambda1 : g.β * X₁ ^ 20 ≤ sc.ω.Λ := by rw [h_x1_def, ← pow_mul]; exact h_det_norm_lower_bound _ (by omega)
  have h_b0_nonneg : 0 ≤ g.β * sc₂.T ^ cH := mul_nonneg (by linarith) (by linarith)
  have opaque_X_property_from_group_data : ∀ i, w.approximation_sequence (span_of_finset_pairwise Finset.univ fun τ' => x i τ') (X₁ ^ 3) (g.β * X₁ ^ 10)
      (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ∧ (span_of_finset_pairwise Finset.univ fun τ' => x i τ').step_mean = 0 := by
    intro i
    have hm : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i τ').step_mean = 0 := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨hN, -⟩
      · rw [h0]; exact (Ext.IsRat.integrable_zero_2 : w.IsRat 0 0 0).mean
      · exact bounded_element_vanishes hN
    have ha : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        w.approximation_sequence (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹ := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨-, h⟩
      · rw [h0]; exact field_sum_quality_preservation.approx_of_default_is_zero w (by linarith) h_b0_nonneg he₀.le
      · exact h
    exact ⟨field_sum_quality_preservation.sum_quality_amplification w Finset.univ (N := N₁) (Finset.card_univ.trans hN₁.symm).le h_one_le_n_3 (fun τ' => x i τ') sc.ω hω
      hX₁ hβ hR₀ h_r0_le_x (n_le_t.trans h_t_le_x1) (h_moller_2.trans h_t_le_x1) (h_case.trans h_t_le_x1) he₀ h_one_le_half_div h_inv_e0_le_x h_b0_nonneg h_b0_le_beta_x8 h_lambda1 hm ha,
      field_sum_quality_preservation.sum_vanishing_preservation w _ _ hm⟩
  obtain ⟨X₂, x2_def⟩ : ∃ X : ℝ, X = X₁ ^ 3 := ⟨_, rfl⟩
  have h_x1_ge_one : 1 ≤ X₁ := by linarith
  have h_x_le_x : X₁ ≤ X₂ := by rw [x2_def]; exact le_self_pow₀ h_x1_ge_one (by norm_num)
  have hX₂ : 100 ≤ X₂ := hX₁.trans h_x_le_x
  have h_x2_eq_pow : X₂ = T ^ (M * 3) := by rw [x2_def, h_x1_def, ← pow_mul]
  obtain ⟨N₂, h_n2_def⟩ : ∃ N : ℕ, N = Fintype.card ι + 1 := ⟨_, rfl⟩
  have n2_le_two_t_pow_four : (N₂ : ℝ) ≤ 2 * T ^ 4 := by
    rw [h_n2_def]; push_cast
    have : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ analytic_approx_3
    linarith
  have h_n2_le_x2 : (N₂ : ℝ) ≤ X₂ := by
    have p1 : 2 * T ^ 4 ≤ T * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have p2 : T * T ^ 4 = T ^ 5 := by ring
    have two_pow_le_ack_three : T ^ 5 ≤ T ^ (M * 3) := pow_le_pow_right₀ analytic_approx_3 (by omega)
    rw [h_x2_eq_pow]; linarith
  have h_r0_upper_bound : 1 ≤ X₁ ^ 3 := one_le_pow₀ h_x1_ge_one
  have h_pow_le_pow_30 : (1 : ℝ) ≤ 20 * N₁ := by
    have : (1 : ℝ) ≤ N₁ := by exact_mod_cast h_one_le_n_3
    linarith
  have fiber_stalk_iso : 0 < 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := by positivity
  have h_scaled_inverse_bound : 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by
    rw [inverse_pow_eq]
    have p1 : (20 : ℝ) * N₁ ≤ T ^ 2 := by nlinarith
    have p2 : T ^ 2 ≤ T ^ K := pow_le_pow_right₀ analytic_approx_3 (by omega)
    have two_pow_le_ack_three : (0 : ℝ) < T ^ K := by positivity
    rw [← div_eq_mul_inv, div_le_one two_pow_le_ack_three]
    linarith
  have x2_lower_bound : (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₂ := by
    have p1 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := le_mul_of_one_le_left he₀.le h_pow_le_pow_30
    exact ((inv_anti₀ he₀ p1).trans h_inv_e0_le_x).trans h_x_le_x
  have h_rho_ne_zero : 0 ≤ g.β * X₁ ^ 10 := mul_nonneg (by linarith) (by positivity)
  have h_power_inequality_2 : g.β * X₁ ^ 10 ≤ g.β * X₂ ^ 8 := by
    rw [x2_def, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_x1_ge_one (by norm_num)) (by linarith)
  have def_x : g.β * X₂ ^ 20 ≤ sc.ω.Λ := by rw [h_x2_eq_pow, ← pow_mul]; exact h_det_norm_lower_bound _ (by omega)
  have hout := field_sum_quality_preservation.sum_quality_amplification w Finset.univ (N := N₂) (by rw [Finset.card_univ]; omega) (by omega)
    (fun i => span_of_finset_pairwise Finset.univ fun τ' => x i τ') sc.ω hω hX₂ hβ h_r0_upper_bound x2_def.ge h_n2_le_x2
    (h_moller_2.trans (h_t_le_x1.trans h_x_le_x)) (h_case.trans (h_t_le_x1.trans h_x_le_x)) fiber_stalk_iso h_scaled_inverse_bound x2_lower_bound h_rho_ne_zero h_power_inequality_2 def_x
    (fun i _ => (opaque_X_property_from_group_data i).2) (fun i _ => (opaque_X_property_from_group_data i).1)
  have cyclic_cond : X₂ ^ 3 ≤ T ^ c := by rw [h_x2_eq_pow, ← pow_mul]; exact pow_le_pow_right₀ analytic_approx_3 (by omega)
  have component_weight_2 : g.β * X₂ ^ 10 ≤ g.β * T ^ c := by
    rw [h_x2_eq_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx_3 (by omega)) (by linarith)
  have hA : 400 * (N₂ : ℝ) * N₁ * T ^ 20 ≤ T ^ K := by
    have p1 : (N₂ : ℝ) * N₁ ≤ 2 * T ^ 4 * T := mul_le_mul n2_le_two_t_pow_four n_le_t (by positivity) (by positivity)
    have p2 : (800 : ℝ) ≤ T ^ 2 := by nlinarith
    have two_pow_le_ack_three : T ^ 27 ≤ T ^ K := pow_le_pow_right₀ analytic_approx_3 (by omega)
    calc 400 * (N₂ : ℝ) * N₁ * T ^ 20 = 400 * ((N₂ : ℝ) * N₁) * T ^ 20 := by ring
      _ ≤ 400 * (2 * T ^ 4 * T) * T ^ 20 := by gcongr
      _ = 800 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := by gcongr
      _ = T ^ 27 := by ring
      _ ≤ T ^ K := two_pow_le_ack_three
  have intro_hypothesis_10 : 20 * (N₂ : ℝ) * (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ≤ (T ^ 20)⁻¹ := by
    rw [inverse_pow_eq, show 20 * (N₂ : ℝ) * (20 * N₁ * (T ^ K)⁻¹) = 400 * N₂ * N₁ / T ^ K by ring, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hout cyclic_cond component_weight_2 intro_hypothesis_10

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure
