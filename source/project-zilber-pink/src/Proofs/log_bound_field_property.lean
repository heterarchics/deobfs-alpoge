module
public import Proofs.threshold_existence
public import Proofs.field_height_bound
public import Proofs.galois_twist_bound
public import Proofs.prime_index_embedding
public import Proofs.integral_family_construction
public import Proofs.scaling_parameter_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_bound_for_large_T {β T : ℝ} (hT : 100 ≤ T) (hβ : T ^ 39 ≤ β) :
    16 * 5 * Real.log (β * T ^ 61) ≤ 200 * Real.log (β * T) := by
  have valuation_subring_integral : 0 < T := by linarith
  have beta_ne_zero : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h_u_exists : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have q_pow_scaled_lambda : 39 * Real.log T ≤ Real.log β := by
    have := Real.log_le_log (by positivity) hβ
    rwa [Real.log_pow] at this
  rw [Real.log_mul beta_ne_zero.ne' (by positivity), Real.log_mul beta_ne_zero.ne' valuation_subring_integral.ne', Real.log_pow]
  push_cast
  linarith

theorem polynomial_bound_in_T {β T k n : ℝ} (hT : 100 ≤ T) (hβ : 0 ≤ β) (transition_matrix_existence : 0 ≤ k) (hk : k ≤ T) (quadratic_form_real_part_nonnegativity : 0 ≤ n)
    (hn : n ≤ T) : k * (n * (β * (T ^ 50)⁻¹)) ≤ β / (2 * T) := by
  have valuation_subring_integral : 0 < T := by linarith
  have main_result_q_submodule_and_formal_series : k * n ≤ T * T := mul_le_mul hk hn quadratic_form_real_part_nonnegativity valuation_subring_integral.le
  have h1 : k * (n * (β * (T ^ 50)⁻¹)) ≤ T * T * (β * (T ^ 50)⁻¹) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right main_result_q_submodule_and_formal_series (by positivity)
  refine h1.trans ?_
  have iterate_succ_eq : 2 ≤ T ^ 47 := by
    have : (100 : ℝ) ≤ T ^ 47 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  rw [div_eq_mul_inv, show T * T * (β * (T ^ 50)⁻¹) = β * (T * T * (T ^ 50)⁻¹) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  rw [show T ^ 50 = T * T * (T * T ^ 47) by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact inv_anti₀ (by positivity) (by nlinarith)

open Classical in
theorem main_existence_theorem_3 (hH : uniform_nonempty_property L) : ∃ threshold_nat : ℕ, 10 ≤ threshold_nat ∧ ∀ c₂ : ℕ, threshold_nat ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps, letI := U.lv.h_lv_instance; ∀ p (hp : p ∈ Ps),
      height_evaluation_function w J X V U.lv.pure_shimura_bounds_composite_structure s p ≤ bounding_sum_expression sc g iA Θ s p := by
  obtain ⟨a₁, ha₁, h₁⟩ := field_height_bound_existence_main_existence_theorem hH
  obtain ⟨a₂, -, h₂⟩ := main_existence_bound_main_existence_theorem hH
  obtain ⟨a₃, -, h₃⟩ := main_theorem_existence hH
  refine ⟨max a₁ (max a₂ a₃), ha₁.trans (le_max_left _ _), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ ((le_max_left _ _).trans hc₂) cF hcF
  obtain ⟨b₂, hb₂⟩ := h₂ c₂ (((le_max_left _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  obtain ⟨b₃, hd3⟩ := h₃ c₂ (((le_max_right _ _).trans (le_max_right _ _)).trans hc₂) cF hcF
  refine ⟨max 39 (max b₁ (max b₂ b₃)), ?_⟩
  intro c hc w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s hyp U
  have c_lower_bound_2 : 39 ≤ c := (le_max_left _ _).trans hc
  have h_b1_le_c : b₁ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have b2_le_c : b₂ ≤ c := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  have b3_le_c : b₃ ≤ c := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hc
  by_cases hσ : σ = 1
  · exact hb₁ c h_b1_le_c w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp hσ U
  intro p hp
  have e1 := integral_family_construction.main_construction_letI hyp U p hp
  have e2 := hb₂ c b2_le_c w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp hσ U p hp
  have g_inverse_lipschitz := hd3 c b3_le_c w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp hσ U p hp
  have hT := sc.sc_T_lower_bound
  have h_beta_bound_3 : sc.T ^ c ≤ g.β := hyp.jacobian_u_bound_exp.1.2.2.2.1
  have h_t_pow_le_beta : sc.T ^ 39 ≤ g.β := le_trans (pow_le_pow_right₀ (by linarith) c_lower_bound_2) h_beta_bound_3
  have beta_ne_zero : 0 ≤ g.β := g.beta_pos_x.le
  have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
  have nonvanishing_log_representation := log_bound_for_large_T hT h_t_pow_le_beta
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by positivity
  have h_sum_bound_4 := polynomial_bound_in_T hT beta_ne_zero (by positivity) hyp.card quadratic_form_real_part_nonnegativity sc.n_leq_T
  have hD : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * exponential_weight_main_existence_theorem g (iA α) / (prime_ideal_degree p : ℝ)) +
      g.β * (sc.T ^ 50)⁻¹) ≤
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) +
        g.β / (2 * sc.T) := by
    have hsplit : ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * exponential_weight_main_existence_theorem g (iA α) / (prime_ideal_degree p : ℝ)) +
        g.β * (sc.T ^ 50)⁻¹) = ∑ α, (16 * 5 * Real.log (g.β * sc.T ^ 61)) *
          (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
        (Fintype.card κ : ℝ) * (sc.n * (g.β * (sc.T ^ 50)⁻¹)) := by
      rw [← smul_eq_mul (Fintype.card κ : ℝ), ← Finset.card_univ, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [exponential_weight_main_existence_theorem, prime_ideal_degree]
      ring
    rw [hsplit]
    refine add_le_add (Finset.sum_le_sum fun α _ => ?_) h_sum_bound_4
    rw [show 200 * (sc.n : ℝ) * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) =
      (200 * Real.log (g.β * sc.T)) * (sc.n * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) by ring]
    exact mul_le_mul_of_nonneg_right nonvanishing_log_representation (by positivity)
  have hR : bounding_sum_expression sc g iA Θ s p = ∑ α, s α p * (Real.log (prime_ideal_degree p : ℝ) + 3 * g.η) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ) + g.β / sc.T := by
    simp only [bounding_sum_expression, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [prime_ideal_degree]
    ring
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hq : g.β / (4 * sc.T) + g.β / (2 * sc.T) ≤ g.β / sc.T := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) valuation_subring_integral]
    nlinarith [mul_pos valuation_subring_integral valuation_subring_integral]
  rw [hR]
  linarith

theorem field_has_property (hH : uniform_nonempty_property L) : auxiliary_construction_property_field_galois_approximation L := by
  obtain ⟨c₂, hc₂, hcap⟩ := main_existence_theorem_3 hH
  obtain ⟨cF, hcF, h_set_eq_singleton⟩ := large_threshold_existence_main_existence_theorem hH c₂ hc₂
  obtain ⟨c₁, hc₁⟩ := hcap c₂ le_rfl cF hcF
  obtain ⟨c₃, hc₃⟩ := h_set_eq_singleton cF le_rfl
  refine ⟨max c₁ c₃, ?_⟩
  intro w sc g sieve_card_bound inv_log_sq_bound σ κ _ _ hcard iA commuting_subalgebra_def h_flat_bound S h_z_eval h_key_3 hbelow q _ depth_bound_hypothesis J Θ _ _ _ theta_series_linear X V hunif Ps
    hprimes s h_partition_unity
  have hyp : tiling_data_structure w (max c₁ c₃) sc g σ iA commuting_subalgebra_def S q X V Ps s :=
    ⟨sieve_card_bound, inv_log_sq_bound, hcard, h_flat_bound, h_z_eval, h_key_3, hbelow, depth_bound_hypothesis, theta_series_linear, hunif, hprimes, h_partition_unity⟩
  obtain ⟨U⟩ := hc₃ (max c₁ c₃) (le_max_right _ _) w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp
  have htop := hc₁ (max c₁ c₃) (le_max_left _ _) w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp U
  exact ⟨U.lv.tiling_type, U.lv.lv_component, U.lv.lv_field_component, U.lv.Z, U.lv.pure_shimura_bounds_composite_structure, U.lv.equiv_extension_preserves_injectivity, U.lv.valid_implies_well_formed, U.lv.fix, U.lv.ball_bounds, U.lv.approx,
    fun p hp => htop p hp⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
