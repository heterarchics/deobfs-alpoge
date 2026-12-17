module

public import Proofs.cone_indicator_filter
public import Proofs.good_exponent_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.sieve_filter_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

private theorem filter_index_uniqueness (g : Parameters) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.pairing_map i) (hj : μ ∈ g.pairing_map j) :
    i = j := by
  simp only [Parameters.pairing_map, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) := by
    intro a b hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.h_eta_pos_4.le))
      g.beta_pos_x.le
  by_contra kernel_nonzero_2
  rcases Nat.lt_or_gt_of_ne kernel_nonzero_2 with h | h
  · exact absurd (hi.2.trans (key i j h)) (not_le.mpr hj.1)
  · exact absurd (hj.2.trans (key j i h)) (not_le.mpr hi.1)

private theorem indicator_cone_properties (g : Parameters) (n m i₀ kl uniform_zero_bound : ℕ) (hmn : m ≤ n) (hK : i₀ + uniform_zero_bound ≤ g.K) :
    decreasing_truncated_sequence_prop n (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1)) ∧
      g.consistent_weighting (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1)) ∧
      ∀ d μ, Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1) d μ ≤ 1 := by
  classical
  have hle : ∀ μ, (filter_union_over_range g i₀ kl uniform_zero_bound).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun μ =>
    Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  have hle' : ∀ d μ, Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1) d μ ≤ 1 := fun d μ => by
    simp only [Cone.truncate_at_j]
    split_ifs
    · exact hle μ
    · exact zero_le_one
  have hmeas : MeasurableSet (filter_union_over_range g i₀ kl uniform_zero_bound) := by
    unfold filter_union_over_range
    exact Finset.measurableSet_biUnion _ (fun i _ => by unfold Parameters.pairing_map; exact measurableSet_Ioc)
  have key : ∀ i ν, ν ∈ g.pairing_map i →
      (ν ∈ filter_union_over_range g i₀ kl uniform_zero_bound ↔ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound)) := by
    intro i ν hν
    simp only [filter_union_over_range, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, h_index⟩
      obtain rfl := filter_index_uniqueness g hν h_index
      exact hj
    · intro h
      exact ⟨i, h, hν⟩
  refine ⟨⟨fun d => ?_, ⟨1, hle'⟩, fun d μ => ?_, fun d hd => ?_⟩, ⟨fun d i _ μ hμ μ' hμ' => ?_, fun d μ hμ => ?_⟩,
    hle'⟩
  · simp only [Cone.truncate_at_j]
    split_ifs
    · exact measurable_one.indicator hmeas
    · exact measurable_zero
  · simp only [Cone.truncate_at_j]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · simp
    · exact le_rfl
  · simp only [Cone.truncate_at_j]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  · simp only [Cone.truncate_at_j]
    split_ifs
    · simp only [Set.indicator_apply, key i μ hμ, key i μ' hμ', Pi.one_apply]
    · rfl
  · simp only [Cone.truncate_at_j]
    split_ifs
    · have hnot : μ ∉ filter_union_over_range g i₀ kl uniform_zero_bound := by
        intro hb
        simp only [filter_union_over_range, Set.mem_iUnion, exists_prop, Finset.mem_Ico] at hb
        obtain ⟨j, ⟨_, hj⟩, log_height_bound_2⟩ := hb
        exact hμ j (by omega) log_height_bound_2
      simp [hnot]
    · rfl

private theorem filter_construction_from_powers {m : ℕ} {K : ℝ} (hK : 0 ≤ K) (B M : ℕ) (hM1 : 1 ≤ M)
    (hM : ((m : ℝ) + 1) * 6 ^ m * K ≤ M) :
    spectral_character_approximation.Filter.modulus_growth_condition_sieve_constructions K (fun i : Fin (m + 1) => B * M ^ (m - (i : ℕ))) := by
  intro i
  dsimp only
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h_m_ge_one : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  by_cases hi : (i : ℕ) < m
  · obtain ⟨d, hd⟩ : ∃ d, m - (i : ℕ) = d + 1 := ⟨m - (i : ℕ) - 1, by omega⟩
    have log_height_bound : ∀ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
        ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (((B * M ^ (m - (l : ℕ)) : ℕ) : ℝ)) * K ≤
          6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have zero_set_degree_bound_degree_bounds_and_linear_dependence : (i : ℕ) < l := hl
      have hlm : (l : ℕ) ≤ m := Nat.lt_succ_iff.mp l.2
      have h1 : ((l : ℕ).choose i : ℝ) ≤ 2 ^ m := by
        calc ((l : ℕ).choose i : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) := by exact_mod_cast Nat.choose_le_two_pow _ _
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hlm
      have h2 : (3 : ℝ) ^ ((l : ℕ) - i) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (M : ℝ) ^ (m - (l : ℕ)) ≤ (M : ℝ) ^ d := pow_le_pow_right₀ h_m_ge_one (by omega)
      have reduction_coordinate_height_dichotomy : (6 : ℝ) ^ m = 2 ^ m * 3 ^ m := by rw [← mul_pow]; norm_num
      push_cast
      rw [reduction_coordinate_height_dichotomy]
      gcongr
    have hcard : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) ≤ m + 1 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin (m + 1))) (fun l => i < l)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have s1 := (Finset.sum_le_sum log_height_bound)
    rw [Finset.sum_const, nsmul_eq_mul] at s1
    have s2 : ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤ (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) := by
      have e : (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) = B * (M : ℝ) ^ d * M := by
        push_cast
        rw [hd, pow_succ, ← mul_assoc]
      rw [e]
      have b_mul_m_eq_one : 0 ≤ (B : ℝ) * (M : ℝ) ^ d := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hM b_mul_m_eq_one]
    have main_theorem_chain_2_main_implication_chains : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤
        ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    exact s1.trans (main_theorem_chain_2_main_implication_chains.trans s2)
  · have hemp : Finset.univ.filter (fun l : Fin (m + 1) => i < l) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l _ h
      have h' : (i : ℕ) < l := h
      have := l.2
      omega
    rw [hemp, Finset.sum_empty]
    positivity

private theorem product_lower_bound_sieve_filter_construction {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ≤ a * b * c ∧ b ≤ a * b * c ∧ c ≤ a * b * c := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  refine ⟨?_, ?_, ?_⟩
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_left hb (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc b = 1 * b := (one_mul b).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_right ha (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc c = 1 * c := (one_mul c).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_right hab (by linarith)

set_option maxHeartbeats 800000 in
theorem exists_intermediate_moduli (hH : uniform_nonempty_property) : ∀ c₁ : ℕ, ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound → sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
      integral_section_main c sc g sc.e⁻¹ → (g.β * sc.e⁻¹) ^ c ≤ sc.G → sc.τ ≤ (sc.e⁻¹ ^ c)⁻¹ →
    ∀ pairwise_ord_bounded : ℝ, Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∃ (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (∀ i, max 1 pairwise_ord_bounded * (g.β * sc.T) ^ c₁ ≤ Q' i) ∧ (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧ modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c₁) Q' ∧
      Nonempty (∀ i, w.field_sieve_data sc (Q' i) (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1))) ∧
      ∃ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  intro c₁
  obtain ⟨cF, hF⟩ := nonempty_solution_under_galois hH
  refine ⟨0, 4000 * (c₁ + cF + 10), ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS h_sep hW hG hτ pairwise_ord_bounded h_lifted_eval_bound
  have hc : cF ≤ 4000 * (c₁ + cF + 10) := by omega
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have he0 := sc.chain_edge_lengths_positive
  have h_one_le_t_pow_2 : sc.T ≤ sc.e⁻¹ := (le_inv_comm₀ valuation_subring_integral he0).2 (by simpa [one_div] using sc.linear_log_cubic_bound)
  have he1 : (1 : ℝ) ≤ sc.e⁻¹ := analytic_approx.trans h_one_le_t_pow_2
  have h_w_le_truncation : integral_section_main cF sc g sc.e⁻¹ := integral_section_main.property_downward_in_c hW he1 hc
  obtain ⟨⟨-, term_dkpmwk⟩, h_witness_78⟩ := hE.beta_T_bounds
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_witness_78.2.2.1
  have h_beta_bound_8 : (1 : ℝ) ≤ g.β * sc.e⁻¹ := one_le_mul_of_one_le_of_one_le one_le_exp_beta he1
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_option_equiv_eq : (g.β * sc.e⁻¹) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_beta_bound_8 hc).trans hG
  have tau_fixes_f : sc.τ ≤ (sc.e⁻¹ ^ cF)⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ he1 hc))
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have h_lo_bounded : sc.lo ≤ sc.Y := (sc.scaled_component_has P₀ hP₀).1.trans (sc.scaled_component_has P₀ hP₀).2
  have h_pow_le_37 : (g.β * sc.e⁻¹) ^ cF ≤ sc.lo := (pow_le_pow_right₀ h_beta_bound_8 hc).trans hW.2.2.2.1
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ h_beta_bound_8).trans h_pow_le_37).trans h_lo_bounded
  have log_height_nonneg : (0 : ℝ) < sc.Y := by linarith
  have beta_le_y : g.β ≤ sc.Y := by
    have h1 : g.β ≤ g.β ^ (4000 * (c₁ + cF + 10)) := le_self_pow₀ one_le_exp_beta (by omega)
    have h2 : g.β ^ (4000 * (c₁ + cF + 10)) ≤ (g.β * sc.T) ^ (4000 * (c₁ + cF + 10)) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) analytic_approx) _
    exact ((h1.trans h2).trans h_witness_78.2.2.2.1).trans h_lo_bounded
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have h_mem_filter : sc.T = u ^ (4000 : ℕ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have h_rpow_nonneg_2 : sc.T ^ (1 / 2000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have hΘ := hS.hundred_le_Theta
  have theta_pow_le_u : Θ ^ (c₁ + cF + 10) ≤ u := by
    have h : (Θ ^ (c₁ + cF + 10)) ^ (4000 : ℕ) ≤ u ^ (4000 : ℕ) := by
      rw [← h_mem_filter, ← pow_mul, mul_comm]; exact hS.theta_power_le_threshold
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h
  have hensel_iteration_witness : Θ ≤ u := (le_self_pow₀ (by linarith) (by omega)).trans theta_pow_le_u
  have hc0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
  have h_lower_bound : 10 ^ 6 * ((c₁ : ℝ) + 1) ≤ u := by
    have hb : (c₁ : ℝ) + 1 ≤ 100 ^ c₁ := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) c₁
      norm_num at this
      linarith
    have lam_ge_hundred : (100 : ℝ) ^ (c₁ + cF + 10) ≤ Θ ^ (c₁ + cF + 10) := pow_le_pow_left₀ (by norm_num) hΘ _
    have h2 : (100 : ℝ) ^ c₁ * 100 ^ 10 ≤ 100 ^ (c₁ + cF + 10) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (10 : ℝ) ^ 6 * ((c₁ : ℝ) + 1) ≤ 100 ^ c₁ * 100 ^ 10 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) c₁]
    linarith
  have hu1 : 1 ≤ u := by linarith
  have h_mu_bound_2 : (m : ℝ) ≤ u := by
    have h1 : (m : ℝ) ≤ r := by exact_mod_cast hS.m_le_r
    linarith [hS.r_le]
  have h_log_y_eq : Real.log sc.Y ≤ u := hS.log_y_bound_3.trans hensel_iteration_witness
  have log_beta_bound : Real.log g.β ≤ u := (Real.log_le_log (by linarith) beta_le_y).trans h_log_y_eq
  have h_log_abs_norm : Real.log sc.T ≤ 4000 * u := by
    rw [h_mem_filter, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu0
    push_cast
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (g.β * sc.T) ^ c₁ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ h_product_ge_one
  have log_k_nonneg : Real.log K ≤ c₁ * (4001 * u) := by
    rw [hK, Real.log_pow, Real.log_mul (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  have hR1 : (1 : ℝ) ≤ max 1 pairwise_ord_bounded := le_max_left _ _
  have h_log_pow_eq : Real.log (max 1 pairwise_ord_bounded) ≤ u ^ 2 := by
    have mf_height_exponent_bound : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) hensel_iteration_witness 2
    rcases le_or_gt pairwise_ord_bounded 1 with h | h
    · rw [max_eq_left h, Real.log_one]; positivity
    · rw [max_eq_right h.le]; linarith
  obtain ⟨coordinate_projection_convergence, coord_projection_conv⟩ : ∃ coordinate_projection_convergence : ℝ, coordinate_projection_convergence = sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF := ⟨_, rfl⟩
  have h_coord_convergence : 1 ≤ coordinate_projection_convergence := by
    rw [coord_projection_conv]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_r_bound_le_qy) (one_le_pow₀ h_beta_bound_8)
  have log_conv_bound : Real.log coordinate_projection_convergence ≤ u ^ 4 / 4 + u := by
    rw [coord_projection_conv, Real.log_mul (pow_pos log_height_nonneg _).ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h1 : Real.log ((g.β * sc.e⁻¹) ^ cF) ≤ Real.log sc.Y :=
      Real.log_le_log (pow_pos (by linarith) _) (h_pow_le_37.trans h_lo_bounded)
    have h2 := h_sep
    rw [root_le_t] at h2
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (u ^ 2) * (max 1 pairwise_ord_bounded * K) * coordinate_projection_convergence := ⟨_, rfl⟩
  have fourier_parity : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (by positivity)
  have hRK : 1 ≤ max 1 pairwise_ord_bounded * K := one_le_mul_of_one_le_of_one_le hR1 hK1
  obtain ⟨hXE, h_remaining_36, h_lower_bound_46⟩ := product_lower_bound_sieve_filter_construction fourier_parity hRK h_coord_convergence
  rw [← hX] at hXE h_remaining_36 h_lower_bound_46
  have hX1 : 1 ≤ X := fourier_parity.trans hXE
  have h_log_x_ge_one : Real.log X ≤ u ^ 2 + (u ^ 2 + c₁ * (4001 * u)) + (u ^ 4 / 4 + u) := by
    have h_e_eq_zero : 0 < Real.exp (u ^ 2) := Real.exp_pos _
    have max_pos : 0 < max 1 pairwise_ord_bounded * K := by linarith
    rw [hX, Real.log_mul (mul_pos h_e_eq_zero max_pos).ne' (by linarith : (0 : ℝ) < coordinate_projection_convergence).ne',
      Real.log_mul h_e_eq_zero.ne' max_pos.ne', Real.log_exp,
      Real.log_mul (by linarith : (0 : ℝ) < max 1 pairwise_ord_bounded).ne' (by linarith : (0 : ℝ) < K).ne']
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈X⌉₊ := ⟨_, rfl⟩
  have hXB : X ≤ B := by rw [hB]; exact Nat.le_ceil X
  have etale_lifting_3 : (B : ℝ) ≤ 2 * X := by
    rw [hB]; linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)]
  have hB1 : 1 ≤ B := by exact_mod_cast hX1.trans hXB
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈K⌉₊ * ((m + 1) * 6 ^ m) := ⟨_, rfl⟩
  have hKc : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have h_ceil_le : (⌈K⌉₊ : ℝ) ≤ 2 * K := by linarith [Nat.ceil_lt_add_one (show 0 ≤ K by linarith)]
  have m_eq_ceil : (M : ℝ) = (⌈K⌉₊ : ℝ) * (((m : ℝ) + 1) * 6 ^ m) := by rw [hM]; push_cast; ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hP1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * 6 ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have kt_bound : ((m : ℝ) + 1) * 6 ^ m * K ≤ M := by
    rw [m_eq_ceil, mul_comm]; exact mul_le_mul_of_nonneg_right hKc (by linarith)
  have h_one_le_m : (1 : ℝ) ≤ M := by rw [m_eq_ceil]; exact one_le_mul_of_one_le_of_one_le (hK1.trans hKc) hP1
  have hM1 : 1 ≤ M := by exact_mod_cast h_one_le_m
  have log_witness_bound : Real.log (((m : ℝ) + 1) * 6 ^ m) ≤ 6 * u := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith [mul_le_mul_of_nonneg_left h2 hm0]
  have h_log_nonneg_16 : Real.log M ≤ 1 + c₁ * (4001 * u) + 6 * u := by
    have omega1_relation : (0 : ℝ) < M := by linarith
    have h1 : Real.log M ≤ Real.log (2 * K * (((m : ℝ) + 1) * 6 ^ m)) :=
      Real.log_le_log omega1_relation (by rw [m_eq_ceil]; exact mul_le_mul_of_nonneg_right h_ceil_le (by linarith))
    rw [Real.log_mul (by linarith : (0 : ℝ) < 2 * K).ne' (by linarith : (0 : ℝ) < ((m : ℝ) + 1) * 6 ^ m).ne',
      Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < K).ne'] at h1
    linarith [Real.log_two_lt_d9]
  have h_log_eq : ∀ i : Fin (m + 1), Real.log ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ u ^ 4 / 2 := by
    intro i
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB1
    push_cast
    rw [Real.log_mul hB0.ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have log_b_nonneg_2 : Real.log B ≤ 1 + Real.log X := by
      have h := Real.log_le_log hB0 etale_lifting_3
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      linarith [Real.log_two_lt_d9]
    have h_log_nonneg_72 : 0 ≤ Real.log M := Real.log_nonneg h_one_le_m
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ) ≤ u := by
      have : ((m - (i : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
      linarith
    have h3 : ((m - (i : ℕ) : ℕ) : ℝ) * Real.log M ≤ u * (1 + c₁ * (4001 * u) + 6 * u) :=
      mul_le_mul hmi h_log_nonneg_16 h_log_nonneg_72 hu0.le
    have hu2 : u ≤ u ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hu0.le hu1
    have degree_formula_local_embedding_approximation : c₁ * u ≤ c₁ * u ^ 2 := by
      rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg hc0 hu0.le) hu1
    have unit_shift_lemma : 11 + 8002 * (c₁ : ℝ) ≤ u / 100 := by linarith
    have pair_four_eq_neg_2 : u ^ 2 * (11 + 8002 * (c₁ : ℝ)) ≤ u ^ 2 * (u / 100) :=
      mul_le_mul_of_nonneg_left unit_shift_lemma (sq_nonneg u)
    have pair_five_eq_inv : u ^ 2 * (u / 100) ≤ u ^ 4 / 4 := by
      have := mul_nonneg (pow_nonneg hu0.le 3) (show (0 : ℝ) ≤ u / 4 - 1 / 100 by linarith)
      linarith
    linarith
  have u_pow_bound_2 : u ^ 4 / 2 ≤ sc.T := by
    rw [← root_le_t]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h2 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    linarith
  have q_pos_3 : ∀ i : Fin (m + 1), (0 : ℝ) < ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact mul_pos (by exact_mod_cast hB1) (pow_pos (by linarith) _)
  have h_rat_approx_2 : ∀ i : Fin (m + 1), ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro i
    rw [← Real.exp_log (q_pos_3 i)]
    exact Real.exp_le_exp.mpr ((h_log_eq i).trans u_pow_bound_2)
  have h_common_denom_2 : ∀ i : Fin (m + 1), (B : ℝ) ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_one_le_m)
  have height_product_bound_height_invariance_and_dependence : ∀ i : Fin (m + 1),
      sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    rw [← coord_projection_conv]
    exact (h_lower_bound_46.trans hXB).trans (h_common_denom_2 i)
  obtain ⟨hst, hon, hle⟩ := indicator_cone_properties g sc.n m i₀ kl uniform_zero_bound (hS.m_le_r.trans hS.r_le_n) hS.h_i0_plus_w_le_k
  have nonvanishing_period : ∀ i : Fin (m + 1), NeZero (B * M ^ (m - (i : ℕ))) := fun i =>
    NeZero.of_pos (Nat.mul_pos hB1 (pow_pos hM1 _))
  have hϖ : (ϖ : ℝ) ≤ sc.G := by
    rw [hS.approx_weight_eq]
    have h1 : Real.exp (i₀ * g.η) ≤ sc.T := by
      refine le_trans (Real.exp_le_exp.mpr ?_) h_witness_78.2.1
      have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (show i₀ ≤ g.K by have := hS.h_i0_plus_w_le_k; omega)
      exact mul_le_mul_of_nonneg_right this g.h_eta_pos_4.le
    have h2 : g.β * sc.T ≤ sc.G := le_trans (le_self_pow₀ h_product_ge_one (by omega)) hE.lambda_at_least_100
    have : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  rw [← hK]
  refine ⟨fun i => B * M ^ (m - (i : ℕ)), nonvanishing_period, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · exact (h_remaining_36.trans hXB).trans (h_common_denom_2 i)
  · rw [h_rpow_nonneg_2, ← Real.log_exp (u ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) ((hXE.trans hXB).trans (h_common_denom_2 i))
  · rw [root_le_t]
    exact h_log_eq i
  · exact filter_construction_from_powers (by linarith) B M hM1 kt_bound
  · exact ⟨fun i => by
      haveI := nonvanishing_period i
      exact (hF w sc g sc.e⁻¹ h_one_le_t_pow_2 (by rw [inv_inv]) h_w_le_truncation h_option_equiv_eq tau_fixes_f term_dkpmwk _ _ hst hon hle (height_product_bound_height_invariance_and_dependence i) (h_rat_approx_2 i)).some⟩
  · refine ⟨⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have h0 : 0 ≤ (ϖ : ℝ) * sc.G ^ 2 := by positivity
    have hc' := Nat.ceil_lt_add_one h0
    have h_scale_lower : 100 ≤ sc.G := by linarith [sc.t_upper_bound, sc.sc_T_lower_bound]
    have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hϖ (sq_nonneg sc.G)]
    have h4 : sc.G ^ 3 + 1 ≤ sc.G ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.G - 1 by linarith)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 3), one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ sc.G)]
    linarith

end spectral_character_approximation.Filter.sieve_filter_construction
