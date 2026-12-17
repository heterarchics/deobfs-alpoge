module

public import Proofs.exponential_integral_bounds_2
public import Proofs.group_convolution_negativity
public import Proofs.poisson_kernel_bound
public import Proofs.poisson_kernel_limit
public import Proofs.lorentzian_integral_bound
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace spectral_character_approximation.group_convolution_negativity

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem separation_of_three_points {γ r : ℝ} (hr : 0 < r) (hγ : γ ≠ 0 → 3 * r ≤ |γ|) :
    ∀ c ∈ ({0, γ, -γ} : Finset ℝ), ∀ c' ∈ ({0, γ, -γ} : Finset ℝ), c ≠ c' → 2 * r < |c - c'| := by
  intro c hc c' hc' kernel_nonzero_2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
  rcases eq_or_ne γ 0 with h0 | h0
  · subst h0
    simp only [neg_zero, or_self] at hc hc'
    exact absurd (hc.trans hc'.symm) kernel_nonzero_2
  · have h3 := hγ h0
    have f1 : |0 - γ| = |γ| := by rw [zero_sub, abs_neg]
    have f2 : |0 - -γ| = |γ| := by rw [zero_sub, neg_neg]
    have swap_first_second_components : |γ - 0| = |γ| := by rw [sub_zero]
    have pair_four_eq_and : |γ - -γ| = 2 * |γ| := by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    have pair_five_eq_ex : |-γ - 0| = |γ| := by rw [sub_zero, abs_neg]
    have G_property_6 : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl kernel_nonzero_2
        | (simp only [f1, f2, swap_first_second_components, pair_four_eq_and, pair_five_eq_ex, G_property_6]; linarith)

theorem log_two_lower_bound_group_convolution_negativity {u0 T : ℝ} (hu0 : 1 ≤ u0) (hT : u0 ≤ T) :
    Real.log 2 ≤ logarithmic_main_term u0 T := by
  unfold logarithmic_main_term
  have hpos : (0 : ℝ) < u0 := by linarith
  have h1 : (2 : ℝ) ≤ 1 + T / u0 := by
    have : 1 ≤ T / u0 := by rw [le_div_iff₀ hpos]; linarith
    linarith
  have h2 : Real.log 2 ≤ Real.log (1 + T / u0) := Real.log_le_log (by norm_num) h1
  have h3 : 0 ≤ Real.log (1 + T / u0) := (Real.log_nonneg (by norm_num)).trans h2
  nlinarith

set_option maxHeartbeats 800000 in
theorem main_estimate_with_constant (D : analytic_input_data sh) (γ : ℝ) {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T u0 : ℝ, 1 ≤ u0 → u0 ≤ T →
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ (target γ ψ u0 T) ≤
          Real.pi * ∑ c ∈ ({0, γ, -γ} : Finset ℝ),
            (group_convolution_form (D.average_gap c) (fun τ => complex_exponential_integral T (target γ ψ u0 T τ) c)).re +
          C * (logarithmic_main_term u0 T + 1)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.enreal_integral_bound T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * logarithmic_main_term u0 T ^ 2) := by
  classical
  set S : Finset ℝ := {0, γ, -γ} with hS
  choose zeta_norm_bounds hrf Mf hMf using fun (k : D.idx) (c : ℝ) => analytic_order_poisson_kernel_bound D k c
  set X : ℝ := ∑ k, ∑ c ∈ S, 1 / zeta_norm_bounds k c with hX
  have hinv : ∀ k c, 0 ≤ 1 / zeta_norm_bounds k c := fun k c => (one_div_pos.2 (hrf k c)).le
  have h_log_height_nonneg_4 : 0 ≤ X := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => hinv k c
  set ρ : ℝ := if γ = 0 then 1 else |γ| / 3 with rho_def
  have hρ : 0 < ρ := by
    rw [rho_def]
    split_ifs with h
    · norm_num
    · exact div_pos (abs_pos.2 h) (by norm_num)
  set r : ℝ := min (min 1 ρ) (1 / (1 + X)) with h_r_def
  have hr0 : 0 < r := lt_min (lt_min one_pos hρ) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_exp_ineq : r ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have h_zeta_bound_3 : ∀ k, ∀ c ∈ S, r ≤ zeta_norm_bounds k c := by
    intro k c hc
    have h1 : 1 / zeta_norm_bounds k c ≤ X :=
      (Finset.single_le_sum (f := fun c => 1 / zeta_norm_bounds k c) (fun c _ => hinv k c) hc).trans
        (Finset.single_le_sum (f := fun k => ∑ c ∈ S, 1 / zeta_norm_bounds k c)
          (fun k _ => Finset.sum_nonneg fun c _ => hinv k c) (Finset.mem_univ k))
    have hpos := hrf k c
    have h2 : 1 / (1 + X) ≤ zeta_norm_bounds k c := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hpos] at h1
      nlinarith
    exact (min_le_right _ _).trans h2
  set M : ℝ := ∑ k, ∑ c ∈ S, |Mf k c| with h_def_7
  have omega1_relation : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  have h_mf_bound : ∀ k, ∀ c ∈ S, Mf k c ≤ M := by
    intro k c hc
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun c => |Mf k c|)
      (fun c _ => abs_nonneg _) hc).trans (Finset.single_le_sum
        (f := fun k => ∑ c ∈ S, |Mf k c|) (fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _)
        (Finset.mem_univ k)))
  have hsep : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → 2 * r < |c - c'| := by
    refine separation_of_three_points hr0 fun h => ?_
    have : ρ = |γ| / 3 := by rw [rho_def, if_neg h]
    linarith
  obtain ⟨eval_to_pair_zmod, partition_data_prop, h_c_le_t⟩ := integral_bound_exists_group_convolution_negativity D γ
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := Nat.cast_nonneg _
  set A : ℝ := D.total_coefficient_norm with hA
  have h_poly_coeff_nonneg : 0 ≤ A := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  set K : ℝ := (Fintype.card D.idx : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have spectrum_map_comp : 0 ≤ A * (72 * n * M + 24 * n * eval_to_pair_zmod / r ^ 2) := by positivity
  have implication_chain : 0 ≤ K * (60 * n * eval_to_pair_zmod) := by positivity
  refine ⟨A * (72 * n * M + 24 * n * eval_to_pair_zmod / r ^ 2) + 1 + K * (60 * n * eval_to_pair_zmod), by linarith,
    fun T u0 hu0 hT => ?_⟩
  have h_eval_ne_zero_2 : 0 < u0 := by linarith
  have valuation_subring_integral : 0 ≤ T := by linarith
  set B : ℝ := logarithmic_main_term u0 T with filter_set
  have h_degree_bound_10 : Real.log 2 ≤ B := log_two_lower_bound_group_convolution_negativity hu0 hT
  have h_val_bound : 2 / 3 ≤ B := by linarith [Real.log_two_gt_d9]
  have hB0 : 0 ≤ B := by linarith
  set F : G → ℝ → ℝ := target γ ψ u0 T with h_squared_norm_bound
  have hFc : ∀ τ, Continuous (complex_exponential_integral T (F τ)) := target_continuity γ ψ h_eval_ne_zero_2 valuation_subring_integral
  set N : ℝ → ℝ := fun t => ∑ τ : G, ‖complex_exponential_integral T (F τ) t‖ ^ 2 with h_n_def
  have h_n_ne_zero : Continuous N := continuous_finset_sum _ fun τ _ => ((hFc τ).norm).pow 2
  have valuation_bound_submodule_2 : ∀ t, 0 ≤ N t := fun t => Finset.sum_nonneg fun τ _ => sq_nonneg _
  set g : ℝ → ℝ := fun t => 1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2)
    with def_g_def
  have h_param_bound_8 : ∀ t, N t ≤ 3 * n * (2 * (B ^ 2 + 4)) * g t := by
    intro t
    refine (target_sum_of_squares_bound hψ h_eval_ne_zero_2 valuation_subring_integral t).trans ?_
    have h1 := kernel_decay_bound_group_convolution_negativity h_eval_ne_zero_2 valuation_subring_integral t
    have h2 := kernel_decay_bound_group_convolution_negativity h_eval_ne_zero_2 valuation_subring_integral (t + γ)
    have h3 := kernel_decay_bound_group_convolution_negativity h_eval_ne_zero_2 valuation_subring_integral (t - γ)
    have h_arith_eq : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖mobius_composed_complex_exponential_integral u0 T t‖ ^ 2 + ‖mobius_composed_complex_exponential_integral u0 T (t + γ)‖ ^ 2 +
          ‖mobius_composed_complex_exponential_integral u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (2 * (B ^ 2 + 4) / (1 + t ^ 2) +
          2 * (B ^ 2 + 4) / (1 + (t + γ) ^ 2) + 2 * (B ^ 2 + 4) / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [def_g_def]; ring
  have n_bound_for_far_t : ∀ t, (∀ c ∈ S, r < |t - c|) → N t ≤ 3 * n * (8 / r ^ 2) * g t := by
    intro t ht
    have h0 := ht 0 (by rw [hS]; simp)
    have h1 := ht (-γ) (by rw [hS]; simp)
    have h2 := ht γ (by rw [hS]; simp)
    rw [sub_zero] at h0
    rw [sub_neg_eq_add] at h1
    refine (target_sum_of_squares_bound hψ h_eval_ne_zero_2 valuation_subring_integral t).trans ?_
    have e1 := kernel_decay_bound_with_r h_eval_ne_zero_2 valuation_subring_integral hr0 hr1 h0.le
    have e2 := kernel_decay_bound_with_r h_eval_ne_zero_2 valuation_subring_integral hr0 hr1 h1.le
    have eval_rename_sum_inr_eq_aeval_map := kernel_decay_bound_with_r h_eval_ne_zero_2 valuation_subring_integral hr0 hr1 h2.le
    have h_arith_eq : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖mobius_composed_complex_exponential_integral u0 T t‖ ^ 2 + ‖mobius_composed_complex_exponential_integral u0 T (t + γ)‖ ^ 2 +
          ‖mobius_composed_complex_exponential_integral u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (8 / r ^ 2 / (1 + t ^ 2) +
          8 / r ^ 2 / (1 + (t + γ) ^ 2) + 8 / r ^ 2 / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [def_g_def]; ring
  have main_result_assembled_ultrametric_germ_davenport : Measurable fun t : ℝ => ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T t‖ ^ 2) :=
    ((continuous_group_convolution_negativity h_eval_ne_zero_2 valuation_subring_integral).norm.pow 2).measurable.ennreal_ofReal
  have h_is_integral_11 : ∫⁻ t, ENNReal.ofReal (N t) ≤ ENNReal.ofReal (72 * n * B) := by
    have h_integral_eq_3 : ∫⁻ t, ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T (t + γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T t‖ ^ 2) :=
      lintegral_add_right_eq_self (fun t => ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T t‖ ^ 2)) γ
    have h_integral_eq : ∫⁻ t, ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T (t - γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T t‖ ^ 2) :=
      lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T t‖ ^ 2)) γ
    have h_scaled_degree_bound := lintegral_norm_sq_bound h_eval_ne_zero_2 valuation_subring_integral
    calc ∫⁻ t, ENNReal.ofReal (N t) ≤ ∫⁻ t, ENNReal.ofReal (3 * n) *
          (ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T t‖ ^ 2) + ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T (t + γ)‖ ^ 2) +
            ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T (t - γ)‖ ^ 2)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (target_sum_of_squares_bound hψ h_eval_ne_zero_2 valuation_subring_integral t)
      _ = ENNReal.ofReal (3 * n) * ((∫⁻ t, ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T t‖ ^ 2)) +
          (∫⁻ t, ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T (t + γ)‖ ^ 2)) +
          ∫⁻ t, ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T (t - γ)‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left (f := fun t => ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T t‖ ^ 2) +
              ENNReal.ofReal (‖mobius_composed_complex_exponential_integral u0 T (t + γ)‖ ^ 2))
              (main_result_assembled_ultrametric_germ_davenport.add (main_result_assembled_ultrametric_germ_davenport.comp (measurable_id.add_const γ))),
            lintegral_add_left main_result_assembled_ultrametric_germ_davenport]
      _ ≤ ENNReal.ofReal (3 * n) * (ENNReal.ofReal (8 * B) + ENNReal.ofReal (8 * B) +
          ENNReal.ofReal (8 * B)) := by
          rw [h_integral_eq_3, h_integral_eq]
          gcongr
      _ = ENNReal.ofReal (72 * n * B) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have n_sum_formula : ∫⁻ t, ENNReal.ofReal (N t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_is_integral_11
  have h_size_component_2 : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * N t) ≤
      ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * eval_to_pair_zmod) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * N t) ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
            ENNReal.ofReal (|D.action_2 k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (h_param_bound_8 t) (abs_nonneg (D.action_2 k δ t))
          linarith
      _ = ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
          ∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) * ENNReal.ofReal eval_to_pair_zmod := by
          gcongr
          exact h_c_le_t k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have h_lift_exists : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
      (fun t => ENNReal.ofReal (|D.action_2 k δ t| * N t)) t ≤
        ENNReal.ofReal (3 * n * (8 / r ^ 2) * eval_to_pair_zmod) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
          (fun t => ENNReal.ofReal (|D.action_2 k δ t| * N t)) t ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal (|D.action_2 k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [Set.indicator_apply]
          split_ifs with ht
          · rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left (n_bound_for_far_t t ht) (abs_nonneg (D.action_2 k δ t))
            linarith
          · exact zero_le
      _ = ENNReal.ofReal (3 * n * (8 / r ^ 2)) *
          ∫⁻ t, ENNReal.ofReal (|D.action_2 k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal eval_to_pair_zmod := by
          gcongr
          exact h_c_le_t k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  refine ⟨?_, fun δ hδ hδ1 => ?_⟩
  ·
    set q : D.idx → ℝ → ℝ := fun k t => (D.dirichlet_cross_term T k F F t).re with h_def_q
    have hqc : ∀ k, Continuous (q k) := fun k =>
      Complex.continuous_re.comp (operator_continuity D T k hFc)
    set m : D.idx → ℝ → ℝ := fun k c => (analyticOrderNatAt (D.fn k) (1 / 2 + c * I) : ℝ)
      with m_def
    set L : ℝ := ∑ k, ∑ c ∈ S, m k c * (Real.pi * q k (c + 0)) with l_def
    have hlim : Filter.Tendsto (fun δ : ℝ => ∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
      tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun c _ =>
        (poisson_kernel_limit (h := fun s => q k (c + s))
          ((hqc k).comp (continuous_const.add continuous_id)) hr0).const_mul _
    have homogeneous_form_eval_diophantine_approximation_main_2 := hlim.eventually (gt_mem_nhds (show L < L + 1 by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at homogeneous_form_eval_diophantine_approximation_main_2
    obtain ⟨ε, hε, h_epsilon_bound_2⟩ := homogeneous_form_eval_diophantine_approximation_main_2
    refine ⟨min r (ε / 2), lt_min hr0 (half_pos hε), fun δ hδ h_delta_nonneg_3 => ?_⟩
    have hδr : δ ≤ r := h_delta_nonneg_3.trans (min_le_left _ _)
    have hδ1 : δ ≤ 1 := hδr.trans hr1
    have h_delta_bound_4 : dist δ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      linarith [min_le_right r (ε / 2)]
    have hP := h_epsilon_bound_2 h_delta_bound_4 hδ
    set E : ℝ := M * (72 * n * B) + 3 * n * (8 / r ^ 2) * eval_to_pair_zmod with h_etale_chart_2
    have hk : ∀ k, ∫ t, D.action_2 k δ t * q k t ≤
        (∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
          (∑ σ : G, ‖D.coef σ k‖) * E := by
      intro k
      have integral_sq_bound : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun σ _ => norm_nonneg _
      refine (integral_approximation_bound_group_convolution_negativity (S := S) (m := m k) hr0 hδ hδr omega1_relation integral_sq_bound hsep
        (continuous_D_function D k hδ) (hqc k) h_n_ne_zero valuation_bound_submodule_2 (fun t => ?_) (fun c hc s hs => ?_)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h_size_component_2 k δ hδ hδ1)) n_sum_formula).trans ?_
      · exact (Complex.abs_re_le_norm _).trans (bilinear_coefficient_norm_bound D T k F t)
      · exact (hMf k c δ s hδ (hδr.trans (h_zeta_bound_3 k c hc)) (hs.trans (h_zeta_bound_3 k c hc))).trans
          (h_mf_bound k c hc)
      · have t1 := ENNReal.toReal_le_of_le_ofReal (by positivity) h_is_integral_11
        have t2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (h_lift_exists k δ hδ hδ1)
        gcongr
        rw [h_etale_chart_2]
        gcongr
    have hL : L = Real.pi * ∑ c ∈ S,
        (group_convolution_form (D.average_gap c) (fun τ => complex_exponential_integral T (F τ) c)).re := by
      rw [l_def, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← analytic_order_convolution_identity D T c F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [m_def, h_def_q, add_zero]
      ring
    have hsum : D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ F ≤ (∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) + A * E := by
      calc D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ F = ∑ k, ∫ t, D.action_2 k δ t * q k t := rfl
        _ ≤ ∑ k, ((∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
            (∑ σ : G, ‖D.coef σ k‖) * E) := Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hA]; rfl
    have hE : A * E = A * (72 * n * M) * B + A * (24 * n * eval_to_pair_zmod / r ^ 2) := by
      rw [h_etale_chart_2]
      ring
    have f1 : 0 ≤ A * (24 * n * eval_to_pair_zmod / r ^ 2) * B := by positivity
    have f2 : 0 ≤ A * (72 * n * M) := by positivity
    have swap_first_second_components : 0 ≤ K * (60 * n * eval_to_pair_zmod) * (B + 1) := by positivity
    rw [← hL]
    nlinarith
  ·
    have integrality_adjoint_kernel_2 : B ^ 2 + 4 ≤ 10 * B ^ 2 := by nlinarith only [h_val_bound]
    have h_hom_props : D.enreal_integral_bound T δ F ≤ ∑ _k : D.idx,
        ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * eval_to_pair_zmod) := by
      unfold analytic_input_data.enreal_integral_bound
      exact Finset.sum_le_sum fun k _ => h_size_component_2 k δ hδ hδ1
    have h_factorization_6 : ∑ _k : D.idx, ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * eval_to_pair_zmod) =
        ENNReal.ofReal (K * (3 * n * (2 * (B ^ 2 + 4)) * eval_to_pair_zmod)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hK0, hK,
        ENNReal.ofReal_natCast]
    have g1 : 0 ≤ (A * (72 * n * M + 24 * n * eval_to_pair_zmod / r ^ 2) + 1) * B ^ 2 :=
      mul_nonneg (by linarith only [spectrum_map_comp]) (sq_nonneg B)
    have g2 : 0 ≤ n * eval_to_pair_zmod := mul_nonneg quadratic_form_real_part_nonnegativity partition_data_prop
    have eta2_over_eta3_cubed : 3 * n * (2 * (B ^ 2 + 4)) * eval_to_pair_zmod ≤ 60 * n * eval_to_pair_zmod * B ^ 2 := by
      have e1 : 3 * n * (2 * (B ^ 2 + 4)) * eval_to_pair_zmod = (n * eval_to_pair_zmod) * (6 * (B ^ 2 + 4)) := by ring
      have e2 : 60 * n * eval_to_pair_zmod * B ^ 2 = (n * eval_to_pair_zmod) * (60 * B ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by linarith only [integrality_adjoint_kernel_2]) g2
    have analytic_zeta_polynomial_dependence_result := mul_le_mul_of_nonneg_left eta2_over_eta3_cubed hK0
    have e : (A * (72 * n * M + 24 * n * eval_to_pair_zmod / r ^ 2) + 1 + K * (60 * n * eval_to_pair_zmod)) * B ^ 2 =
        (A * (72 * n * M + 24 * n * eval_to_pair_zmod / r ^ 2) + 1) * B ^ 2 + K * (60 * n * eval_to_pair_zmod * B ^ 2) := by
      ring
    have integer_null_vector_existence_result : K * (3 * n * (2 * (B ^ 2 + 4)) * eval_to_pair_zmod) ≤
        (A * (72 * n * M + 24 * n * eval_to_pair_zmod / r ^ 2) + 1 + K * (60 * n * eval_to_pair_zmod)) * B ^ 2 := by
      rw [e]
      linarith only [g1, analytic_zeta_polynomial_dependence_result]
    exact (h_hom_props.trans_eq h_factorization_6).trans (ENNReal.ofReal_le_ofReal integer_null_vector_existence_result)

end spectral_character_approximation.group_convolution_negativity
