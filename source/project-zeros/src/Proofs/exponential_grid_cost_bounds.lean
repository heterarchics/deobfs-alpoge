module
public import Proofs.step_count_height_bounds
public import Proofs.tensor_solution_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.step_function_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.lattice_approximation_constructions

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}


private theorem exp_grid_bracket {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set t := Real.log (μ / h) / η with ht
  have h1 : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by push_cast; linarith [Int.ceil_lt_add_one t]
  have h2 : t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith [Int.le_ceil t]
  have obtain_component : 0 < μ / h := div_pos hμ hh
  have ht' : t * η = Real.log (μ / h) := by rw [ht, div_mul_cancel₀ _ hη.ne']
  have exp_nilpotent_intertiner : h * Real.exp (t * η) = μ := by
    rw [ht', Real.exp_log obtain_component]; field_simp
  constructor
  · rw [← exp_nilpotent_intertiner]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h1 hη)) hh
  · conv_lhs => rw [← exp_nilpotent_intertiner]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hη.le)) hh.le

private theorem exp_eta_le_one_plus_two_eta {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1) : Real.exp η ≤ 1 + 2 * η := by
  have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact eta_le_one)
  rw [abs_of_pos hη] at this
  linarith [le_abs_self (Real.exp η - 1)]

private theorem mem_geometric_grid {h η μ : ℝ} {k₀ k : ℤ} (hh : 0 < h) (hη : 0 < η) (hk₀ : k₀ ≤ k)
    (h_k_le_card : k + 1 ≤ log_two_over_eta_ceil η) (t1 : h * Real.exp (k * η) < μ) (t2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ exponential_interval_set h η k₀ := by
  have e1 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk₀
  have e2 : (k : ℝ) + 1 ≤ log_two_over_eta_ceil η := by exact_mod_cast h_k_le_card
  refine ⟨lt_of_le_of_lt ?_ t1, le_trans t2 ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e1 hη.le)) hh.le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e2 hη.le)) hh.le

private theorem grid_index_bounds_2 {h η β : ℝ} {k : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (one_le_exp_beta : β ≤ 1 / 20)
    (h_deriv_intbl : exponential_in_beta_band h η β k) : 0 ≤ k ∧ k + 1 ≤ log_two_over_eta_ceil η := by
  obtain ⟨i_two_ge_one, alpha_plus_three_le_two_pow_i_two⟩ := h_deriv_intbl
  unfold scaled_height at i_two_ge_one
  unfold scaled_height exponential_scale at alpha_plus_three_le_two_pow_i_two
  constructor
  · by_contra hk
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  · have hlt : Real.exp ((k + 1) * η) < 2 := by nlinarith
    have nonvanishing_log_representation : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hlt
    have hc : ((k : ℝ) + 1) < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact nonvanishing_log_representation
    have norm_inv_two_complex_le_one := lt_of_lt_of_le hc (Int.le_ceil (Real.log 2 / η))
    unfold log_two_over_eta_ceil
    have hc3 : ((k + 1 : ℤ) : ℝ) < (⌈Real.log 2 / η⌉ : ℝ) := by push_cast; exact norm_inv_two_complex_le_one
    exact (Int.cast_lt.mp hc3).le

private theorem cost_function_inequality {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (h_last_bound_3 : 0 ≤ l)
    (l_eq_x : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (h_supp : μ ≤ 3 * a) (hη : 0 ≤ η) :
    3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l) ≤
      max (3 * a * ρ) 0 *
          max ((3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l)) /
            (3 * a * ρ)) 0 +
        max (30 * a * ρ * η) 0 := by
  have h_delta_bound_3 : 0 < ρ := lt_of_lt_of_le hR hρ
  have hD : 0 < 3 * a * ρ := by positivity
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
  set X' := 3 * a * (c + R * b / 2) + g₂ * (R / 2 - l) with hX'
  have hm1 : min (a * b) μ ≤ min (a * b) ν := min_le_min_left _ hμν
  have exponential_inverse_for_level_two : min (a * b) ν ≤ min (a * b) μ + (ν - μ) := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  have hg : |g₁ - g₂| ≤ 8 * (ν - μ) := by
    rw [hg₁, hg₂, max_comm 0, max_comm 0]
    refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
    rw [abs_le]
    constructor <;> linarith
  have hl : |R / 2 - l| ≤ R / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff : (g₁ - g₂) * (R / 2 - l) ≤ 30 * a * ρ * η := by
    have h1 : (g₁ - g₂) * (R / 2 - l) ≤ |g₁ - g₂| * |R / 2 - l| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
      mul_le_mul hg hl (abs_nonneg _) (by linarith)
    have h3 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : η * μ * R ≤ η * (3 * a) * ρ :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_supp hη) hρ hR.le (by positivity)
    have h5 : 0 ≤ a * ρ * η := by positivity
    nlinarith
  have log_bound_8 : 3 * a * (c + R * b / 2) + g₁ * (R / 2 - l) ≤ X' + 30 * a * ρ * η := by
    rw [hX']; nlinarith
  have hA : X' ≤ max (3 * a * ρ) 0 * max (X' / (3 * a * ρ)) 0 := by
    rw [max_eq_left hD.le]
    calc X' = 3 * a * ρ * (X' / (3 * a * ρ)) := by field_simp
      _ ≤ 3 * a * ρ * max (X' / (3 * a * ρ)) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
  have hB : 30 * a * ρ * η ≤ max (30 * a * ρ * η) 0 := le_max_left _ _
  linarith

private theorem min_term_bound {a b hE e em μ β η : ℝ} (ha : 0 < a) (hb : b = 1) (hee : e * em = 1)
    (he : e ≤ 1 + 2 * η) (hem : 1 - η ≤ em) (h_pow_ne_zero_2 : 0 < em) (hβ : 0 < β) (one_le_exp_beta : β ≤ 1 / 20)
    (hη : 0 < η) (h_vanishing : η ≤ β / 100) (t1 : hE < μ) (t2 : μ ≤ hE * e)
    (hoff : hE < a * (1 - β) ∨ a * (1 + β) < hE * e) :
    max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a * (1 - 2 * β + 4 * η) := by
  subst hb
  have hpos : 0 ≤ a * (1 - 2 * β + 4 * η) := mul_nonneg ha.le (by linarith)
  refine max_le hpos ?_
  rcases hoff with hA | hB
  · have exists_orthogonal_nilpotent_element : min (a * 1) μ ≤ μ := min_le_right _ _
    have he0 : 0 ≤ e := by nlinarith
    have h1 : hE * e ≤ a * (1 - β) * e := mul_le_mul_of_nonneg_right hA.le he0
    have h2 : a * (1 - β) * e ≤ a * (1 - β) * (1 + 2 * η) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg ha.le (by linarith))
    have h3 : 0 ≤ a * β * η := by positivity
    nlinarith
  · have exists_orthogonal_nilpotent_element : min (a * 1) μ ≤ a * 1 := min_le_left _ _
    have h1 : a * (1 + β) * em ≤ hE * e * em := mul_le_mul_of_nonneg_right hB.le h_pow_ne_zero_2.le
    have h_coeff_eq_5 : hE * e * em = hE := by rw [mul_assoc, hee, mul_one]
    have h2 : a * (1 + β) * (1 - η) ≤ a * (1 + β) * em :=
      mul_le_mul_of_nonneg_left hem (mul_nonneg ha.le (by linarith))
    have h3 : 0 ≤ a * β * η := by positivity
    nlinarith

private theorem cost_bound_with_beta {a b c μ R l ρ r η β : ℝ} (ha : 0 < a) (hb : b = 1) (hR : 0 < R) (hρ : R ≤ ρ)
    (h_last_bound_3 : 0 ≤ l) (hc : c ≤ 2 * r) (hβ : 0 < β) (h_vanishing : η ≤ β / 100)
    (beta_norm_bound : 60 * r ≤ β * R) (hg : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a * (1 - 2 * β + 4 * η)) :
    3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l) ≤
      max (3 * a * ρ) 0 * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 + max (30 * a * ρ * η) 0 := by
  subst hb
  have h_delta_bound_3 : 0 < ρ := lt_of_lt_of_le hR hρ
  have hD : 0 < 3 * a * ρ := by positivity
  set g := max 0 (6 * min (a * 1) μ - 3 * a * 1 - 2 * μ) with hgd
  have hg0 : 0 ≤ g := le_max_left _ _
  have hA : (2 - 4 / 5 * β) * a * R ≤ max (3 * a * ρ) 0 * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 := by
    rw [max_eq_left hD.le]
    calc (2 - 4 / 5 * β) * a * R = 3 * a * ρ * ((2 - 4 / 5 * β) * R / (3 * ρ)) := by field_simp
      _ ≤ 3 * a * ρ * max ((2 - 4 / 5 * β) * R / (3 * ρ)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hD.le
  have hB : 0 ≤ max (30 * a * ρ * η) 0 := le_max_right _ _
  have h1 : g * (R / 2 - l) ≤ g * (R / 2) := mul_le_mul_of_nonneg_left (by linarith) hg0
  have h2 : g * (R / 2) ≤ a * (1 - 2 * β + 4 * η) * (R / 2) := mul_le_mul_of_nonneg_right hg (by linarith)
  have h3 : 3 * a * c ≤ 3 * a * (2 * r) := mul_le_mul_of_nonneg_left hc (by positivity)
  have h4 : a * (60 * r) ≤ a * (β * R) := mul_le_mul_of_nonneg_left beta_norm_bound ha.le
  have h5 : a * (η * R) ≤ a * (β / 100 * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_vanishing hR.le) ha.le
  have reduction_coordinate_height_dichotomy : 0 ≤ a * (β * R) := by positivity
  nlinarith

private theorem trivial_cost_bound {a R t μ : ℝ} (X : ℝ≥0) (hμ : 0 < μ) :
    3 * a * (((0 : ℝ≥0) : ℝ) + R * ((0 : ℝ≥0) : ℝ) / 2) +
      max 0 (6 * min (a * ((0 : ℝ≥0) : ℝ)) μ - 3 * a * ((0 : ℝ≥0) : ℝ) - 2 * μ) * t ≤ (X : ℝ) := by
  have hm : min (a * ((0 : ℝ≥0) : ℝ)) μ = 0 := by rw [NNReal.coe_zero, mul_zero]; exact min_eq_left hμ.le
  have hx : max (0 : ℝ) (6 * 0 - 3 * a * ((0 : ℝ≥0) : ℝ) - 2 * μ) = 0 := by
    rw [NNReal.coe_zero]; exact max_eq_left (by linarith)
  rw [hm, hx, NNReal.coe_zero]
  simp only [mul_zero, zero_add, zero_div, zero_mul]
  exact X.2

theorem coefficient_bound_by_grid (hN : large_params_struct h η β r k₀) (i : ℕ) (l : Fin (ceiling_step_count β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ large_mu_set (scaled_height h)) :
    tensor_entry_construction (ceiling_step_count β r) (scaled_height h) ((conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η)
                              ((conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η) l j μ ≤ (Real.toNNReal (3 * scaled_height h * total_step_count β r) * (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l).iterative_join h η j μ +
                              (if j < r then (exponential_interval_set h η k₀).indicator (fun _ => Real.toNNReal (30 * scaled_height h * total_step_count β r * η)) μ else 0)) := by
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have hβ := hN.beta_pos_x
  have one_le_exp_beta := hN.beta_bound_4
  have h_vanishing := hN.eta_bound_7
  have h_valuation_eq_2 : 0.76 * scaled_height h ≤ μ := hμ
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) h_valuation_eq_2
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have hR : (0 : ℝ) < ceiling_step_count β r := by
    have h_div_le_self : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hβ
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr h_div_le_self)
  have hρ : (ceiling_step_count β r : ℝ) ≤ total_step_count β r := by unfold total_step_count; push_cast; linarith
  have l_eq_x : ((l : ℕ) : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast Nat.lt_succ_iff.mp l.2
  have beta_norm_bound : 60 * (r : ℝ) ≤ β * ceiling_step_count β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold ceiling_step_count; linarith
  have eta_le_one : η ≤ 1 := by linarith
  obtain ⟨t1, t2⟩ := exp_grid_bracket hh hη hμ0
  simp only [tensor_entry_construction, Set.indicator_of_mem hμ, grid_function_type.iterative_join, hμ0, ↓reduceIte, correction_term_lattice_approximation_constructions, cone_evaluation_bounds.density_x]
  generalize ⌈Real.log (μ / h) / η⌉ - 1 = k at t1 t2 ⊢
  rw [Real.toNNReal_le_iff_le_coe]
  have partial_diag_product : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
    rw [← Real.exp_add]; ring_nf
  by_cases h_deriv_intbl : exponential_in_beta_band h η β k
  · obtain ⟨transition_matrix_existence, h_k_le_card⟩ := grid_index_bounds_2 hh hη hβ one_le_exp_beta h_deriv_intbl
    simp only [conditional_selector, conditional_weight_function, conditional_transform, h_deriv_intbl, ↓reduceIte]
    by_cases hj : j < r
    · rw [Set.indicator_of_mem (mem_geometric_grid hh hη (le_trans hN.k_nonpositive transition_matrix_existence) h_k_le_card t1 t2)]
      simp only [hj, ↓reduceIte, map_to_nnreal, calculate_ratio_term, exponential_scale, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal']
      have scaled_height_ub : μ ≤ 3 * scaled_height h := by
        have := h_deriv_intbl.2; unfold exponential_scale at this; nlinarith
      have hν : h * Real.exp ((k + 1) * η) - μ ≤ 2 * η * μ := by
        rw [partial_diag_product]
        have := exp_eta_le_one_plus_two_eta hη eta_le_one
        nlinarith [Real.exp_pos η, Real.exp_pos (k * η)]
      exact cost_function_inequality ha hR hρ (Nat.cast_nonneg _) l_eq_x t2 hν scaled_height_ub hη.le
    · have hω : sieve_construction_estimates.op_a r η k₀ i j k = 0 := by
        have from_membership : k < ⌈Real.log 2 / η⌉ := by unfold log_two_over_eta_ceil at h_k_le_card; omega
        unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
        simp only [transition_matrix_existence, from_membership, and_self, ↓reduceIte, Real.toNNReal_eq_zero]
        have iterated_ratio_eq_g : (r : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt hj
        have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        rw [sub_nonpos, le_div_iff₀ (by linarith)]
        linarith
      rw [hω, mul_zero]
      exact trivial_cost_bound _ hμ0
  · simp only [conditional_selector, conditional_weight_function, conditional_transform, h_deriv_intbl, ↓reduceIte]
    by_cases hW : index_in_range η k₀ k
    · by_cases hj : j < r
      · rw [Set.indicator_of_mem (mem_geometric_grid hh hη hW.1 (by have := hW.2; omega) t1 t2)]
        simp only [hW, hj, ↓reduceIte, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal', NNReal.coe_natCast]
        have hg := min_term_bound (a := scaled_height h) (b := ((1 : ℝ≥0) : ℝ)) (hE := h * Real.exp (k * η))
          (e := Real.exp η) (em := Real.exp (-η)) (μ := μ) ha NNReal.coe_one
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) (exp_eta_le_one_plus_two_eta hη eta_le_one)
          (by linarith [Real.add_one_le_exp (-η)]) (Real.exp_pos _) hβ one_le_exp_beta hη h_vanishing t1
          (by rw [mul_assoc, ← partial_diag_product]; exact t2)
          (by
            unfold exponential_in_beta_band exponential_scale at h_deriv_intbl
            rw [mul_assoc, ← partial_diag_product]
            by_contra hc
            push Not at hc
            exact h_deriv_intbl ⟨hc.1, hc.2⟩)
        have hc : (((2 * r - j : ℕ) : ℝ)) ≤ 2 * r := by
          have := Nat.sub_le (2 * r) j
          exact_mod_cast this
        exact cost_bound_with_beta ha NNReal.coe_one hR hρ (Nat.cast_nonneg _) hc hβ h_vanishing beta_norm_bound hg
      · simp only [hW, hj, ↓reduceIte]
        exact trivial_cost_bound _ hμ0
    · simp only [hW, ↓reduceIte]
      exact trivial_cost_bound _ hμ0

end spectral_character_approximation.main_sieve_estimate.step_function_properties
