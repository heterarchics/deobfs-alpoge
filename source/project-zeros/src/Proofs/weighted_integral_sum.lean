module

public import Proofs.energy_estimate_sieve
public import Proofs.box_lift_integral_sums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace quadratic_form_integral_bounds

theorem ceil_log_ratio_iff_Ioc {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    ⌈Real.log (μ / h) / η⌉ - 1 = k ↔
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) := by
  have obtain_component : 0 < μ / h := div_pos hμ hh
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h_coeff_eq_5 : (k : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).1 (by linarith)
      have h3 := (Real.lt_log_iff_exp_lt obtain_component).1 h_coeff_eq_5
      rw [lt_div_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (k * η))]
    · have h2' : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := (div_le_iff₀ hη).1 h2
      have h3 := (Real.log_le_iff_le_exp obtain_component).1 h2'
      rw [div_le_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
  · rintro ⟨h1, h2⟩
    constructor
    · have h3 : Real.exp (k * η) < μ / h := by
        rw [lt_div_iff₀ hh]; linarith [mul_comm h (Real.exp (k * η))]
      have h4 := (lt_div_iff₀ hη).2 ((Real.lt_log_iff_exp_lt obtain_component).2 h3)
      linarith
    · have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
        rw [div_le_iff₀ hh]; linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
      exact (div_le_iff₀ hη).2 ((Real.log_le_iff_le_exp obtain_component).2 h3)

theorem integral_over_positive_reals_equals_sum {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (F : ℤ → ℝ) (S : Finset ℤ)
    (hF : ∀ k, k ∉ S → F k = 0) (G : ℝ → ℝ)
    (hG : ∀ μ, 0 < μ → G μ = F (⌈Real.log (μ / h) / η⌉ - 1) / μ) :
    ∫ μ in Set.Ioi (0 : ℝ), G μ = η * ∑ k ∈ S, F k := by
  have ha : ∀ k : ℤ, 0 < h * Real.exp (k * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hb : ∀ k : ℤ, 0 < h * Real.exp ((k + 1) * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hab : ∀ k : ℤ, h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) := fun k =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le
  have key : Set.EqOn G (fun μ => ∑ k ∈ S,
      (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun μ => F k * μ⁻¹) μ)
      (Set.Ioi 0) := by
    intro μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply]
    rw [hG μ hμ']
    have hc : ∀ k ∈ S, (if μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))
        then F k * μ⁻¹ else 0) = if ⌈Real.log (μ / h) / η⌉ - 1 = k then F k * μ⁻¹ else 0 := by
      intro k _
      simp only [ceil_log_ratio_iff_Ioc hh hη hμ' k]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq]
    split_ifs with hmem
    · rw [div_eq_mul_inv]
    · rw [hF _ hmem, zero_div]
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) =
        Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) :=
      Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (ha k).le))
    rw [hsub, ← intervalIntegral.integral_of_le (hab k), intervalIntegral.integral_const_mul,
      integral_inv_of_pos (ha k) (hb k)]
    have hq : h * Real.exp ((k + 1) * η) / (h * Real.exp (k * η)) = Real.exp η := by
      rw [mul_div_mul_left _ _ hh.ne', ← Real.exp_sub]
      congr 1
      ring
    rw [hq, Real.log_exp, mul_comm]
  · intro k _
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      ne_of_gt (lt_of_lt_of_le (ha k) hx.1))

theorem quadratic_form_equals_eta_times_sum {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (n : ℕ) (P : grid_function_type) (S : Finset ℤ)
    (hS : ∀ j k, k ∉ S → P j k = 0) :
    weighted_integral_sum_additive_combinatorics_sieve n (P.iterative_join h η) (P.iterative_join h η) = η * ∑ j ∈ Finset.range n, ∑ k ∈ S, (P j k : ℝ) ^ 2 := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine integral_over_positive_reals_equals_sum hh hη (fun k => (P j k : ℝ) ^ 2) S (fun k hk => by simp [hS j k hk]) _ ?_
  intro μ hμ
  simp only [grid_function_type.iterative_join, hμ, ↓reduceIte, sq]

theorem indicator_sum_equals_F {m F : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range m, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = F := by
  have h1 : ∀ j, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = if j < F then 1 else 0 := fun j => by
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_boole]
  have h2 : (Finset.range m).filter (fun j => j < F) = Finset.range F := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h2, Finset.card_range]

theorem sum_indicator_le_m {n F m : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range n, (if j < F then (1 : ℝ) else 0) ≤ m := by
  rw [Finset.sum_boole]
  have h1 : ((Finset.range n).filter (fun j => j < F)).card ≤ F := by
    calc ((Finset.range n).filter (fun j => j < F)).card ≤ (Finset.range F).card :=
          Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            exact hj.2
      _ = F := Finset.card_range F
  exact_mod_cast h1.trans hF

theorem wt_eq_sum_exp_steps {η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} (F : ℤ → ℕ) (hF : ∀ k, F k ≤ m) :
    (grid_function_type.exists_J_prime_halved F).wt η m k₀ k₁ =
      ∑ k ∈ Finset.Ico k₀ k₁, (F k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  unfold grid_function_type.wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← indicator_sum_equals_F (hF k)]
  rfl

variable {σ Pl h_pl_type : Type}

theorem edge_up_value_decomposition (e : root_continuity_and_factorization Pl h_pl_type σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : construct_energy_bound e h η lam A f (e.up π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        step_indicator_matrix A f (e.up π) j k - root_continuity_and_factorization.transform_state h η lam k else step_indicator_matrix A f (e.up π) j k := by
  show construct_energy_bound e h η lam A f (e (Sum.inl (π, 0))) j k = _
  simp only [construct_energy_bound, root_continuity_and_factorization.conditional_perturbation, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem edge_lo_value_decomposition (e : root_continuity_and_factorization Pl h_pl_type σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : construct_energy_bound e h η lam A f (e.lo π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        step_indicator_matrix A f (e.lo π) j k + root_continuity_and_factorization.transform_state h η lam k else step_indicator_matrix A f (e.lo π) j k := by
  show construct_energy_bound e h η lam A f (e (Sum.inl (π, 1))) j k = _
  simp only [construct_energy_bound, root_continuity_and_factorization.conditional_perturbation, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem non_edge_value_simplification (e : root_continuity_and_factorization Pl h_pl_type σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (α : σ)
    (hα : ∀ p, e (Sum.inl p) ≠ α) (j : ℕ) (k : ℤ) :
    construct_energy_bound e h η lam A f α j k = step_indicator_matrix A f α j k := by
  simp only [construct_energy_bound, root_continuity_and_factorization.conditional_perturbation]
  rcases hs : e.symm α with p | i
  · exact absurd (show e (Sum.inl p) = α by rw [← hs, Equiv.apply_symm_apply]) (hα p)
  · rfl

theorem quadratic_bound_with_exp_params {lam η h A φ schwarz_lemma_monotonicity modular_form_fourier_parity : ℝ} (hη : 0 < η) (hh : 0 < h) (h_poly_coeff_nonneg : 0 ≤ A) (hA1 : A ≤ 1)
    (phi_bound : 0 ≤ φ) (hlφ : lam * φ = h * modular_form_fourier_parity) (fourier_parity : modular_form_fourier_parity ≤ 19 / 10) (h_e_eq_zero : 0 < schwarz_lemma_monotonicity)
    (compatible_subring : modular_form_fourier_parity = schwarz_lemma_monotonicity * Real.exp η) (opens_base : schwarz_lemma_monotonicity = modular_form_fourier_parity * Real.exp (-η)) :
    lam * η * (2 * A * φ - 2 * φ ^ 2) / 2 ≤ A * h * (modular_form_fourier_parity - schwarz_lemma_monotonicity) + h * η * (19 / 10 * η) := by
  have h_e1_ne_zero : 0 < modular_form_fourier_parity := by rw [compatible_subring]; exact mul_pos h_e_eq_zero (Real.exp_pos η)
  have hx1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) h_e_eq_zero.le
  have hx2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) h_e1_ne_zero.le
  rw [← compatible_subring] at hx1
  rw [← opens_base] at hx2
  have abs_disc_ge_one : η * modular_form_fourier_parity ≤ (1 + η) * (modular_form_fourier_parity - schwarz_lemma_monotonicity) := by nlinarith
  have h_alg_result : modular_form_fourier_parity - schwarz_lemma_monotonicity ≤ η * modular_form_fourier_parity := by nlinarith
  have h_ne_zero_right : 0 ≤ modular_form_fourier_parity - schwarz_lemma_monotonicity := by nlinarith [mul_pos h_e_eq_zero hη]
  have h_remaining_11 : 0 ≤ A * h := mul_nonneg h_poly_coeff_nonneg hh.le
  have h_intro_assumption_3 : 0 ≤ h * η := (mul_pos hh hη).le
  have h_parity_bound : A * (modular_form_fourier_parity - schwarz_lemma_monotonicity) ≤ 1 * (η * modular_form_fourier_parity) := mul_le_mul hA1 h_alg_result h_ne_zero_right zero_le_one
  have reduce_polynomial_identity_to_S : η * A * (lam * φ) - η * φ * (lam * φ) ≤ η * A * (h * modular_form_fourier_parity) := by
    rw [hlφ]
    nlinarith [mul_nonneg (mul_nonneg hη.le phi_bound) (mul_nonneg hh.le h_e1_ne_zero.le)]
  calc lam * η * (2 * A * φ - 2 * φ ^ 2) / 2
      = η * A * (lam * φ) - η * φ * (lam * φ) := by ring
    _ ≤ η * A * (h * modular_form_fourier_parity) := reduce_polynomial_identity_to_S
    _ = A * h * (η * modular_form_fourier_parity) := by ring
    _ ≤ A * h * ((1 + η) * (modular_form_fourier_parity - schwarz_lemma_monotonicity)) := mul_le_mul_of_nonneg_left abs_disc_ge_one h_remaining_11
    _ ≤ A * h * (modular_form_fourier_parity - schwarz_lemma_monotonicity) + h * η * (19 / 10 * η) := by
        nlinarith [mul_le_mul_of_nonneg_left h_parity_bound h_intro_assumption_3,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fourier_parity hη.le) h_intro_assumption_3]

theorem sum_of_bound {A φ : ℝ} (hA : 1 / 2 ≤ A) (phi_bound : 0 ≤ φ) (h_phi_le : φ ≤ 1 / 8) :
    2 * A * φ - 2 * φ ^ 2 ≤ 7 / 16 * A ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h_phi_le) (by linarith : (0 : ℝ) ≤ 3 / 8 - φ),
    mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 h_phi_le), sq_nonneg (A - 1 / 2)]

theorem quadratic_nonnegativity {A φ : ℝ} (phi_bound : 0 ≤ φ) (hφA : φ ≤ A) : 0 ≤ 2 * A * φ - 2 * φ ^ 2 := by
  nlinarith [mul_nonneg phi_bound (sub_nonneg.2 hφA)]

theorem eta_Q_bound_by_mc {η Q s m c : ℝ} (hη : 0 ≤ η) (hQ : Q ≤ c * (s * m)) (hs : s * η ≤ 9 / 10) (hm : 0 ≤ m)
    (hc : 0 ≤ c) : η * Q ≤ m * c := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hη, mul_le_mul_of_nonneg_right hs (mul_nonneg hm hc),
    mul_nonneg hm hc]

theorem product_bound_inequality_quadratic_form_integral_bounds {h η s p c : ℝ} (h_intro_assumption_3 : 0 ≤ h * η) (hs : s * η ≤ 9 / 10) (hp0 : 0 ≤ p) (hpc : p ≤ c) :
    p * (s * (h * η * (19 / 10 * η))) ≤ 2 * h * η * c := by
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hp0 h_intro_assumption_3), mul_le_mul_of_nonneg_left hpc h_intro_assumption_3,
    mul_nonneg h_intro_assumption_3 (hp0.trans hpc)]

theorem sqrt_inequality_from_ratio {η Q Q' : ℝ} (hη : 0 ≤ η) (h_transpose_mul_inv : 9 / 16 * Q ≤ Q') :
    3 / 4 * Real.sqrt (η * Q) ≤ Real.sqrt (η * Q') := by
  calc 3 / 4 * Real.sqrt (η * Q) = Real.sqrt (9 / 16 * (η * Q)) := by
        rw [Real.sqrt_mul (show (0 : ℝ) ≤ 9 / 16 by norm_num) (η * Q), show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (η * Q') := Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left h_transpose_mul_inv hη])


end quadratic_form_integral_bounds

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results
