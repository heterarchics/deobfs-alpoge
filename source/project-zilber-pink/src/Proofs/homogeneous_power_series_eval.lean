import Proofs.fourier_coefficient_bounds

namespace multivariable_power_series_bounds

open Complex MvPolynomial

private theorem homogeneous_eval_scaling_group_action_height_bounds {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (c : ℂ) (p : ι → ℂ) : eval (c • p) P = c ^ k * eval p P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : d.degree = k := by_contra fun n => mem_support_iff.1 hd (hP.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, e]
  ring

private theorem norm_bound_homogeneous_polynomial {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (p : ι → ℂ) : ‖eval p P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖p‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine norm_sum_le_of_le _ fun d hd => ?_
  have e : d.degree = k := by_contra fun n => mem_support_iff.1 hd (hP.coeff_eq_zero n)
  rw [norm_mul, norm_prod, ← e, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  gcongr
  exact norm_le_pi_norm p i

private theorem exponential_inequality_bound_multivariable_power_series_bounds {B k : ℕ} (hB : 0 < B) (hk : k ≠ 0) :
    (B : ℝ) ^ k * Real.exp (-(Real.pi * (1 / B))) ^ (B ^ 2 * k + 1) / (1 - Real.exp (-(Real.pi * (1 / B)))) ≤
      1 / 2 := by
  have bound_iterated : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have index_three : (0 : ℝ) < B := by linarith
  have pi := Real.pi_gt_three
  set q := Real.exp (-(Real.pi * (1 / B))) with hq
  have q0 : 0 < q := Real.exp_pos _
  have h₁ : q * (Real.pi * (1 / B) + 1) ≤ 1 := by
    calc _ ≤ q * Real.exp (Real.pi * (1 / B)) := by gcongr; exact Real.add_one_le_exp _
      _ = 1 := by rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h₂ : q * Real.pi ≤ B * (1 - q) := by
    have : q * Real.pi = B * (q * (Real.pi * (1 / B))) := by field_simp
    rw [this]
    gcongr
    linarith
  have q_bracket_bound : 0 < 1 - q := pos_of_mul_pos_left (a := 1 - q) (b := B) (by nlinarith) index_three.le
  have h₃ : B * q ^ (B ^ 2) ≤ 1 / B := by
    have e : q ^ (B ^ 2) = Real.exp (-(Real.pi * B)) := by
      rw [hq, ← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have l : (B : ℝ) ≤ Real.exp B := by linarith [Real.add_one_le_exp (B : ℝ)]
    have l₂ : (B : ℝ) * B ≤ Real.exp (Real.pi * B) := by
      calc _ ≤ Real.exp B * Real.exp B := by gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    rw [e, Real.exp_neg, le_div_iff₀ index_three, mul_right_comm, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact l₂
  have h₄ : (B * q ^ (B ^ 2)) ^ k ≤ 1 / B :=
    (pow_le_of_le_one (by positivity) (h₃.trans ((div_le_one index_three).2 bound_iterated)) hk).trans h₃
  rw [div_le_iff₀ q_bracket_bound, pow_succ, pow_mul, ← mul_assoc, ← mul_pow]
  calc _ ≤ 1 / B * q := by gcongr
    _ ≤ _ := by
      rw [one_div_mul_eq_div, div_le_iff₀ index_three]
      nlinarith

namespace System

variable {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)

noncomputable def system_power_series (s : S) (i : ι) : MvPowerSeries σ ℂ := (X.weakly_holomorphic_modular_forms s i).choose

theorem system_power_series_domain_membership (s : S) (i : ι) : mv_power_series_has_sum_on_set X.domain (X.system_power_series s i) fun ξ => X.value s ξ i :=
  (X.weakly_holomorphic_modular_forms s i).choose_spec.1

theorem system_coefficient_degree_bound (s : S) (i : ι) (d : σ →₀ ℕ) :
    is_sum_of_finite_order_roots ((d.degree + 2) ^ B) (MvPowerSeries.coeff d (X.system_power_series s i)) :=
  (X.weakly_holomorphic_modular_forms s i).choose_spec.2 d

private theorem system_value_in_set (s : S) {ξ : σ → ℂ} (h : ξ ∈ X.domain) : X.value s ξ ∈ X.span_membership_set :=
  ⟨s, ξ, h, 1, one_ne_zero, (one_smul _ _).symm⟩

private theorem homogeneous_eval_halved_bound {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (hk : k ≠ 0)
    (h : ∀ s (d : σ →₀ ℕ), d.degree ≤ B ^ 2 * k → MvPowerSeries.coeff d (aeval (X.system_power_series s) P) = 0) {m : ℝ}
    (m0 : 0 ≤ m) (hm : ∀ p ∈ X.span_membership_set, ‖eval p P‖ ≤ m * ‖p‖ ^ k) :
    ∀ p ∈ X.span_membership_set, ‖eval p P‖ ≤ m * (1 / 2) * ‖p‖ ^ k := by
  rintro _ ⟨s, ξ, hξ, c, -, rfl⟩
  obtain ⟨s', η, hη, c', -, e⟩ := X.reduce s ξ hξ
  have index_three : (0 : ℝ) < B := by exact_mod_cast X.pos
  have key := (mv_power_series_has_sum_on_set.aeval (X.system_power_series_domain_membership s') P).conjunction_cardinality_bounds (k := B ^ 2 * k + 1)
    (fun d hd => h s' d (Nat.lt_succ_iff.1 hd)) (X.h_reduced_subset hη) (ε := 1 / B)
    (m := m * (B * ‖X.value s' η‖) ^ k) (by positivity) fun t ht => by
      obtain ⟨l₁, l₂⟩ := X.lower η hη t (by rw [ht, neg_div])
      refine ⟨l₁, (hm _ (X.system_value_in_set s' l₁)).trans ?_⟩
      gcongr
      exact l₂ s'
  have power_param := exponential_inequality_bound_multivariable_power_series_bounds X.pos hk
  have fin : ‖eval (X.value s' η) P‖ ≤ m * (1 / 2) * ‖X.value s' η‖ ^ k := by
    refine key.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power_param m0)
      (by positivity)))
    ring
  rw [e, smul_smul, homogeneous_eval_scaling_group_action_height_bounds hP, norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm]
  gcongr

theorem eval_zero_iff_homogeneous {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    (h : ∀ s (d : σ →₀ ℕ), d.degree ≤ B ^ 2 * k → MvPowerSeries.coeff d (aeval (X.system_power_series s) P) = 0) :
    ∀ p ∈ X.span_membership_set, eval p P = 0 := by
  by_cases hk : k = 0
  · rintro _ ⟨s, -⟩
    rw [hk, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
    have := h s 0 (by simp)
    rw [hP, aeval_C] at this
    rw [hP, eval_C]
    simpa [MvPowerSeries.algebraMap_apply] using this
  have all (n : ℕ) : ∀ p ∈ X.span_membership_set, ‖eval p P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * (1 / 2) ^ n * ‖p‖ ^ k := by
    induction n with
    | zero => simpa using fun p _ => norm_bound_homogeneous_polynomial hP p
    | succ n ih => simpa only [pow_succ, mul_assoc] using X.homogeneous_eval_halved_bound hP hk h (by positivity) ih
  intro p hp
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
    (∑ d ∈ P.support, ‖P.coeff d‖)).mul_const (‖p‖ ^ k)
  simpa using ge_of_tendsto' lim fun n => all n p hp

theorem aeval_vanishing_from_eval (kernel_nonzero : X.span_membership_set.Nonempty) {P : MvPolynomial ι ℂ} (h : ∀ p ∈ X.span_membership_set, eval p P = 0) (s : S) :
    aeval (X.system_power_series s) P = 0 := by
  obtain ⟨-, -, ξ, hξ, -⟩ := kernel_nonzero
  refine mv_power_series_has_sum_on_set.e_vanishes_above_R (fun η hη => ?_) X.isOpen ⟨ξ, hξ⟩ fun η hη t => X.floor_in_Icc η hη t (by simp)
  simpa only [h _ (X.system_value_in_set s hη)] using mv_power_series_has_sum_on_set.aeval (X.system_power_series_domain_membership s) P η hη

end System

end multivariable_power_series_bounds
