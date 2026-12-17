import Proofs.vanishing_order_bump_functions

noncomputable section

open Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core.core_approximation_spaces.weighted_function_space

open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

omit [TopologicalSpace X] in
private lemma valuation_nonneg_on_module (x : X) : 0 ≤ U.α x := by
  unfold structure_with_polynomial_data.α
  apply Real.log_nonneg
  have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem zero_in_weighted_space (φ : X → ℝ) : (fun _ => (0 : ℂ)) ∈ U.cauchy_bounded_distance φ :=
  ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun x _ => by simp⟩

theorem weighted_space_additive {φ : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.cauchy_bounded_distance φ) (hg : g ∈ U.cauchy_bounded_distance φ) :
    (fun z => f z + g z) ∈ U.cauchy_bounded_distance φ := by
  obtain ⟨hfh, rational_in_zmultiples_implies_zero, C₁, hC₁⟩ := hf
  obtain ⟨hgh, hg0, C₂, hC₂⟩ := hg
  refine ⟨fun O σ h => (hfh O σ h).add (hgh O σ h), fun x hx => by simp [rational_in_zmultiples_implies_zero x hx, hg0 x hx],
    2 * C₁ + 2 * C₂, fun x hx => ?_⟩
  have h1 := hC₁ x hx
  have h2 := hC₂ x hx
  have h3 : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

theorem weighted_space_scalar_mult {φ : X → ℝ} (a : ℂ) {f : X → ℂ} (hf : f ∈ U.cauchy_bounded_distance φ) : (fun z => a * f z) ∈ U.cauchy_bounded_distance φ := by
  obtain ⟨hfh, rational_in_zmultiples_implies_zero, C, hC⟩ := hf
  refine ⟨fun O σ h => (hfh O σ h).const_mul a, fun x hx => by simp [rational_in_zmultiples_implies_zero x hx], ‖a‖ ^ 2 * C, fun x hx => ?_⟩
  rw [norm_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

private lemma weighted_space_exp_bound {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.cauchy_bounded_distance φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := by
  obtain ⟨-, -, C, hC⟩ := hf
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

theorem weighted_space_monotone_in_weight {a b : ℕ} (hab : a ≤ b) : U.cauchy_bounded_distance ((a : ℝ) • U.α) ⊆ U.cauchy_bounded_distance ((b : ℝ) • U.α) := by
  intro f hf
  obtain ⟨C, valuation_compat_4, hC⟩ := weighted_space_exp_bound hf
  refine ⟨hf.1, hf.2.1, C, fun x hx => (hC x hx).trans (mul_le_mul_of_nonneg_left ?_ valuation_compat_4)⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (valuation_nonneg_on_module x))

theorem product_in_sublevel_space {a b : ℕ} {f g : X → ℂ} (hf : f ∈ U.cauchy_bounded_distance ((a : ℝ) • U.α)) (hg : g ∈ U.cauchy_bounded_distance ((b : ℝ) • U.α)) :
    (fun z => f z * g z) ∈ U.cauchy_bounded_distance (((a + b : ℕ) : ℝ) • U.α) := by
  obtain ⟨C₁, h_c1_nonneg, hC₁⟩ := weighted_space_exp_bound hf
  obtain ⟨C₂, c2_nonneg, hC₂⟩ := weighted_space_exp_bound hg
  refine ⟨fun O σ h => (hf.1 O σ h).mul (hg.1 O σ h), fun x hx => by simp [hf.2.1 x hx], C₁ * C₂,
    fun x hx => ?_⟩
  rw [norm_mul, mul_pow]
  have := mul_le_mul (hC₁ x hx) (hC₂ x hx) (sq_nonneg _) (mul_nonneg h_c1_nonneg (Real.exp_pos _).le)
  refine this.trans (le_of_eq ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_add, add_mul, Real.exp_add]
  ring

private lemma mv_poly_eval_differentiable_weighted_function_space {n : ℕ} (poly_family : complex_vector_main_multivariable_approximation n) (s : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : complex_vector_main_multivariable_approximation n => MvPolynomial.eval (ξ - poly_family) s := by
  induction s using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.sub_apply]
    exact hp.mul ((differentiable_apply i).sub_const _)

private lemma mv_poly_eval_growth_bound_weighted_function_space {n T : ℕ} (poly_family : complex_vector_main_multivariable_approximation n) (s : MvPolynomial (Fin n) ℂ) (hs : s.totalDegree ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : complex_vector_main_multivariable_approximation n, ‖MvPolynomial.eval (ξ - poly_family) s‖ ≤ M * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ T := by
  set K : ℝ := 1 + ∑ i, ‖poly_family i‖
  have hK : 1 ≤ K := by
    have : 0 ≤ ∑ i, ‖poly_family i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  refine ⟨(∑ d ∈ s.support, ‖s.coeff d‖) * K ^ T,
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (by linarith) _), fun ξ => ?_⟩
  set ρ : ℝ := 1 + squared_norm_sum_main_multivariable_approximation ξ
  have analytic_at_squared_norm : 0 ≤ squared_norm_sum_main_multivariable_approximation ξ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hρ : 1 ≤ ρ := by linarith
  have hypothesis_name : ∀ i, ‖(ξ - poly_family) i‖ ≤ K * ρ := by
    intro i
    have h1 : ‖ξ i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ‖ξ i‖ ≤ ρ := by nlinarith [sq_nonneg (‖ξ i‖ - 1)]
    have h3 : ‖poly_family i‖ ≤ K - 1 := by
      have := Finset.single_le_sum (f := fun j => ‖poly_family j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      simp only [K]; linarith
    calc ‖(ξ - poly_family) i‖ ≤ ‖ξ i‖ + ‖poly_family i‖ := by rw [Pi.sub_apply]; exact norm_sub_le _ _
      _ ≤ ρ + (K - 1) * ρ := by nlinarith
      _ = K * ρ := by ring
  have div_nonneg_2 : 1 ≤ K * ρ := one_le_mul_of_one_le_of_one_le hK hρ
  rw [MvPolynomial.eval_eq', mul_assoc, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖(ξ - poly_family) i ^ d i‖ ≤ ∏ i, (K * ρ) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hypothesis_name i) _
    _ = (K * ρ) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (K * ρ) ^ T := by
        refine pow_le_pow_right₀ div_nonneg_2 ((le_of_eq ?_).trans ((MvPolynomial.le_totalDegree hd).trans hs))
        rw [Finsupp.sum_fintype]
        intro; rfl
    _ = K ^ T * ρ ^ T := mul_pow _ _ _

private lemma indicator_eval_in_weighted_space {T : ℕ} (s : MvPolynomial (Fin n) ℂ) (poly_family : complex_vector_main_multivariable_approximation n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - poly_family) s) z) ∈ U.cauchy_bounded_distance (((2 * T : ℕ) : ℝ) • U.α) := by
  obtain ⟨M, omega1_relation, hM⟩ := mv_poly_eval_growth_bound_weighted_function_space poly_family s hs
  refine ⟨fun O σ h => ?_, fun x hx => Set.indicator_of_notMem hx _, M ^ 2, fun x hx => ?_⟩
  · refine ((mv_poly_eval_differentiable_weighted_function_space poly_family s).differentiableOn).congr fun ξ hξ => ?_
    obtain ⟨h_sigma_property, hpq_result⟩ := h.2.2 ξ hξ
    simp [Set.indicator_of_mem h_sigma_property, hpq_result]
  · dsimp only
    rw [Set.indicator_of_mem hx]
    have hρ : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have exp_nilpotent_intertiner : Real.exp ((((2 * T : ℕ) : ℝ) • U.α) x) = ((1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ T) ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, structure_with_polynomial_data.α]
      rw [Real.exp_nat_mul, Real.exp_log hρ, ← pow_mul, mul_comm T 2]
    rw [exp_nilpotent_intertiner, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2

private lemma product_power_in_weighted_space {c k : ℕ} {g h : X → ℂ} (hg : g ∈ U.cauchy_bounded_distance ((c : ℝ) • U.α))
    (hh : h ∈ U.cauchy_bounded_distance ((k : ℝ) • U.α)) (m : ℕ) : (fun z => h z * g z ^ m) ∈ U.cauchy_bounded_distance (((k + m * c : ℕ) : ℝ) • U.α) := by
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    have := product_in_sublevel_space ih hg
    rw [show k + m * c + c = k + (m + 1) * c by ring] at this
    convert this using 2 with z
    ring

theorem indicator_poly_times_product_in_weighted_space {c r T : ℕ} {g : Fin r → X → ℂ} (hg : ∀ i, g i ∈ U.cauchy_bounded_distance ((c : ℝ) • U.α))
    (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ) (poly_family : complex_vector_main_multivariable_approximation n) (hs : s.totalDegree ≤ T) :
    (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - poly_family) s) z * ∏ i, g i z ^ β i) ∈
      U.cauchy_bounded_distance ((((∑ i, β i) * c + 2 * T : ℕ) : ℝ) • U.α) := by
  have key : ∀ t : Finset (Fin r),
      (fun z => U.Ω.indicator (fun z => MvPolynomial.eval (U.p z - poly_family) s) z * ∏ i ∈ t, g i z ^ β i) ∈
        U.cauchy_bounded_distance (((2 * T + (∑ i ∈ t, β i) * c : ℕ) : ℝ) • U.α) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using indicator_eval_in_weighted_space s poly_family hs
    | insert j t hj ih =>
      have := product_power_in_weighted_space (hg j) ih (β j)
      rw [show 2 * T + (∑ i ∈ t, β i) * c + β j * c = 2 * T + (∑ i ∈ insert j t, β i) * c by
        rw [Finset.sum_insert hj]; ring] at this
      convert this using 2 with z
      rw [Finset.prod_insert hj]
      ring
  have := key Finset.univ
  rwa [add_comm] at this

end bounded_height_framework.height_bound_conjectures_2.Core.core_approximation_spaces.weighted_function_space
