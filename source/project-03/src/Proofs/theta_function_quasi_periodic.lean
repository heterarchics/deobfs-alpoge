module
public import Proofs.gauss_sum_poly_pit
import Proofs.theta_quasi_periodicity
import Proofs.fourier_uniqueness
import Proofs.monomial_series_convergence
import Proofs.gaussian_theta_summability_7
import Proofs.rational_vector_bounds

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial MeasureTheory Complex Matrix

variable {g : ℕ}

private def theta_char (M : ℕ) (k : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * ∑ j, (k j : ℂ) / M * z j)

private def theta_multiplier (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z))

private theorem theta_char_additive (M : ℕ) (k : Fin g → ℤ) (z w : Fin g → ℂ) :
    theta_char M k (z + w) = theta_char M k z * theta_char M k w := by
  unfold theta_char
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem theta_char_zero (M : ℕ) (k : Fin g → ℤ) : theta_char M k 0 = 1 := by
  simp [theta_char]

private theorem theta_char_real_eval {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) (t : Fin g → ℝ) :
    theta_char M k (fun j => ((M * t j : ℝ) : ℂ)) =
      exp (2 * Real.pi * I * ((∑ j, (k j : ℝ) * t j : ℝ) : ℂ)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold theta_char
  congr 1
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem theta_multiplier_shift {M : ℕ} (hM : 0 < M) (l : ℕ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (p k : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_multiplier M τ p z ^ l * theta_char M k z =
      exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) *
        theta_char M (k - ((l * M ^ 2 : ℕ) : ℤ) • p) z := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold theta_multiplier theta_char
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  have h : ∀ j, ((k j : ℂ) - (l * M ^ 2) * p j) / M * z j =
      (k j : ℂ) / M * z j - l * (M * p j * z j) := by
    intro j
    field_simp
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem weighted_homog_eval_scaling {M j l : ℕ}
    {G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ}
    (hG : G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l))
    (x : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (weight_homogeneous_pair g M i).2 * x i) G = μ ^ l * eval x G := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (mem_support_iff.mp hd)
  have hl : ∑ i ∈ d.support, (weight_homogeneous_pair g M i).2 * d i = l := by
    have h2 := congrArg Prod.snd hw
    rw [Finsupp.weight_apply, Finsupp.sum, Prod.snd_sum] at h2
    simpa [smul_eq_mul, mul_comm] using h2
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hl]

private theorem theta_poly_quasi_periodic {M j l : ℕ}
    {G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ}
    (hG : G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (p : Fin g → ℤ) (z : Fin g → ℂ) :
    eval_multivariate_poly_on_matrix M τ G (z + shift_vector τ (fun j => (M : ℤ) * p j) 0) =
      theta_multiplier M τ p z ^ l * eval_multivariate_poly_on_matrix M τ G z := by
  unfold eval_multivariate_poly_on_matrix
  change eval (evaluation_map_gaussian_theta_transformations_2 M τ _) G = theta_multiplier M τ p z ^ l * eval (evaluation_map_gaussian_theta_transformations_2 M τ z) G
  rw [← weighted_homog_eval_scaling hG]
  congr 2
  funext i
  rcases i with c | c
  · simp [evaluation_map_gaussian_theta_transformations_2, weight_homogeneous_pair]
  · simp only [evaluation_map_gaussian_theta_transformations_2, weight_homogeneous_pair, Sum.elim_inr, pow_one]
    rw [theta_quasi_periodicity_main g M τ z _ 0 c hτ]
    congr 1
    unfold theta_multiplier
    set n : ℤ := ∑ j, p j * ((c.2 j : ℕ) : ℤ) with hn
    have key : -(Real.pi * I * ((fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ)) ⬝ᵥ
          fun j => z j + ((c.2 j : ℕ) : ℂ) / M) +
        2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) =
        (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) +
          ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        have : IsEmpty (Fin g) := ⟨fun j => (c.2 j).elim0⟩
        simp [dotProduct, hn]
      · have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
        simp only [dotProduct, hn]
        push_cast
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero,
          mul_add, Finset.sum_add_distrib]
        field_simp
        ring
    rw [key, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem theta_poly_eval_formula (M : ℕ)
    (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    eval_multivariate_poly_on_matrix M τ G z = eval (sum_elim_theta_map M τ z) G := by
  simp only [eval_multivariate_poly_on_matrix]
  rfl

private theorem theta_index_formula {M : ℕ} (hM : 0 < M)
    {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ} (n : indexed_sigma_type m → Fin g → ℤ) :
    right_component_sum_gaussian_theta_transformations n = fun j => ((∑ s : indexed_sigma_type m, if s.1.isRight then
      (M : ℤ) * n s j + ((sigma_fst_extract s).1 j : ℕ) else 0 : ℤ) : ℚ) / M := by
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [right_component_sum_gaussian_theta_transformations, Finset.sum_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · simp only [rational_vector_from_integer]
    field_simp
  · simp

private theorem theta_rational_vanishing {M : ℕ} (hM : 0 < M)
    (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) {v : Fin g → ℚ}
    (boolean_component_weight : v ∉ Set.range fun k : Fin g → ℤ => fun j => (k j : ℚ) / M) :
    mv_poly_theta_eval G A v = 0 := by
  unfold mv_poly_theta_eval
  refine Finset.sum_eq_zero fun m _ => ?_
  have : IsEmpty {n : indexed_sigma_type m → Fin g → ℤ //
      outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v} := by
    refine ⟨fun n => boolean_component_weight ⟨fun j => ∑ s : indexed_sigma_type m, if s.1.isRight then
      (M : ℤ) * n.1 s j + ((sigma_fst_extract s).1 j : ℕ) else 0, ?_⟩⟩
    exact (theta_index_formula hM n.1).symm.trans n.2.2
  rw [theta_series_at_point, tsum_empty, mul_zero]

private theorem theta_fourier_expansion {M : ℕ} (hM : 0 < M)
    (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    ∃ D : (Fin g → ℤ) → ℂ, ∀ z, Summable (fun k => ‖D k * theta_char M k z‖) ∧
      HasSum (fun k => D k * theta_char M k z) (eval_multivariate_poly_on_matrix M τ G z) := by
  classical
  have hE := fun z => main_convergence_prop_gaussian_theta_transformations_2 g M main_result_gaussian_theta_transformations_17
    (main_result_gaussian_theta_transformations_18 g M) hM G τ z hτ
  let T : Matrix (Fin g) (Fin g) ℚ → ℂ := fun A =>
    exp (Real.pi * I * ∑ j, ∑ k, (A j k : ℂ) * τ j k)
  let d : (Fin g → ℚ) → ℂ := fun v => ∑' A, mv_poly_theta_eval G A v * T A
  let φ : (Fin g → ℤ) → (Fin g → ℚ) := fun k j => (k j : ℚ) / M
  have hsplit : ∀ A v (w : Fin g → ℂ), archimedean_factor A v τ w =
      T A * exp (2 * Real.pi * I * ∑ j, (v j : ℂ) * w j) := by
    intro A v w
    simp only [archimedean_factor, T, ← Complex.exp_add]
  have h_summable_eval : ∀ v, Summable fun A => mv_poly_theta_eval G A v * T A := by
    intro v
    have h0 := ((Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)).summable_iff.mpr
      (hE 0).1).prod_factor v
    refine Summable.of_norm (h0.congr fun A => ?_)
    simp [hsplit]
  have hinj : Function.Injective φ := by
    intro k k' h
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    funext j
    have := congrFun h j
    simp only [φ, div_left_inj' hM', Int.cast_inj] at this
    exact this
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ v ∉ Set.range φ, d v = 0 := by
    intro v boolean_component_weight
    simp [d, theta_rational_vanishing hM G _ boolean_component_weight]
  refine ⟨fun k => d (φ k), fun z => ?_⟩
  let F : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ := fun galois_representation_structure_sigma_decomposition_and_lattice =>
    mv_poly_theta_eval G galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z
  let ev : (Fin g → ℚ) → ℂ := fun v => exp (2 * Real.pi * I * ∑ j, (v j : ℂ) * z j)
  have has_fderiv_series : HasSum (F ∘ Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ))
      (eval (sum_elim_theta_map M τ z) G) := (Equiv.prodComm _ _).hasSum_iff.mpr (hE z).2
  have h_valuation_norm : Summable ((fun galois_representation_structure_sigma_decomposition_and_lattice => ‖F galois_representation_structure_sigma_decomposition_and_lattice‖) ∘
      Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)) :=
    (Equiv.prodComm _ _).summable_iff.mpr (hE z).1
  have last_component_2 : ∀ v, HasSum (fun A => (F ∘ Equiv.prodComm (Fin g → ℚ)
      (Matrix (Fin g) (Fin g) ℚ)) (v, A)) (d v * ev v) := by
    intro v
    have := (h_summable_eval v).hasSum.mul_right (ev v)
    convert this using 1
    funext A
    simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, F, hsplit, ev]
    ring
  have hsum : HasSum (fun v => d v * ev v) (eval (sum_elim_theta_map M τ z) G) :=
    has_fderiv_series.prod_fiberwise last_component_2
  have hbound : ∀ v, ‖d v * ev v‖ ≤ ∑' A, ((fun galois_representation_structure_sigma_decomposition_and_lattice => ‖F galois_representation_structure_sigma_decomposition_and_lattice‖) ∘
      Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)) (v, A) := by
    intro v
    rw [← (last_component_2 v).tsum_eq]
    exact norm_tsum_le_tsum_norm (h_valuation_norm.prod_factor v)
  have h_summable_norm_2 : Summable fun v => ‖d v * ev v‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound h_valuation_norm.prod
  have hcomp : ∀ k, d (φ k) * ev (φ k) = d (φ k) * theta_char M k z := by
    intro k
    simp only [ev, φ, theta_char]
    push_cast
    rfl
  constructor
  · have := (hinj.summable_iff (f := fun v => ‖d v * ev v‖)
      (fun v boolean_component_weight => by simp [house_zero_eq_zero_house_function_and_theta_polynomials v boolean_component_weight])).mpr h_summable_norm_2
    refine this.congr fun k => ?_
    simp only [Function.comp, hcomp]
  · rw [theta_poly_eval_formula]
    have := (hinj.hasSum_iff (f := fun v => d v * ev v)
      (fun v boolean_component_weight => by simp [house_zero_eq_zero_house_function_and_theta_polynomials v boolean_component_weight])).mpr hsum
    refine this.congr_fun fun k => ?_
    simp only [Function.comp, hcomp]

private theorem integral_exp_integer (n : ℤ) :
    ∫ x in Set.Icc (0 : ℝ) 1, exp (2 * Real.pi * I * n * x) = if n = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hn
  · subst hn; simp
  · have hc : (2 * Real.pi * I * n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero, hn]
    rw [integral_exp_mul_complex hc]
    have h1 : exp (2 * Real.pi * I * n) = 1 := by
      convert exp_int_mul_two_pi_mul_I n using 2
      ring
    simp [h1]

private theorem integral_exp_multidim (n : Fin g → ℤ) :
    ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
      exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * x j) = if n = 0 then 1 else 0 := by
  have H_product_rule : ∀ x : Fin g → ℝ, exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * x j) =
      ∏ j, exp (2 * Real.pi * I * n j * x j) := by
    intro x
    rw [← Complex.exp_sum, Finset.mul_sum]
    exact congrArg exp (Finset.sum_congr rfl fun j _ => by ring)
  simp_rw [H_product_rule]
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun j (x : ℝ) => exp (2 * Real.pi * I * n j * x))]
  simp_rw [integral_exp_integer]
  split_ifs with hn
  · subst hn; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj)

private theorem fourier_coefficient_recovery {M : ℕ} (hM : 0 < M) {f : (Fin g → ℂ) → ℂ}
    {D : (Fin g → ℤ) → ℂ}
    (hD : ∀ z, Summable (fun k => ‖D k * theta_char M k z‖) ∧
      HasSum (fun k => D k * theta_char M k z) (f z))
    (m : Fin g → ℤ) : gauss_integral M f m = D m := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hDs : Summable fun k => ‖D k‖ := by
    simpa [theta_char_zero] using (hD 0).1
  have key : ∀ x : Fin g → ℝ, f (fun i => (M : ℂ) * x i) *
      exp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * x i) =
      ∑' k, D k * exp (2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j) := by
    intro x
    rw [← ((hD fun i => (M : ℂ) * x i).2.mul_right
      (exp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * x i))).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [theta_char, mul_assoc, ← exp_add]
    congr 2
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    have : ∀ j, (k j : ℂ) / M * (M * x j) = k j * x j := fun j => by field_simp
    simp only [this]
    ring
  unfold gauss_integral
  simp_rw [key]
  have h_poly_ineq_2 : IsCompact (Set.univ.pi fun _ : Fin g => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hnorm : ∀ k (x : Fin g → ℝ),
      ‖D k * exp (2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j)‖ = ‖D k‖ := by
    intro k x
    have : 2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j =
        ((2 * Real.pi * ∑ j, ((k - m) j : ℝ) * x j : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [norm_mul, this, norm_exp_ofReal_mul_I, mul_one]
  rw [← integral_tsum_of_summable_integral_norm]
  · simp_rw [integral_const_mul, integral_exp_multidim, sub_eq_zero]
    simp
  · intro k
    exact ContinuousOn.integrableOn_compact h_poly_ineq_2 (by fun_prop)
  · simp_rw [hnorm, integral_const, smul_eq_mul]
    exact hDs.mul_left _

private theorem fourier_coefficient_shift {M l : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ} {D : (Fin g → ℤ) → ℂ}
    (hD : ∀ z, Summable (fun k => ‖D k * theta_char M k z‖) ∧
      HasSum (fun k => D k * theta_char M k z) (f z))
    (p : Fin g → ℤ)
    (hf : ∀ z, f (z + shift_vector τ (fun j => (M : ℤ) * p j) 0) =
      theta_multiplier M τ p z ^ l * f z)
    (k : Fin g → ℤ) :
    D k * theta_char M k (shift_vector τ (fun j => (M : ℤ) * p j) 0) =
      exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) *
        D (k + ((l * M ^ 2 : ℕ) : ℤ) • p) := by
  classical
  set w := shift_vector τ (fun j => (M : ℤ) * p j) 0 with hw
  set κ := exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) with hκ
  set N : ℤ := ((l * M ^ 2 : ℕ) : ℤ) with hN
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := Equiv.addRight (N • p)
  have h_sum_eq_16 : Summable (fun k => ‖D k‖) := by
    simpa [theta_char_zero] using (hD 0).1
  have h_summable_shifted : Summable (fun k => ‖D (k + N • p)‖) :=
    (e.summable_iff.mpr h_sum_eq_16 : _)
  set c : (Fin g → ℤ) → ℂ := fun k => D k * theta_char M k w - κ * D (k + N • p) with hc
  have hcs : Summable (fun k => ‖c k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((hD w).1.add (h_summable_shifted.mul_left ‖κ‖))
    calc ‖c k‖ ≤ ‖D k * theta_char M k w‖ + ‖κ * D (k + N • p)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_mul κ]
  have h_admissible_representability : ∀ x : Fin g → ℂ, HasSum (fun k => c k * theta_char M k x) 0 := by
    intro x
    have h1 : HasSum (fun k => D k * theta_char M k w * theta_char M k x) (f (x + w)) := by
      convert (hD (x + w)).2 using 1
      funext k
      rw [theta_char_additive]
      ring
    have h2 : HasSum (fun k => κ * D (k + N • p) * theta_char M k x) (f (x + w)) := by
      have h := (hD x).2.mul_left (theta_multiplier M τ p x ^ l)
      rw [← hf x] at h
      have h' := (e.hasSum_iff).mpr h
      convert h' using 1
      funext k
      simp only [Function.comp_apply, e, Equiv.coe_addRight]
      rw [mul_left_comm, theta_multiplier_shift hM, add_sub_cancel_right]
      ring
    convert h1.sub h2 using 1
    · funext k
      simp only [hc]
      ring
    · simp
  have house_zero_eq_zero_house_function_and_theta_polynomials := fourier_uniqueness_theorem (Fin g) c hcs (fun t => by
    convert h_admissible_representability (fun j => ((M * t j : ℝ) : ℂ)) using 1
    funext n
    rw [theta_char_real_eval hM])
  have hk := congrFun house_zero_eq_zero_house_function_and_theta_polynomials k
  simp only [hc, Pi.zero_apply] at hk
  exact sub_eq_zero.mp hk

public theorem weighted_homogeneous_vanishing_gaussian_theta_transformations : weighted_homog_vanishing_prop := by
  intro g M j l G τ hM hl hG hτ hc
  obtain ⟨D, hD⟩ := theta_fourier_expansion hM G hτ
  have h_deg : ∀ m, gauss_integral M (eval_multivariate_poly_on_matrix M τ G) m = D m :=
    fourier_coefficient_recovery hM hD
  have hN : (0 : ℤ) < ((l * M ^ 2 : ℕ) : ℤ) := by
    have : 0 < l * M ^ 2 := Nat.mul_pos (by omega) (pow_pos hM 2)
    exact_mod_cast this
  have height_product_bound_height_invariance_and_dependence : ∀ k : Fin g → ℤ, (∀ i, 0 ≤ k i ∧ k i < ((l * M ^ 2 : ℕ) : ℤ)) → D k = 0 := by
    intro k hk
    have h := congrFun hc (fun i => ⟨(k i).toNat, by have := hk i; omega⟩)
    simp only [gauss_sum_poly_eval, Pi.zero_apply] at h
    rw [← h_deg k, ← h]
    congr 1
    funext i
    simp [Int.toNat_of_nonneg (hk i).1]
  have cubic_diophantine_bound_for_helper_fn : ∀ k, D k = 0 := by
    intro k
    set N : ℤ := ((l * M ^ 2 : ℕ) : ℤ) with card_def_2
    have h := fourier_coefficient_shift (l := l) hM hD (fun i => -(k i / N))
      (theta_poly_quasi_periodic hG hτ.1 _) k
    rw [height_product_bound_height_invariance_and_dependence (k + N • fun i => -(k i / N)) (fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · have := Int.emod_nonneg (k i) hN.ne'
        rw [Int.emod_def] at this
        linarith
      · have := Int.emod_lt_of_pos (k i) hN
        rw [Int.emod_def] at this
        linarith)] at h
    rw [mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by unfold theta_char; exact exp_ne_zero _)
  funext z
  have h0 : HasSum (fun k => D k * theta_char M k z) 0 := by
    simp only [cubic_diophantine_bound_for_helper_fn, zero_mul]
    exact hasSum_zero
  exact (hD z).2.unique h0

end bounded_height_framework.gaussian_theta_transformations
