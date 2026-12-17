import Proofs.harmonic_transfer_structure
import Proofs.gauss_sum_norm_inequality

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.theta_series_transformations
open MvPolynomial Matrix Complex bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}

def coeff_to_real_normalized (c : derivation_rank_kernel_structure g M) : Fin g → ℝ := fun j => ((c.1 j : ℕ) : ℝ) / M

def lattice_shift_vector_theta_series_transformations (c : derivation_rank_kernel_structure g M) : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M

def generalized_theta_series_theta_series_transformations (τ : Matrix (Fin g) (Fin g) ℂ) (a a' : Fin g → ℝ) (b b' : Fin g → ℂ) (P : MvPolynomial (Fin g) ℂ)
    (z : Fin g → ℂ) : ℂ := ∑' n : (Fin g → ℤ) × (Fin g → ℤ),
  eval (fun j => ((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ)) P *
    theta_function_kernel τ (z + b) (fun j => n.1 j + a j) * theta_function_kernel τ (I • z + b') (fun j => n.2 j + a' j)

theorem polynomial_eval_exponential_bound (P : MvPolynomial (Fin g) ℂ) : ∃ K D : ℝ, 0 ≤ K ∧ 0 ≤ D ∧
    ∀ w : Fin g → ℂ, ‖eval w P‖ ≤ K * Real.exp (D * ∑ j, ‖w j‖) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, le_rfl, fun w => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨K, D, K0, norm_quotient_bound, h⟩ := hP
    obtain ⟨K', D', h_witness_8, h_degree_bounds_2, h'⟩ := hQ
    refine ⟨K + K', max D D', by positivity, le_max_of_le_left norm_quotient_bound, fun w => ?_⟩
    have s0 : 0 ≤ ∑ j, ‖w j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have e1 : Real.exp (D * ∑ j, ‖w j‖) ≤ Real.exp (max D D' * ∑ j, ‖w j‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) s0)
    have e2 : Real.exp (D' * ∑ j, ‖w j‖) ≤ Real.exp (max D D' * ∑ j, ‖w j‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) s0)
    rw [eval_add]
    calc ‖eval w P + eval w Q‖ ≤ ‖eval w P‖ + ‖eval w Q‖ := norm_add_le _ _
      _ ≤ K * Real.exp (max D D' * ∑ j, ‖w j‖) + K' * Real.exp (max D D' * ∑ j, ‖w j‖) :=
        add_le_add ((h w).trans (mul_le_mul_of_nonneg_left e1 K0))
          ((h' w).trans (mul_le_mul_of_nonneg_left e2 h_witness_8))
      _ = _ := by ring
  | mul_X P j hP =>
    obtain ⟨K, D, K0, norm_quotient_bound, h⟩ := hP
    refine ⟨K, D + 1, K0, by linarith, fun w => ?_⟩
    have hj : ‖w j‖ ≤ Real.exp (∑ i, ‖w i‖) := by
      have := Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      linarith [Real.add_one_le_exp (∑ i, ‖w i‖)]
    rw [eval_mul, eval_X, norm_mul, add_mul, one_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (h w) hj (norm_nonneg _) (by positivity)

theorem theta_summable_with_exponential_weight (hτ : symmetric_positive_definite_complex_matrix τ) (a : Fin g → ℝ) (z : Fin g → ℂ) (R : ℝ) :
    Summable fun n : Fin g → ℤ =>
      ‖theta_function_kernel τ z fun j => n j + a j‖ * Real.exp (R * ∑ j, |(n j : ℝ) + a j|) := by
  obtain ⟨δ, hδ, hY⟩ := hτ.imaginary_part_positive_definite
  refine (gauss_sum_summability 0 hδ hY a z R).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have h0 : 0 ≤ Real.pi * δ / 2 * ∑ j, ((n j : ℝ) + a j) ^ 2 := by positivity
  simp only [multiset_product_of_reals, Multiset.map_zero, Multiset.prod_zero, norm_one, one_mul]
  gcongr
  linarith

theorem theta_series_abs_summable_theta_series_transformations (hτ : symmetric_positive_definite_complex_matrix τ) (P : MvPolynomial (Fin g) ℂ) (a a' : Fin g → ℝ) (z z' : Fin g → ℂ) (R : ℝ) :
    Summable fun n : (Fin g → ℤ) × (Fin g → ℤ) =>
      ‖eval (fun j => ((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ)) P‖ *
        ‖theta_function_kernel τ z fun j => n.1 j + a j‖ * ‖theta_function_kernel τ z' fun j => n.2 j + a' j‖ *
          Real.exp (R * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) := by
  obtain ⟨K, D, K0, norm_quotient_bound, hK⟩ := polynomial_eval_exponential_bound P
  have h := ((theta_summable_with_exponential_weight hτ a z (D + R)).mul_of_nonneg
    (theta_summable_with_exponential_weight hτ a' z' (D + R)) (fun n => by simp only [Pi.zero_apply]; positivity)
      fun n => by simp only [Pi.zero_apply]; positivity).mul_left K
  refine h.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hw : ∑ j, ‖((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ)‖ ≤
      ∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := (hK (fun j => ((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hw norm_quotient_bound)) K0)
  have e : Real.exp (D * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) *
      Real.exp (R * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) =
      Real.exp ((D + R) * ∑ j, |(n.1 j : ℝ) + a j|) * Real.exp ((D + R) * ∑ j, |(n.2 j : ℝ) + a' j|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc _ ≤ K * Real.exp (D * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) *
        ‖theta_function_kernel τ z fun j => n.1 j + a j‖ * ‖theta_function_kernel τ z' fun j => n.2 j + a' j‖ *
          Real.exp (R * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) := by gcongr
    _ = _ := by
      linear_combination (K * ‖theta_function_kernel τ z fun j => n.1 j + a j‖ * ‖theta_function_kernel τ z' fun j => n.2 j + a' j‖) * e

theorem theta_series_summable_theta_series_transformations (hτ : symmetric_positive_definite_complex_matrix τ) (P : MvPolynomial (Fin g) ℂ) (a a' : Fin g → ℝ) (z z' : Fin g → ℂ) :
    Summable fun n : (Fin g → ℤ) × (Fin g → ℤ) =>
      eval (fun j => ((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ)) P *
        theta_function_kernel τ z (fun j => n.1 j + a j) * theta_function_kernel τ z' (fun j => n.2 j + a' j) :=
  Summable.of_norm ((theta_series_abs_summable_theta_series_transformations hτ P a a' z z' 0).congr fun n => by simp [norm_mul])

theorem theta_series_additive (hτ : symmetric_positive_definite_complex_matrix τ) (a a' : Fin g → ℝ) (b b' : Fin g → ℂ) (P Q : MvPolynomial (Fin g) ℂ)
    (z : Fin g → ℂ) : generalized_theta_series_theta_series_transformations τ a a' b b' (P + Q) z = generalized_theta_series_theta_series_transformations τ a a' b b' P z + generalized_theta_series_theta_series_transformations τ a a' b b' Q z := by
  rw [generalized_theta_series_theta_series_transformations, generalized_theta_series_theta_series_transformations, generalized_theta_series_theta_series_transformations, ← (theta_series_summable_theta_series_transformations hτ P a a' _ _).tsum_add
    (theta_series_summable_theta_series_transformations hτ Q a a' _ _)]
  exact tsum_congr fun n => by rw [eval_add]; ring

theorem theta_series_constant_homogeneous (a a' : Fin g → ℝ) (b b' : Fin g → ℂ) (x : ℂ) (z : Fin g → ℂ) :
    generalized_theta_series_theta_series_transformations τ a a' b b' (C x) z = x * generalized_theta_series_theta_series_transformations τ a a' b b' 1 z := by
  rw [generalized_theta_series_theta_series_transformations, generalized_theta_series_theta_series_transformations, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [eval_C, map_one]; ring

theorem theta_series_one_factorization (hτ : symmetric_positive_definite_complex_matrix τ) (a a' : Fin g → ℝ) (b b' : Fin g → ℂ) (z : Fin g → ℂ) :
    generalized_theta_series_theta_series_transformations τ a a' b b' 1 z = shifted_lattice_sum 0 τ a (z + b) * shifted_lattice_sum 0 τ a' (I • z + b') := by
  rw [shifted_lattice_sum, shifted_lattice_sum, tsum_mul_tsum_of_summable_norm (summable_product_norm_unit_shift 0 hτ a _)
    (summable_product_norm_unit_shift 0 hτ a' _), generalized_theta_series_theta_series_transformations]
  exact tsum_congr fun n => by simp [multiset_product_of_reals]

theorem theta_series_directional_derivative (hτ : symmetric_positive_definite_complex_matrix τ) (a a' : Fin g → ℝ) (b b' : Fin g → ℂ) (P : MvPolynomial (Fin g) ℂ)
    (z v : Fin g → ℂ) : HasDerivAt (fun t : ℂ => generalized_theta_series_theta_series_transformations τ a a' b b' P (z + t • v))
      (2 * Real.pi * I * generalized_theta_series_theta_series_transformations τ a a' b b' (P * ∑ j, C (v j) * X j) z) 0 := by
  let w : (Fin g → ℤ) × (Fin g → ℤ) → Fin g → ℂ := fun n j => ((n.1 j + a j : ℝ) : ℂ) + I * ((n.2 j + a' j : ℝ) : ℂ)
  let A : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun n => eval (w n) P * theta_function_kernel τ (z + b) (fun j => n.1 j + a j) *
    theta_function_kernel τ (I • z + b') (fun j => n.2 j + a' j)
  let c : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun n => 2 * Real.pi * I * ∑ j, v j * w n j
  have hf : (fun t : ℂ => generalized_theta_series_theta_series_transformations τ a a' b b' P (z + t • v)) = fun t => ∑' n, A n * exp (c n * t) := by
    funext t
    refine tsum_congr fun n => ?_
    have e1 : z + t • v + b = (z + b) + t • v := by abel
    have e2 : I • (z + t • v) + b' = (I • z + b') + t • (I • v) := by rw [smul_add, smul_comm]; abel
    have phi_preserves_sum_condition : c n * t = 2 * Real.pi * I * ((fun j => (((n.1 j : ℝ) + a j : ℝ) : ℂ)) ⬝ᵥ v) * t +
        2 * Real.pi * I * ((fun j => (((n.2 j : ℝ) + a' j : ℝ) : ℂ)) ⬝ᵥ (I • v)) * t := by
      simp only [c, w, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2, gauss_sum_shift_linear, gauss_sum_shift_linear, phi_preserves_sum_condition, exp_add]
    simp only [A]
    ring
  have hw (n : (Fin g → ℤ) × (Fin g → ℤ)) : ‖c n‖ ≤
      2 * Real.pi * ‖v‖ * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|) := by
    have h1 : ‖∑ j, v j * w n j‖ ≤ ‖v‖ * (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      refine mul_le_mul (norm_le_pi_norm v j) ((norm_add_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
        (norm_nonneg _)
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
    have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_two, mul_one]
    simp only [c]
    rw [norm_mul, h2, mul_assoc (2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hu : Summable fun n => ‖A n‖ * ‖c n‖ * Real.exp ((‖(0 : ℂ)‖ + 1) * ‖c n‖) := by
    refine (theta_series_abs_summable_theta_series_transformations hτ P a a' (z + b) (I • z + b') (2 * (2 * Real.pi * ‖v‖))).of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le) fun n => ?_
    have k : ‖c n‖ * Real.exp ((‖(0 : ℂ)‖ + 1) * ‖c n‖) ≤ Real.exp (2 * (2 * Real.pi * ‖v‖) *
        (∑ j, |(n.1 j : ℝ) + a j| + ∑ j, |(n.2 j : ℝ) + a' j|)) := by
      rw [norm_zero, zero_add, one_mul]
      calc ‖c n‖ * Real.exp ‖c n‖ ≤ Real.exp ‖c n‖ * Real.exp ‖c n‖ := by
            gcongr
            linarith [Real.add_one_le_exp ‖c n‖]
        _ = Real.exp (2 * ‖c n‖) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have := hw n
          nlinarith
    simp only [A, norm_mul]
    calc _ = ‖eval (w n) P‖ * ‖theta_function_kernel τ (z + b) fun j => (n.1 j : ℝ) + a j‖ *
          ‖theta_function_kernel τ (I • z + b') fun j => (n.2 j : ℝ) + a' j‖ *
            (‖c n‖ * Real.exp ((‖(0 : ℂ)‖ + 1) * ‖c n‖)) := by ring
      _ ≤ _ := by gcongr
  have h0 : Summable fun n => A n * exp (c n * 0) := by
    simp only [mul_zero, exp_zero, mul_one]
    exact theta_series_summable_theta_series_transformations hτ P a a' (z + b) (I • z + b')
  rw [hf]
  refine (dirichlet_series_termwise_derivative A c 0 one_pos hu h0).congr_deriv ?_
  rw [generalized_theta_series_theta_series_transformations, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [A, c, mul_zero, exp_zero, mul_one, eval_mul, map_sum, eval_C, eval_X, w]
  ring

theorem theta_series_linear_change_of_variables (hτ : symmetric_positive_definite_complex_matrix τ) (hτ' : symmetric_positive_definite_complex_matrix τ') {a a' p p' : Fin g → ℝ} {b b' q q' : Fin g → ℂ}
    (A : Matrix (Fin g) (Fin g) ℂ) (K : ℂ)
    (h : ∀ z, generalized_theta_series_theta_series_transformations τ a a' b b' 1 z = K * generalized_theta_series_theta_series_transformations τ' p p' q q' 1 (A *ᵥ z)) (P : MvPolynomial (Fin g) ℂ)
    (z : Fin g → ℂ) : generalized_theta_series_theta_series_transformations τ a a' b b' P z =
      K * generalized_theta_series_theta_series_transformations τ' p p' q q' (aeval (fun j => ∑ i, X i * C (A i j)) P) (A *ᵥ z) := by
  induction P using MvPolynomial.induction_on generalizing z with
  | C x =>
    rw [theta_series_constant_homogeneous, h, aeval_C, MvPolynomial.algebraMap_eq, theta_series_constant_homogeneous]
    ring
  | add P Q hP hQ => rw [map_add, theta_series_additive hτ, theta_series_additive hτ', hP, hQ]; ring
  | mul_X P j hP =>
    have h1 := theta_series_directional_derivative hτ a a' b b' P z (Pi.single j 1)
    have h2 := (theta_series_directional_derivative hτ' p p' q q' (aeval (fun j => ∑ i, X i * C (A i j)) P) (A *ᵥ z)
      (A *ᵥ Pi.single j 1)).const_mul K
    have e : (fun t : ℂ => generalized_theta_series_theta_series_transformations τ a a' b b' P (z + t • Pi.single j 1)) = fun t =>
        K * generalized_theta_series_theta_series_transformations τ' p p' q q' (aeval (fun j => ∑ i, X i * C (A i j)) P) (A *ᵥ z + t • (A *ᵥ Pi.single j 1)) := by
      funext t
      rw [hP, mulVec_add, mulVec_smul]
    rw [e] at h1
    have h3 := h1.unique h2
    have nat_index_eq : (∑ i, C ((Pi.single j (1 : ℂ) : Fin g → ℂ) i) * X i : MvPolynomial (Fin g) ℂ) = X j := by
      simp [Pi.single_apply]
    have pair_two_eq_add : aeval (fun j => ∑ i, X i * C (A i j)) P * ∑ i, C ((A *ᵥ Pi.single j 1) i) * X i =
        aeval (fun j => ∑ i, X i * C (A i j)) (P * X j) := by
      rw [map_mul, aeval_X]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_single_one, col_apply, mul_comm]
    rw [nat_index_eq, pair_two_eq_add] at h3
    have h4 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    apply mul_left_cancel₀ h4
    rw [h3]
    ring

theorem equals_theta_series (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M)
    (P : MvPolynomial (Fin g) ℂ) : shifted_eval_sum τ c P =
      generalized_theta_series_theta_series_transformations τ (coeff_to_real_normalized c.1) (coeff_to_real_normalized c.2) (lattice_shift_vector_theta_series_transformations c.1) (lattice_shift_vector_theta_series_transformations c.2) P 0 := by
  simp only [shifted_eval_sum, generalized_theta_series_theta_series_transformations, zero_add, smul_zero]
  rfl

theorem equals_theta_constant (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) :
    rational_point_lattice_term 0 M τ z c = shifted_lattice_sum 0 τ (coeff_to_real_normalized c) (z + lattice_shift_vector_theta_series_transformations c) := rfl

theorem linear_change_of_variables_theta_series_transformations (hτ : symmetric_positive_definite_complex_matrix τ) (hτ' : symmetric_positive_definite_complex_matrix τ') (c c' : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M)
    (A : Matrix (Fin g) (Fin g) ℂ) (K : ℂ) (h : ∀ z, rational_point_lattice_term 0 M τ z c.1 * rational_point_lattice_term 0 M τ (I • z) c.2 =
      K * (rational_point_lattice_term 0 M τ' (A *ᵥ z) c'.1 * rational_point_lattice_term 0 M τ' (I • (A *ᵥ z)) c'.2))
    (P : MvPolynomial (Fin g) ℂ) : shifted_eval_sum τ c P = K * shifted_eval_sum τ' c' (aeval (fun j => ∑ i, X i * C (A i j)) P) := by
  rw [equals_theta_series, equals_theta_series, theta_series_linear_change_of_variables hτ hτ' A K (fun z => ?_) P 0, mulVec_zero]
  rw [theta_series_one_factorization hτ, theta_series_one_factorization hτ', ← equals_theta_constant, ← equals_theta_constant, ← equals_theta_constant,
    ← equals_theta_constant]
  exact h z

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.theta_series_transformations
