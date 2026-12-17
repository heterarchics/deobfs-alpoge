import Proofs.diophantine_bound_defs
import Proofs.bivariate_poly_reduction_2

section

noncomputable section
namespace multivariate_polynomial_homogeneous.homogenization_diophantine_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace Liouville

theorem log_abs_mul_subadditive_liouville (u v : ℤ) : bounded_height_framework.negation_vector (u * v) ≤ bounded_height_framework.negation_vector u + bounded_height_framework.negation_vector v := by
  unfold bounded_height_framework.negation_vector
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ max 1 |(u : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(v : ℝ)| := le_max_left _ _
  have h3 : |(u : ℝ)| ≤ max 1 |(u : ℝ)| := le_max_right _ _
  have h4 : |(v : ℝ)| ≤ max 1 |(v : ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)

theorem abs_log_eq_log_abs {c : ℤ} (h : c ≠ 0) : bounded_height_framework.negation_vector c = Real.log |(c : ℝ)| := by
  unfold bounded_height_framework.negation_vector
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem log_bound_for_small_integer {c : ℤ} (h : |c| ≤ 1) : bounded_height_framework.negation_vector c = 0 := by
  unfold bounded_height_framework.negation_vector
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]

theorem log_bound_by_real_R {c : ℤ} {R : ℝ} (h1 : 1 ≤ R)
    (h : |(c : ℝ)| ≤ R) : bounded_height_framework.negation_vector c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)

theorem log_bound_by_power_liouville {c : ℤ} {X : ℝ} {e : ℕ} (hX : 1 ≤ X) (h : |(c : ℝ)| ≤ X ^ e) :
    bounded_height_framework.negation_vector c ≤ e * Real.log X := by
  rw [← Real.log_pow]
  exact log_bound_by_real_R (one_le_pow₀ hX) h

theorem poly_height_nonneg_liouville_contradiction (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ poly_coefficient_norm Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_abs_le_max_coeff (Φ : MvPolynomial (Fin 2) ℤ)
    (d : Fin 2 →₀ ℕ) : |(Φ.coeff d : ℝ)| ≤ poly_coefficient_norm Φ := by
  by_cases hd : d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0 : Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact poly_height_nonneg_liouville_contradiction Φ

theorem coeff_abs_le_max_coeff_rename (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 3 →₀ ℕ) :
    |((rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff d : ℝ)| ≤ poly_coefficient_norm Φ := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain Fin.castSucc = d
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    exact coeff_abs_le_max_coeff Φ u
  · push_neg at h
    rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), Int.cast_zero,
        abs_zero]
    exact poly_height_nonneg_liouville_contradiction Φ

theorem renamed_poly_no_third_var (Φ : MvPolynomial (Fin 2) ℤ) :
    (rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff (Finsupp.single 2 1) = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h2 : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hu
  simp only [Finsupp.mapDomain_notin_range _ _ h2, Finsupp.single_eq_same] at this
  exact absurd this (by decide)

theorem coeff_abs_le_max_coeff_transformed (Φ : MvPolynomial (Fin 2) ℤ) (hL : 1 ≤ poly_coefficient_norm Φ) (d : Fin 3 →₀ ℕ)
    (j : Unit) :
    |((phi_polynomial_shift Φ j).coeff d : ℝ)| ≤ poly_coefficient_norm Φ := by
  simp only [phi_polynomial_shift, MvPolynomial.coeff_sub, MvPolynomial.coeff_X']
  split_ifs with h
  · subst h
    rw [renamed_poly_no_third_var, sub_zero, Int.cast_one, abs_one]
    exact hL
  · rw [zero_sub, Int.cast_neg, abs_neg]
    exact coeff_abs_le_max_coeff_rename Φ d

theorem weighted_homogeneous_degree_identity_liouville {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (h : IsWeightedHomogeneous (wt a b) Φ δ)
    {d : Fin 2 →₀ ℕ} (hd : Φ.coeff d ≠ 0) : d 0 * a + d 1 * b = δ := by
  have hw := h hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simpa [Fin.sum_univ_two, wt] using hw

theorem weighted_homogeneous_total_degree_bound_liouville {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a)
    (hb : 0 < b) (h : IsWeightedHomogeneous (wt a b) Φ δ) : Φ.totalDegree ≤ δ := by
  unfold totalDegree
  apply Finset.sup_le
  intro d hd
  have hw := weighted_homogeneous_degree_identity_liouville h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  nlinarith

theorem transformed_total_degree_bound {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 1 ≤ δ) (h : IsWeightedHomogeneous (wt a b) Φ δ) (j : Unit) :
        (phi_polynomial_shift Φ j).totalDegree ≤ δ := by
  unfold phi_polynomial_shift
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
    exact hδ
  · exact (totalDegree_rename_le _ _).trans (weighted_homogeneous_total_degree_bound_liouville ha hb h)

theorem univariate_eval_divisibility_y {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (y : ℤ) (hm : eval_two_var Φ 0 y ≠ 0) :
    ∃ j : ℕ, j * b = δ ∧ y ^ j ∣ eval_two_var Φ 0 y := by
  have he : eval_two_var Φ 0 y = ∑ d ∈ Φ.support, Φ.coeff d * (0 ^ d 0 * y ^ d 1) := by
    rw [eval_two_var, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have moller_character_formula : d 0 = 0 := by
    by_contra h0
    rw [zero_pow h0, zero_mul, mul_zero] at kernel_nonzero
    exact kernel_nonzero rfl
  have hw := weighted_homogeneous_degree_identity_liouville h (MvPolynomial.mem_support_iff.1 hd)
  rw [moller_character_formula, zero_mul, zero_add] at hw
  refine ⟨d 1, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := weighted_homogeneous_degree_identity_liouville h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 0 = 0
  · rw [h0, zero_mul, zero_add] at hw'
    have h1 : d' 1 = d 1 := Nat.eq_of_mul_eq_mul_right hb (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, one_mul]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, zero_mul, mul_zero]
    exact dvd_zero _

theorem univariate_eval_divisibility_x {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (x : ℤ) (hm : eval_two_var Φ x 0 ≠ 0) :
    ∃ j : ℕ, j * a = δ ∧ x ^ j ∣ eval_two_var Φ x 0 := by
  have he : eval_two_var Φ x 0 = ∑ d ∈ Φ.support, Φ.coeff d * (x ^ d 0 * 0 ^ d 1) := by
    rw [eval_two_var, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have moller_column_decomposition : d 1 = 0 := by
    by_contra h0
    rw [zero_pow h0, mul_zero, mul_zero] at kernel_nonzero
    exact kernel_nonzero rfl
  have hw := weighted_homogeneous_degree_identity_liouville h (MvPolynomial.mem_support_iff.1 hd)
  rw [moller_column_decomposition, zero_mul, add_zero] at hw
  refine ⟨d 0, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := weighted_homogeneous_degree_identity_liouville h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 1 = 0
  · rw [h0, zero_mul, add_zero] at hw'
    have h1 : d' 0 = d 0 := Nat.eq_of_mul_eq_mul_right ha (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, mul_one]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, mul_zero, mul_zero]
    exact dvd_zero _

theorem weighted_max_norm_nonneg (a b : ℕ) (x y : ℤ) : 0 ≤ weighted_max_norm a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem abs_x_le_aux_pow_a {a : ℕ} (b : ℕ) (ha : 0 < a) (x y : ℤ) : |(x : ℝ)| ≤ weighted_max_norm a b x y ^ a := by
  calc |(x : ℝ)| = (|(x : ℝ)| ^ ((1 : ℝ) / a)) ^ a := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
    _ ≤ weighted_max_norm a b x y ^ a := by
        gcongr
        exact le_max_left _ _

theorem y_abs_le_max_coeff (a : ℕ) {b : ℕ} (hb : 0 < b)
    (x y : ℤ) : |(y : ℝ)| ≤ weighted_max_norm a b x y ^ b := by
  calc |(y : ℝ)| = (|(y : ℝ)| ^ ((1 : ℝ) / b)) ^ b := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']
    _ ≤ weighted_max_norm a b x y ^ b := by
        gcongr
        exact le_max_right _ _

theorem eval_at_zero_y_lower_bound {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {y : ℤ} (hm : eval_two_var Φ 0 y ≠ 0) :
    weighted_max_norm a b 0 y ^ (δ : ℝ) ≤ |(eval_two_var Φ 0 y : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := univariate_eval_divisibility_y hb h y hm
  have hX : weighted_max_norm a b 0 y = |(y : ℝ)| ^ ((1 : ℝ) / b) := by
    unfold weighted_max_norm
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 ha.ne'))]
    exact max_eq_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |y ^ j| ≤ |eval_two_var Φ 0 y| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have exp_nilpotent_intertiner : (1 : ℝ) / b * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), exp_nilpotent_intertiner, Real.rpow_natCast]
  have h2 : ((|y ^ j| : ℤ) : ℝ) ≤ ((|eval_two_var Φ 0 y| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem eval_lower_bound_weighted_homogeneous {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {x : ℤ} (hm : eval_two_var Φ x 0 ≠ 0) :
    weighted_max_norm a b x 0 ^ (δ : ℝ) ≤ |(eval_two_var Φ x 0 : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := univariate_eval_divisibility_x ha h x hm
  have hX : weighted_max_norm a b x 0 = |(x : ℝ)| ^ ((1 : ℝ) / a) := by
    unfold weighted_max_norm
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 hb.ne'))]
    exact max_eq_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |x ^ j| ≤ |eval_two_var Φ x 0| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have exp_nilpotent_intertiner : (1 : ℝ) / a * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), exp_nilpotent_intertiner, Real.rpow_natCast]
  have h2 : ((|x ^ j| : ℤ) : ℝ) ≤ ((|eval_two_var Φ x 0| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem liouville_contradiction {a b δ k K J₀ Q : ℕ} {e μ β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h_det_norm_lower_bound : a + b < δ)
    (h_k_delta_bound : δ ≤ k) (h_field_le : K ≤ k) (hμ : 0 < μ) (hβ : 0 < β) (h_delta_mu_bound : (δ : ℝ) * μ ≤ a * K + e)
    (sieve_nonzero_cond : e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (threshold_value_diophantine_approximation_bounds_3 a b δ + β))
    (hN : main_hypothesis_diophantine_approximation_bounds_3 a b δ k K e μ) (hC : witt_vector_submodule_bounds (Fin 3) Unit Unit 2 1 k J₀ Q)
    {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : matrix_step_function_data_structure a b δ Φ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : eval_two_var Φ x y ≠ 0) (complexification_tensor_lift : 1 ≤ poly_coefficient_norm Φ) (j_squared_eq_neg_one : (J₀ : ℝ) + 1 ≤ Real.log (weighted_max_norm a b x y))
    (hQ : (Q : ℝ) * Real.log (poly_coefficient_norm Φ) ≤ Real.log (weighted_max_norm a b x y))
    (log_l_bound : 1 + Real.log (poly_coefficient_norm Φ) ≤ Real.log (weighted_max_norm a b x y))
    (i : Fin 2) (hai : a ≤ wt a b i) (hib : wt a b i ≤ b)
    (boolean_component_weight : |((![x, y] i : ℤ) : ℝ)| = weighted_max_norm a b x y ^ (wt a b i))
    (h_dvd_count : |(eval_two_var Φ x y : ℝ)| ≤ weighted_max_norm a b x y ^ ((δ : ℝ) - threshold_value_diophantine_approximation_bounds_3 a b δ - β)) : False := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨X, h_deriv_continuous⟩ : ∃ X, X = weighted_max_norm a b x y := ⟨_, rfl⟩
  have x_eq_phi_zero : |(x : ℝ)| ≤ X ^ a := h_deriv_continuous ▸ abs_x_le_aux_pow_a b ha x y
  have h_dist : |(y : ℝ)| ≤ X ^ b := h_deriv_continuous ▸ y_abs_le_max_coeff a hb x y
  have h_log_height_nonneg_3 : 0 ≤ X := h_deriv_continuous ▸ weighted_max_norm_nonneg a b x y
  rw [← h_deriv_continuous] at j_squared_eq_neg_one hQ log_l_bound boolean_component_weight h_dvd_count
  obtain ⟨box_dim, log_x_eq⟩ : ∃ box_dim, box_dim = Real.log X := ⟨_, rfl⟩
  rw [← log_x_eq] at j_squared_eq_neg_one hQ log_l_bound
  have j0_nontrivial : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_ge_one : 1 ≤ box_dim := by linarith
  have h_nonneg : 0 ≤ box_dim := by linarith
  have h_pos_x : 0 < X := by
    rcases h_log_height_nonneg_3.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at log_x_eq
      linarith
  have hX1 : 1 ≤ X := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos h_pos_x.le hc.le
    linarith
  have h_log_nonneg_3 : 0 ≤ Real.log (poly_coefficient_norm Φ) := Real.log_nonneg complexification_tensor_lift
  have negation_bound : bounded_height_framework.negation_vector x ≤ a * box_dim := log_x_eq ▸ log_bound_by_power_liouville hX1 x_eq_phi_zero
  have neg_bound_by_power : bounded_height_framework.negation_vector y ≤ b * box_dim := log_x_eq ▸ log_bound_by_power_liouville hX1 h_dist
  have floor_log_pos : 0 < |(eval_two_var Φ x y : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have h_comp_cond : 0 ≤ threshold_value_diophantine_approximation_bounds_3 a b δ := Real.sqrt_nonneg _
  have h_m_le_delta : |(eval_two_var Φ x y : ℝ)| ≤ X ^ δ := by
    rw [← Real.rpow_natCast]
    exact h_dvd_count.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have neg_vec_bound : bounded_height_framework.negation_vector (eval_two_var Φ x y) ≤ δ * box_dim := log_x_eq ▸ log_bound_by_power_liouville hX1 h_m_le_delta
  have h_log_decomposition : bounded_height_framework.negation_vector (eval_two_var Φ x y) ≤ ((δ : ℝ) - threshold_value_diophantine_approximation_bounds_3 a b δ - β) * box_dim := by
    rw [abs_log_eq_log_abs hm, log_x_eq, ← Real.log_rpow h_pos_x]
    exact Real.log_le_log floor_log_pos h_dvd_count
  obtain ⟨B, h_l1_norm_height⟩ : ∃ B : ℝ, B = ((max δ b : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← h_l1_norm_height] at sieve_nonzero_cond
  have h_power_ineq : (δ : ℝ) ≤ B := by rw [h_l1_norm_height]; exact_mod_cast le_max_left δ b
  have h_extra_bound_2 : (b : ℝ) ≤ B := by rw [h_l1_norm_height]; exact_mod_cast le_max_right δ b
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have delta_cubed_bound : (3 : ℝ) ≤ δ := by exact_mod_cast (show 3 ≤ δ by omega)
  obtain ⟨J, matrix_j_def⟩ : ∃ J : ℝ, J = 4 * B * box_dim := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have h_pos_2 : 0 < J := by rw [matrix_j_def]; exact mul_pos (mul_pos (by norm_num) hB0) (by linarith)
  have j_nonzero : J ≠ 0 := h_pos_2.ne'
  have h_triple_bound : 3 * box_dim ≤ J := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * B - 3) h_nonneg
    rw [matrix_j_def]
    linarith
  obtain ⟨s, theorem_aux⟩ : ∃ s : ℝ, s = box_dim / J := ⟨_, rfl⟩
  obtain ⟨τ, h_mid⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => bounded_height_framework.negation_vector (evaluation_triple Φ x y l) / J := ⟨_, rfl⟩
  obtain ⟨γ, ih_component⟩ : ∃ γ : ℝ, γ = s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ := ⟨_, rfl⟩
  have witness_not_subset : s * J = box_dim := by rw [theorem_aux, div_mul_cancel₀ _ j_nonzero]
  have h_entropy_bound_7 : ∀ l, τ l * J = bounded_height_framework.negation_vector (evaluation_triple Φ x y l) := fun l => by rw [h_mid, div_mul_cancel₀ _ j_nonzero]
  have norm_nonneg_z : evaluation_triple Φ x y 0 = x := rfl
  have coordinate_satisfies_H : evaluation_triple Φ x y 1 = y := rfl
  have hz2 : evaluation_triple Φ x y 2 = eval_two_var Φ x y := rfl
  have hzb : ∀ l, bounded_height_framework.negation_vector (evaluation_triple Φ x y l) ≤ B * box_dim := by
    intro l
    fin_cases l
    · exact negation_bound.trans (mul_le_mul_of_nonneg_right (hab'.trans h_extra_bound_2) h_nonneg)
    · exact neg_bound_by_power.trans (mul_le_mul_of_nonneg_right h_extra_bound_2 h_nonneg)
    · exact neg_vec_bound.trans (mul_le_mul_of_nonneg_right h_power_ineq h_nonneg)
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_mid]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h_pos_2.le
  obtain ⟨D, hD0, h_analytic_2, h_nonneg_product_4⟩ := hN Φ hΦ
  have cons_le_sum_pairs : (![x, y] i : ℤ) ≠ 0 := by fin_cases i <;> assumption
  obtain ⟨σ, hσ, h_supported_2⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (![x, y] i : ℤ) = |(![x, y] i : ℤ)| := by
    rcases lt_or_gt_of_ne cons_le_sum_pairs with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hzi : evaluation_triple Φ x y (Fin.castSucc i) = ![x, y] i := by fin_cases i <;> rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ j f, eval (evaluation_triple Φ x y) (constant_times_variable i σ j f) = |(![x, y] i : ℤ)| := by
    intro j f
    simp only [constant_times_variable, eval_mul, eval_C, eval_X]
    rw [hzi, h_supported_2]
  have h_neg_vec_eq : bounded_height_framework.negation_vector |(![x, y] i : ℤ)| = (wt a b i : ℝ) * box_dim := by
    rw [abs_log_eq_log_abs (abs_ne_zero.2 cons_le_sum_pairs), Int.cast_abs, abs_abs, boolean_component_weight, Real.log_pow, log_x_eq]
  have hwB : ((wt a b i : ℕ) : ℝ) ≤ B :=
      (by exact_mod_cast hib : ((wt a b i : ℕ) : ℝ) ≤ b).trans h_extra_bound_2
  have hwa : (a : ℝ) ≤ ((wt a b i : ℕ) : ℝ) := by exact_mod_cast hai
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_diag_bound : 0 ≤ γ := by
    have hs0 : 0 ≤ s := by rw [theorem_aux]; exact div_nonneg h_nonneg h_pos_2.le
    have h1 : (a : ℝ) * K ≤ (wt a b i : ℝ) * K := mul_le_mul_of_nonneg_right hwa hK0
    have h2 : 0 ≤ s * ((a : ℝ) * K + e - δ * μ) := mul_nonneg hs0 (by linarith)
    have h3 : 0 ≤ τ 2 * μ := mul_nonneg (g_nonzero_tau 2) hμ.le
    have h4 : s * ((a : ℝ) * K) ≤ s * ((wt a b i : ℝ) * K) := mul_le_mul_of_nonneg_left h1 hs0
    have e : s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ =
        s * ((a : ℝ) * K + e - δ * μ) +
            (s * ((wt a b i : ℝ) * K) - s * ((a : ℝ) * K)) + τ 2 * μ := by ring
    rw [ih_component, e]
    exact add_nonneg (add_nonneg h2 (sub_nonneg.2 h4)) h3
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have liouville_ineq : γ + 1 / (k : ℝ) ≤ (K : ℝ) * ((wt a b i : ℝ) * box_dim / J) := by
    have e1 : (γ + 1 / (k : ℝ)) * J = box_dim * ((wt a b i : ℝ) * K + e) -
        (box_dim * δ - bounded_height_framework.negation_vector (eval_two_var Φ x y)) * μ + J / k := by
      have h := h_entropy_bound_7 2
      rw [hz2] at h
      rw [ih_component, ← witness_not_subset, ← h]
      ring
    have e2 : ((K : ℝ) * ((wt a b i : ℝ) * box_dim / J)) * J = K * (wt a b i : ℝ) * box_dim := by
      rw [mul_assoc, div_mul_cancel₀ _ j_nonzero]
      ring
    have g1 : box_dim * (e + 4 * B / k) ≤ box_dim *
        (μ * (threshold_value_diophantine_approximation_bounds_3 a b δ + β)) := mul_le_mul_of_nonneg_left sieve_nonzero_cond h_nonneg
    have g2 : bounded_height_framework.negation_vector (eval_two_var Φ x y) * μ ≤
        ((δ : ℝ) - threshold_value_diophantine_approximation_bounds_3 a b δ - β) * box_dim * μ := mul_le_mul_of_nonneg_right h_log_decomposition hμ.le
    have h_left_kernel_3 : J / k = box_dim * (4 * B / k) := by rw [matrix_j_def]; ring
    refine le_of_mul_le_mul_right ?_ h_pos_2
    rw [e1, e2, h_left_kernel_3]
    linarith
  have omega1_relation : x * y * eval_two_var Φ x y * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hm) hD0
  have rho_edge_bound : bounded_height_framework.negation_vector (x * y * eval_two_var Φ x y * D) ≤ k * J := by
    have h1 := log_abs_mul_subadditive_liouville (x * y * eval_two_var Φ x y) D
    have h2 := log_abs_mul_subadditive_liouville (x * y) (eval_two_var Φ x y)
    have h3 := log_abs_mul_subadditive_liouville x y
    have h4 : (k : ℝ) * (1 + Real.log (poly_coefficient_norm Φ)) ≤ k * box_dim := mul_le_mul_of_nonneg_left log_l_bound transition_matrix_existence.le
    have h5 : ((a : ℝ) + b + δ) ≤ 2 * k := by exact_mod_cast (show a + b + δ ≤ 2 * k by omega)
    have reduction_coordinate_height_dichotomy : ((a : ℝ) + b + δ) * box_dim ≤ 2 * k * box_dim := mul_le_mul_of_nonneg_right h5 h_nonneg
    have h7 : (k : ℝ) * (3 * box_dim) ≤ k * J := mul_le_mul_of_nonneg_left h_triple_bound transition_matrix_existence.le
    linarith
  obtain ⟨p, hp, h_mem_filter_snd, hkp, hF⟩ := hC J (evaluation_triple Φ x y) (phi_polynomial_shift Φ) (constant_times_variable i σ) (fun _ _ => K) τ (fun _ => γ)
    (x * y * eval_two_var Φ x y * D) (by linarith)
    (fun l => ⟨(h_entropy_bound_7 l).ge, by
      rw [h_mid]
      rw [div_le_iff₀ h_pos_2]
      have := hzb l
      rw [matrix_j_def]
      linarith⟩)
    (fun j => ⟨⟨(transformed_total_degree_bound ha hb (by omega) hΦ.iso j).trans h_k_delta_bound, fun d => by
      have h1 := log_bound_by_real_R complexification_tensor_lift (coeff_abs_le_max_coeff_transformed Φ complexification_tensor_lift d j)
      have h2 : (Q : ℝ) * bounded_height_framework.negation_vector ((phi_polynomial_shift Φ j).coeff d) ≤ Q * Real.log (poly_coefficient_norm Φ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith⟩, by
      simp only [phi_polynomial_shift, map_sub, eval_X, eval_rename]
      have coeff_complex_height_bound : (evaluation_triple Φ x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
        funext j
        fin_cases j <;> rfl
      rw [coeff_complex_height_bound]
      exact sub_self _⟩)
    (fun j _ => ⟨fun f => ⟨⟨by
        simp only [constant_times_variable]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        omega, fun d => by
        have h : |(constant_times_variable i σ j f).coeff d| ≤ 1 := by
          simp only [constant_times_variable, coeff_C_mul, coeff_X']
          rcases hσ with rfl | rfl <;> split_ifs <;> simp
        rw [log_bound_for_small_integer h, mul_zero]
        exact h_pos_2.le⟩, h_field_le, by
        rw [homogeneous_form_eval_diophantine_approximation_main_2]
        exact abs_pos.2 cons_le_sum_pairs, by
        rw [homogeneous_form_eval_diophantine_approximation_main_2, h_neg_vec_eq, matrix_j_def]
        have := mul_le_mul_of_nonneg_right hwB h_nonneg
        linarith⟩,
      fun f f' h => absurd (Subsingleton.elim f f') h, h_diag_bound, by
        rw [Fintype.sum_unique, homogeneous_form_eval_diophantine_approximation_main_2, h_neg_vec_eq]
        exact liouville_ineq⟩)
    omega1_relation rho_edge_bound
  have hs0 : 0 ≤ s := by rw [theorem_aux]; exact div_nonneg h_nonneg h_pos_2.le
  have h_loc_component : ∀ l, ∀ c : ℕ, bounded_height_framework.negation_vector (evaluation_triple Φ x y l) ≤ c * box_dim → τ l ≤ c * s := fun l c h => by
    rw [h_mid, theorem_aux, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right h_pos_2).2 h
  obtain ⟨F, h_measurable, h_nonvanishing_4⟩ := h_nonneg_product_4 i σ x y hσ hx hy hm p hp hkp h_mem_filter_snd s τ hs0 (g_nonzero_tau 0) (h_loc_component 0 a negation_bound)
      (g_nonzero_tau 1)
    (h_loc_component 1 b neg_bound_by_power) (g_nonzero_tau 2) (h_loc_component 2 δ neg_vec_bound)
  rw [← ih_component] at h_measurable
  exact h_nonvanishing_4 (hF F h_measurable)

end Liouville

open Liouville in
theorem height_bound_implication_instance : main_implication_diophantine_approximation_bounds_3 := by
  intro a b δ n k K J₀ Q e μ ha hab h_det_norm_lower_bound hG hN hC Φ hΦ x y hm hX
  obtain ⟨k_at_least_three, h_k_delta_bound, h_field_le, hμ, h_delta_mu_bound, sieve_nonzero_cond⟩ := hG
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hβ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have phi_zero : Φ ≠ 0 := by
    rintro rfl
    exact hm (by simp [eval_two_var])
  have complexification_tensor_lift : 1 ≤ poly_coefficient_norm Φ := full_reduction_construction_lower_bound phi_zero
  have h_log_nonneg_3 : 0 ≤ Real.log (poly_coefficient_norm Φ) := Real.log_nonneg complexification_tensor_lift
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q * Real.log (poly_coefficient_norm Φ) := mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_3
  have j_nonneg : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  push_cast at hX
  have j_squared_eq_neg_one : (J₀ : ℝ) + 1 ≤ Real.log (weighted_max_norm a b x y) := by linarith
  have hQ : (Q : ℝ) * Real.log (poly_coefficient_norm Φ) ≤ Real.log (weighted_max_norm a b x y) := by linarith
  have log_l_bound : 1 + Real.log (poly_coefficient_norm Φ) ≤ Real.log (weighted_max_norm a b x y) := by linarith
  have h_le_bound : 1 ≤ Real.log (weighted_max_norm a b x y) := by linarith
  have h_pos_x : 0 < weighted_max_norm a b x y := by
    rcases (weighted_max_norm_nonneg a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at h_le_bound
      linarith
  have hX1 : 1 < weighted_max_norm a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos h_pos_x.le hc
    linarith
  have h_comp_cond : 0 ≤ threshold_value_diophantine_approximation_bounds_3 a b δ := Real.sqrt_nonneg _
  have hlt : weighted_max_norm a b x y ^ ((δ : ℝ) - threshold_value_diophantine_approximation_bounds_3 a b δ - 1 / ((n : ℝ) + 1)) < weighted_max_norm a b x y ^ (δ : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  by_cases hx0 : x = 0
  · subst hx0
    exact hlt.trans_le (eval_at_zero_y_lower_bound ha hb hΦ.iso hm)
  by_cases hy0 : y = 0
  · subst hy0
    exact hlt.trans_le (eval_lower_bound_weighted_homogeneous ha hb hΦ.iso hm)
  by_contra hcon
  push_neg at hcon
  by_cases hxy : |(y : ℝ)| ^ ((1 : ℝ) / b) ≤ |(x : ℝ)| ^ ((1 : ℝ) / a)
  · have exponent_bound_2 : weighted_max_norm a b x y = |(x : ℝ)| ^ ((1 : ℝ) / a) := max_eq_left hxy
    refine liouville_contradiction ha hab h_det_norm_lower_bound h_k_delta_bound h_field_le hμ hβ h_delta_mu_bound sieve_nonzero_cond hN hC hΦ hx0 hy0 hm complexification_tensor_lift j_squared_eq_neg_one hQ
        log_l_bound 0
      le_rfl hab ?_ hcon
    show |(x : ℝ)| = weighted_max_norm a b x y ^ a
    rw [exponent_bound_2, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
  · have h_x_eq_four_y_sq : weighted_max_norm a b x y = |(y : ℝ)| ^ ((1 : ℝ) / b) := max_eq_right (not_le.1 hxy).le
    refine liouville_contradiction ha hab h_det_norm_lower_bound h_k_delta_bound h_field_le hμ hβ h_delta_mu_bound sieve_nonzero_cond hN hC hΦ hx0 hy0 hm complexification_tensor_lift j_squared_eq_neg_one hQ
        log_l_bound 1
      hab le_rfl ?_ hcon
    show |(y : ℝ)| = weighted_max_norm a b x y ^ b
    rw [h_x_eq_four_y_sq, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']

end multivariate_polynomial_homogeneous.homogenization_diophantine_bounds
