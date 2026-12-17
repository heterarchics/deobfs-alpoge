module
public import Proofs.theta_series_quadratic_forms_4

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

namespace gauss_sum_quadratic_form_theta

variable {g : ℕ}

def imaginary_quadratic_form_gauss_sum_quadratic_form_theta (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, u j * (τ j k).im * u k

theorem imaginary_quadratic_form_matrix_identity (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) :
    imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ u = star u ⬝ᵥ ((τ.map Complex.im) *ᵥ u) := by
  simp only [imaginary_quadratic_form_gauss_sum_quadratic_form_theta, dotProduct, mulVec, Matrix.map_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem imaginary_quadratic_form_scaling (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) (u : Fin g → ℝ) :
    imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ (r • u) = r ^ 2 * imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ u := by
  simp only [imaginary_quadratic_form_gauss_sum_quadratic_form_theta, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sum_squares_bound_by_norm (u : Fin g → ℝ) : ∑ j, u j ^ 2 ≤ g * ‖u‖ ^ 2 := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin g)), u j ^ 2 ≤ ‖u‖ ^ 2 := by
    intro j _
    have h1 : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
    rw [Real.norm_eq_abs] at h1
    rw [← sq_abs (u j)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∑ j, u j ^ 2 ≤ ∑ _j : Fin g, ‖u‖ ^ 2 := Finset.sum_le_sum h
    _ = g * ‖u‖ ^ 2 := by simp

theorem imaginary_quadratic_form_positive_lower_bound {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    ∃ l : ℝ, 0 < l ∧ ∀ u : Fin g → ℝ,
      l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    exact ⟨1, one_pos, fun u => by simp⟩
  have hpos : ∀ u : Fin g → ℝ, u ≠ 0 → 0 < imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ u := by
    intro u hu
    rw [imaginary_quadratic_form_matrix_identity]
    exact hτ.2.dotProduct_mulVec_pos hu
  have hcont : Continuous (imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ) := by
    unfold imaginary_quadratic_form_gauss_sum_quadratic_form_theta
    fun_prop
  have kernel_nonzero : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    simp [pi_norm_const]
  obtain ⟨u₀, h_u0_le_u, exists_orthogonal_nilpotent_element⟩ :=
    (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn kernel_nonzero hcont.continuousOn
  have h_u0_ne_zero : u₀ ≠ 0 := by
    rintro rfl
    simp at h_u0_le_u
  set m := imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ u₀ with hm
  have floor_log_pos : 0 < m := hpos u₀ h_u0_ne_zero
  have pow_g_plus_one_pos : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨m / g, div_pos floor_log_pos pow_g_plus_one_pos, fun u => ?_⟩
  change m / g * ∑ j, u j ^ 2 ≤ imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ u
  by_cases hu : u = 0
  · subst hu
    simp [imaginary_quadratic_form_gauss_sum_quadratic_form_theta]
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have boolean_component_weight : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h1 : m ≤ imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ (‖u‖⁻¹ • u) := exists_orthogonal_nilpotent_element boolean_component_weight
  have h2 : imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ u = ‖u‖ ^ 2 * imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ (‖u‖⁻¹ • u) := by
    rw [imaginary_quadratic_form_scaling, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  have h3 := sum_squares_bound_by_norm u
  rw [h2]
  calc m / g * ∑ j, u j ^ 2 ≤ m / g * (g * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (div_pos floor_log_pos pow_g_plus_one_pos).le
    _ = ‖u‖ ^ 2 * m := by field_simp
    _ ≤ ‖u‖ ^ 2 * imaginary_quadratic_form_gauss_sum_quadratic_form_theta τ (‖u‖⁻¹ • u) := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem summable_product_over_finite_index_gaussian_summability_theta_differentiability {g : ℕ} (h : Fin g → ℤ → ℝ) (h0 : ∀ j n, 0 ≤ h j n)
    (hs : ∀ j, Summable (h j)) : Summable (fun n : Fin g → ℤ => ∏ j, h j (n j)) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g ih =>
    have h_prod_bound_2 := ih (fun j => h j.succ) (fun j n => h0 _ n) (fun j => hs _)
    have H_product_rule := Summable.mul_of_nonneg (hs 0) h_prod_bound_2 (fun n => h0 0 n)
      (fun n => Finset.prod_nonneg fun j _ => h0 _ _)
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine H_product_rule.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem summable_gaussian_shifted_int {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(c * ((n : ℝ) + a) ^ 2))) := by
  have hT : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (summable_pow_mul_jacobiTheta₂_term_bound (|a| * c / Real.pi) hT 0).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  simp only [pow_zero, one_mul]
  rw [Real.exp_le_exp, Int.cast_abs]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have key : -Real.pi * (c / Real.pi * (n : ℝ) ^ 2 - 2 * (|a| * c / Real.pi) * |(n : ℝ)|) =
      -(c * ((n : ℝ) ^ 2 - 2 * |a| * |(n : ℝ)|)) := by
    field_simp
  rw [key, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by
    rw [← abs_mul]
    exact neg_abs_le _
  nlinarith [sq_nonneg a]

theorem summable_multidim_gaussian_weighted {l : ℝ} (hl : 0 < l) (α : Fin g → ℝ) :
    Summable (fun n : Fin g → ℤ => (1 + ∑ j, ((n j : ℝ) + α j) ^ 2) *
      Real.exp (-(l * ∑ j, ((n j : ℝ) + α j) ^ 2))) := by
  have hbase : Summable (fun n : Fin g → ℤ => ∏ j, Real.exp (-(l / 2 * ((n j : ℝ) + α j) ^ 2))) :=
    summable_product_over_finite_index_gaussian_summability_theta_differentiability (fun j n => Real.exp (-(l / 2 * ((n : ℝ) + α j) ^ 2)))
      (fun _ _ => (Real.exp_pos _).le) fun j => summable_gaussian_shifted_int (half_pos hl) (α j)
  refine (hbase.mul_left (1 + 2 / l)).of_nonneg_of_le (fun n => ?_) fun n => ?_
  · have : 0 ≤ ∑ j, ((n j : ℝ) + α j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  · rw [← Real.exp_sum]
    set s := ∑ j, ((n j : ℝ) + α j) ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum : ∑ j, -(l / 2 * ((n j : ℝ) + α j) ^ 2) = -(l / 2 * s) := by
      rw [hs, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [hsum]
    have e1 : Real.exp (-(l * s)) = Real.exp (-(l / 2 * s)) * Real.exp (-(l / 2 * s)) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : l / 2 * s ≤ Real.exp (l / 2 * s) := by
      have := Real.add_one_le_exp (l / 2 * s)
      linarith
    have eval_rename_sum_inr_eq_aeval_map : s * Real.exp (-(l / 2 * s)) ≤ 2 / l := by
      have hx : Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) = 1 := by
        rw [← Real.exp_add]; simp
      have : l / 2 * s * Real.exp (-(l / 2 * s)) ≤ 1 := by
        calc l / 2 * s * Real.exp (-(l / 2 * s))
            ≤ Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) :=
              mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
          _ = 1 := hx
      rw [le_div_iff₀ hl]
      nlinarith
    have bounded_rational_projection_from_linear_map : Real.exp (-(l / 2 * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ l / 2 * s := by positivity
      linarith
    rw [e1]
    have hE := Real.exp_pos (-(l / 2 * s))
    nlinarith [mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map hE.le, mul_le_mul_of_nonneg_right bounded_rational_projection_from_linear_map hE.le]

def pair_multiplicity_gauss_sum_quadratic_form_theta (p : upper_triangle_indices g) : ℤ := if p.1.1 = p.1.2 then 1 else 2

theorem symmetric_pair_sum_decomposition {R : Type*} [CommRing R] (f : Fin g → Fin g → R)
    (hf : ∀ j k, f j k = f k j) :
    ∑ p : upper_triangle_indices g, (pair_multiplicity_gauss_sum_quadratic_form_theta p : R) * f p.1.1 p.1.2 = ∑ j, ∑ k, f j k := by
  rw [← Fintype.sum_prod_type']
  have h1 : ∑ p : upper_triangle_indices g, (pair_multiplicity_gauss_sum_quadratic_form_theta p : R) * f p.1.1 p.1.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        ((if q.1 = q.2 then 1 else 2 : ℤ) : R) * f q.1 q.2 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2))
      (p := fun q => q.1 ≤ q.2) (by simp)]
    rfl
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin g × Fin g => q.1 ≤ q.2)]
  have h2 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => ¬ q.1 ≤ q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [hf]
  have h3 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        (if q.1 = q.2 then 0 else f q.1 q.2) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : q.1 = q.2
    · simp [h]
    · simp [h, lt_iff_le_and_ne]
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> push_cast <;> ring

def shifted_integer_index {M : ℕ} (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

def pair_shifted_product {M : ℕ} (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : upper_triangle_indices g → ℤ :=
  fun p => pair_multiplicity_gauss_sum_quadratic_form_theta p * shifted_integer_index c n p.1.1 * shifted_integer_index c n p.1.2

theorem pair_shifted_product_is_quadratic {M : ℕ} (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    psd_quadratic_form (pair_shifted_product c n) := by
  intro x
  have h := symmetric_pair_sum_decomposition (R := ℝ)
    (fun j k => (shifted_integer_index c n j : ℝ) * x j * ((shifted_integer_index c n k : ℝ) * x k))
    (fun j k => by ring)
  have h2 : ∑ p : upper_triangle_indices g, (pair_shifted_product c n p : ℝ) * x p.1.1 * x p.1.2 =
      (∑ j, (shifted_integer_index c n j : ℝ) * x j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [pair_shifted_product]
    push_cast
    ring
  rw [h2]
  positivity

def shifted_rational_index {M : ℕ} (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) : ℝ :=
  n j + ((c.1 j : ℕ) : ℝ) / M

theorem equals_shifted_real_cast {M : ℕ} (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    lattice_shift_frac_part c n = fun j => ((shifted_rational_index c n j : ℝ) : ℂ) := by
  funext j
  simp [lattice_shift_frac_part, shifted_rational_index]

theorem shifted_index_times_complex_relation {M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ)
    (j : Fin g) : ((shifted_integer_index c n j : ℤ) : ℂ) = M * lattice_shift_frac_part c n j := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [shifted_integer_index, lattice_shift_frac_part]
  push_cast
  field_simp

theorem gauss_sum_quadratic_form_exp {M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M)
    (n : Fin g → ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    twisted_lattice_sum (2 * M ^ 2) (pair_shifted_product c n) τ =
      exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := symmetric_pair_sum_decomposition (R := ℂ)
    (fun j k => (shifted_integer_index c n j : ℂ) * τ j k * shifted_integer_index c n k)
    (fun j k => by rw [hτ.apply j k]; ring)
  have hsum : ∑ p : upper_triangle_indices g, (pair_shifted_product c n p : ℂ) * τ p.1.1 p.1.2 =
      (M : ℂ) ^ 2 * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n) := by
    calc ∑ p : upper_triangle_indices g, (pair_shifted_product c n p : ℂ) * τ p.1.1 p.1.2
        = ∑ p : upper_triangle_indices g, (pair_multiplicity_gauss_sum_quadratic_form_theta p : ℂ) * ((shifted_integer_index c n p.1.1 : ℂ) *
            τ p.1.1 p.1.2 * shifted_integer_index c n p.1.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [pair_shifted_product]
          push_cast
          ring
      _ = ∑ j, ∑ k, (shifted_integer_index c n j : ℂ) * τ j k * shifted_integer_index c n k := h
      _ = (M : ℂ) ^ 2 * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n) := by
          simp only [shifted_index_times_complex_relation hM, dotProduct, mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring
  unfold twisted_lattice_sum
  rw [hsum]
  congr 1
  push_cast
  field_simp

def root_of_unity_phase {M : ℕ} (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

theorem root_of_unity_phase_is_algebraic {M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M)
    (n : Fin g → ℤ) : IsAlgebraic ℚ (root_of_unity_phase c n) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ((M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I *
      (lattice_shift_frac_part c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)) =
      ((∑ j, shifted_integer_index c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [dotProduct, shifted_integer_index, lattice_shift_frac_part, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have house_pow_le_pow_house : root_of_unity_phase c n ^ (M ^ 2) = 1 := by
    rw [root_of_unity_phase, ← Complex.exp_nat_mul, key, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨Polynomial.X ^ (M ^ 2) - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by positivity) 1, ?_⟩
  simp [house_pow_le_pow_house]

theorem root_of_unity_phase_unit_norm {M : ℕ} (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    ‖root_of_unity_phase c n‖ = 1 := by
  have h : (lattice_shift_frac_part c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, shifted_rational_index c n j * (((c.2 j : ℕ) : ℝ) / M) : ℝ) : ℂ) := by
    rw [equals_shifted_real_cast]
    simp [dotProduct]
  rw [root_of_unity_phase, h, Complex.norm_exp]
  simp

theorem imaginary_part_real_vector_complex_matrix (τ : Matrix (Fin g) (Fin g) ℂ) (r : Fin g → ℝ) :
    ((fun j => (r j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (r j : ℂ)).im =
      ∑ j, ∑ k, r j * (τ j k).im * r k := by
  simp only [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.mul_im]
  ring

theorem theta_series_identity {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) :
    theta_series_zero_linear_term M τ c = ∑' n : Fin g → ℤ,
      exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n)) * root_of_unity_phase c n := by
  simp only [theta_series_zero_linear_term, theta_series_with_shift_gaussian_theta_transformations_3, root_of_unity_phase, Pi.zero_apply, zero_add,
    ← Complex.exp_add]
  rfl

theorem is_algebraic_infinite_sum {N : Type*} (hN : Finite N) (d : N → ℂ)
    (hd : ∀ n, IsAlgebraic ℚ (d n)) : IsAlgebraic ℚ (∑' n, d n) := by
  have := Fintype.ofFinite N
  rw [tsum_fintype, is_algebraic_iff_integral_closure]
  exact Subalgebra.sum_mem _ fun n _ => is_algebraic_iff_integral_closure.mp (hd n)

theorem finite_level_set_of_linear_form {M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M)
    (T : upper_triangle_indices g → ℤ) : Set.Finite {n : Fin g → ℤ | pair_shifted_product c n = T} := by
  let B : Fin g → ℤ := fun j => T ⟨(j, j), le_rfl⟩
  refine (Fintype.piFinset fun j => Finset.Icc (-B j) (B j)).finite_toSet.subset ?_
  intro n hn
  change pair_shifted_product c n = T at hn
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_coe]
  intro j
  have hdiag : shifted_integer_index c n j * shifted_integer_index c n j = B j := by
    simp [B, ← hn, pair_shifted_product, pair_multiplicity_gauss_sum_quadratic_form_theta]
  have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := by positivity
  have haM : ((c.1 j : ℕ) : ℤ) < M := by exact_mod_cast (c.1 j).isLt
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hsq : n j * n j ≤ B j := by
    rw [← hdiag]
    simp only [shifted_integer_index]
    rcases le_or_gt 0 (n j) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) h]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (show (0 : ℤ) ≤ -n j - 1 by omega)]
  have h1 := Int.le_self_sq (n j)
  have h2 := Int.le_self_sq (-n j)
  constructor <;> nlinarith

theorem exp_quadratic_form_bound {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {l : ℝ}
    (hl : ∀ u : Fin g → ℝ, l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k)
    (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    ‖exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n))‖ ≤
      Real.exp (-(Real.pi * l * ∑ j, shifted_rational_index c n j ^ 2)) := by
  rw [Complex.norm_exp, equals_shifted_real_cast]
  refine Real.exp_le_exp.mpr ?_
  have h := hl (shifted_rational_index c n)
  have hasFDeriv_re_of_hasDerivAt : (Real.pi * I * ((fun j => (shifted_rational_index c n j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (shifted_rational_index c n j : ℂ))).re =
      -(Real.pi * ∑ j, ∑ k, shifted_rational_index c n j * (τ j k).im * shifted_rational_index c n k) := by
    rw [← imaginary_part_real_vector_complex_matrix]
    simp [Complex.mul_re]
  rw [hasFDeriv_re_of_hasDerivAt]
  nlinarith [Real.pi_pos]

theorem summable_polynomial_times_gaussian_gauss_sum_quadratic_form_theta {M : ℕ} {l : ℝ} (hl : 0 < l) (c : derivation_rank_kernel_structure g M) :
    Summable fun n : Fin g → ℤ => (1 + ∑ j, shifted_rational_index c n j ^ 2) *
      Real.exp (-(Real.pi * l * ∑ j, shifted_rational_index c n j ^ 2)) :=
  summable_multidim_gaussian_weighted (mul_pos Real.pi_pos hl) (fun j => ((c.1 j : ℕ) : ℝ) / M)

theorem exists_approximation_for_tau_map {M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M) :
    ∃ e, mv_power_series_has_sum_on_set (2 * M ^ 2) e (fun τ => theta_series_zero_linear_term M τ c) := by
  refine ⟨fun T => ∑' n : {n // pair_shifted_product c n = T}, root_of_unity_phase c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // pair_shifted_product c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact pair_shifted_product_is_quadratic c n
  · intro T
    exact is_algebraic_infinite_sum (finite_level_set_of_linear_form hM c T).to_subtype _
      fun n => root_of_unity_phase_is_algebraic hM c n
  · intro τ hτ
    obtain ⟨l, h_last_bound, hl⟩ := imaginary_quadratic_form_positive_lower_bound hτ
    have log_height_bound_2 : ∀ n, root_of_unity_phase c n * twisted_lattice_sum (2 * M ^ 2) (pair_shifted_product c n) τ =
        exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n)) * root_of_unity_phase c n := by
      intro n
      rw [gauss_sum_quadratic_form_exp hM c n hτ.1, mul_comm]
    have hs : Summable fun n => ‖root_of_unity_phase c n * twisted_lattice_sum (2 * M ^ 2)
        (pair_shifted_product c n) τ‖ := by
      refine (summable_polynomial_times_gaussian_gauss_sum_quadratic_form_theta h_last_bound c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      rw [log_height_bound_2, norm_mul, root_of_unity_phase_unit_norm, mul_one]
      refine (exp_quadratic_form_bound hl c n).trans ?_
      have h0 : 0 ≤ ∑ j, shifted_rational_index c n j ^ 2 := by positivity
      nlinarith [Real.exp_pos (-(Real.pi * l * ∑ j, shifted_rational_index c n j ^ 2))]
    refine theta_sum_reindexing _ _ τ hs ?_
    show HasSum _ (theta_series_zero_linear_term M τ c)
    rw [theta_series_identity]
    simp only [log_height_bound_2] at hs ⊢
    exact hs.of_norm.hasSum

theorem dot_product_twice (p : upper_triangle_indices g) (u : Fin g → ℂ) :
    u ⬝ᵥ symmetric_single_entry_matrix p *ᵥ u = 2 * u p.1.1 * u p.1.2 := by
  simp only [symmetric_single_entry_matrix, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq]
  ring

theorem quadratic_form_linear_perturbation (τ D : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ (τ + t • D) *ᵥ u = u ⬝ᵥ τ *ᵥ u + t * (u ⬝ᵥ D *ᵥ u) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem product_le_sum_of_squares (r : Fin g → ℝ) (j k : Fin g) : |r j * r k| ≤ ∑ i, r i ^ 2 := by
  have hj : r j ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ j)
  have hk : r k ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ k)
  rw [abs_mul]
  nlinarith [sq_nonneg (|r j| - |r k|), sq_abs (r j), sq_abs (r k)]

theorem product_is_algebraic {M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M)
    (n : Fin g → ℤ) (j k : Fin g) : IsAlgebraic ℚ (lattice_shift_frac_part c n j * lattice_shift_frac_part c n k) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ = ((M : ℂ) ^ 2)⁻¹ := by simp
  have h : lattice_shift_frac_part c n j * lattice_shift_frac_part c n k = ((shifted_integer_index c n j * shifted_integer_index c n k : ℤ) :
      ℂ) * algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ := by
    rw [hq]
    push_cast
    rw [shifted_index_times_complex_relation hM, shifted_index_times_complex_relation hM]
    field_simp
  rw [h, is_algebraic_iff_integral_closure]
  exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.algebraMap_mem _ _)

theorem has_sum_pair_coefficient {M : ℕ} (c : derivation_rank_kernel_structure g M) (p : upper_triangle_indices g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    HasSum (fun n : Fin g → ℤ => lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2 *
      (exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n)) * root_of_unity_phase c n))
      (theta_derivative_in_modular_direction M τ c p) := by
  obtain ⟨l, h_last_bound, hl⟩ := imaginary_quadratic_form_positive_lower_bound hτ
  set D := symmetric_single_entry_matrix p
  let F : (Fin g → ℤ) → ℂ → ℂ := fun n t =>
    exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ (τ + t • D) *ᵥ lattice_shift_frac_part c n)) * root_of_unity_phase c n
  have hF : ∀ n, F n = fun t => exp (Real.pi * I * ((lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n) +
      t * (2 * lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2))) * root_of_unity_phase c n := by
    intro n
    funext t
    simp only [F, quadratic_form_linear_perturbation, D, dot_product_twice]
  have hderiv : ∀ n, HasDerivAt (F n) (exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ
      lattice_shift_frac_part c n)) * (Real.pi * I * (2 * lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2)) *
      root_of_unity_phase c n) 0 := by
    intro n
    rw [hF n]
    have hG := (((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2)).const_add
      (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n)).const_mul ((Real.pi : ℂ) * I)
    have := (hG.cexp).mul_const (root_of_unity_phase c n)
    simpa using this
  have hbound : ∀ n, ∀ t ∈ Metric.ball (0 : ℂ) (l / 4), ‖F n t‖ ≤
      (1 + ∑ j, shifted_rational_index c n j ^ 2) *
        Real.exp (-(Real.pi * (l / 2) * ∑ j, shifted_rational_index c n j ^ 2)) := by
    intro n t ht
    rw [mem_ball_zero_iff] at ht
    have hS : 0 ≤ ∑ j, shifted_rational_index c n j ^ 2 := by positivity
    have hB := product_le_sum_of_squares (shifted_rational_index c n) p.1.1 p.1.2
    have hq := hl (shifted_rational_index c n)
    have hti : |t.im| ≤ ‖t‖ := Complex.abs_im_le_norm t
    have hasFDeriv_re_of_hasDerivAt : (Real.pi * I * ((lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n) +
        t * (2 * lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2))).re =
        -(Real.pi * ((∑ j, ∑ k, shifted_rational_index c n j * (τ j k).im * shifted_rational_index c n k) +
          t.im * (2 * (shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2)))) := by
      rw [equals_shifted_real_cast, ← imaginary_part_real_vector_complex_matrix]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    rw [hF n, norm_mul, root_of_unity_phase_unit_norm, mul_one, Complex.norm_exp, hasFDeriv_re_of_hasDerivAt]
    have H_product_rule : -(‖t‖ * (2 * |shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2|)) ≤
        t.im * (2 * (shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2)) := by
      have := abs_mul t.im (2 * (shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2))
      have h2 := neg_abs_le (t.im * (2 * (shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2)))
      rw [this, abs_mul, abs_two] at h2
      nlinarith [abs_nonneg (shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2)]
    have exp_nilpotent_intertiner : Real.exp (-(Real.pi * ((∑ j, ∑ k, shifted_rational_index c n j * (τ j k).im *
        shifted_rational_index c n k) + t.im * (2 * (shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2))))) ≤
        Real.exp (-(Real.pi * (l / 2) * ∑ j, shifted_rational_index c n j ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hnorm : ‖t‖ * (2 * |shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2|) ≤
          l / 2 * ∑ j, shifted_rational_index c n j ^ 2 := by
        have := norm_nonneg t
        nlinarith [abs_nonneg (shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2)]
      nlinarith [Real.pi_pos]
    refine exp_nilpotent_intertiner.trans ?_
    nlinarith [Real.exp_pos (-(Real.pi * (l / 2) * ∑ j, shifted_rational_index c n j ^ 2))]
  have hdiff : ∀ n, Differentiable ℂ (F n) := by
    intro n
    rw [hF n]
    fun_prop
  have hsum := hasSum_deriv_of_summable_norm (summable_polynomial_times_gaussian_gauss_sum_quadratic_form_theta (half_pos h_last_bound) c)
    (fun n => (hdiff n).differentiableOn) Metric.isOpen_ball hbound
    (Metric.mem_ball_self (by positivity : (0 : ℝ) < l / 4))
  have theta_series_linear : (fun w => ∑' n, F n w) = fun t => theta_series_zero_linear_term M (τ + t • D) c := by
    funext t
    rw [theta_series_identity]
  rw [theta_series_linear] at hsum
  have h2 := hsum.div_const (2 * Real.pi * I)
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  convert h2 using 1
  all_goals first
    | rfl
    | (funext n
       rw [(hderiv n).deriv]
       field_simp)

theorem exists_approximation_for_pair_sum {M : ℕ} (hM : 0 < M) (c : derivation_rank_kernel_structure g M)
    (p : upper_triangle_indices g) :
    ∃ e, mv_power_series_has_sum_on_set (2 * M ^ 2) e (fun τ => theta_derivative_in_modular_direction M τ c p) := by
  refine ⟨fun T => ∑' n : {n // pair_shifted_product c n = T},
    lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2 * root_of_unity_phase c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // pair_shifted_product c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact pair_shifted_product_is_quadratic c n
  · intro T
    refine is_algebraic_infinite_sum (finite_level_set_of_linear_form hM c T).to_subtype _
      fun n => ?_
    rw [is_algebraic_iff_integral_closure]
    exact Subalgebra.mul_mem _
      (is_algebraic_iff_integral_closure.mp (product_is_algebraic hM c n _ _))
      (is_algebraic_iff_integral_closure.mp (root_of_unity_phase_is_algebraic hM c n))
  · intro τ hτ
    obtain ⟨l, h_last_bound, hl⟩ := imaginary_quadratic_form_positive_lower_bound hτ
    have log_height_bound_2 : ∀ n, lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2 * root_of_unity_phase c n *
        twisted_lattice_sum (2 * M ^ 2) (pair_shifted_product c n) τ =
        lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2 *
          (exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n)) * root_of_unity_phase c n) := by
      intro n
      rw [gauss_sum_quadratic_form_exp hM c n hτ.1]
      ring
    have hs : Summable fun n => ‖lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2 * root_of_unity_phase c n *
        twisted_lattice_sum (2 * M ^ 2) (pair_shifted_product c n) τ‖ := by
      refine (summable_polynomial_times_gaussian_gauss_sum_quadratic_form_theta h_last_bound c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      have hw : ‖lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2‖ =
          |shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2| := by
        rw [equals_shifted_real_cast]
        simp [abs_mul]
      rw [log_height_bound_2, norm_mul _ (exp _ * root_of_unity_phase c n), hw, norm_mul, root_of_unity_phase_unit_norm, mul_one]
      have hB := product_le_sum_of_squares (shifted_rational_index c n) p.1.1 p.1.2
      have hE := exp_quadratic_form_bound hl c n
      have hS : 0 ≤ ∑ j, shifted_rational_index c n j ^ 2 := by positivity
      have hN := norm_nonneg (exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n)))
      calc |shifted_rational_index c n p.1.1 * shifted_rational_index c n p.1.2| *
            ‖exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n))‖
          ≤ (1 + ∑ j, shifted_rational_index c n j ^ 2) *
            ‖exp (Real.pi * I * (lattice_shift_frac_part c n ⬝ᵥ τ *ᵥ lattice_shift_frac_part c n))‖ := by
            exact mul_le_mul_of_nonneg_right (by linarith) hN
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (by linarith)
    refine theta_sum_reindexing (L := 2 * M ^ 2)
      (fun n => lattice_shift_frac_part c n p.1.1 * lattice_shift_frac_part c n p.1.2 * root_of_unity_phase c n)
      (pair_shifted_product c) τ hs ?_
    show HasSum _ (theta_derivative_in_modular_direction M τ c p)
    simp only [log_height_bound_2]
    exact has_sum_pair_coefficient c p hτ

end gauss_sum_quadratic_form_theta

end bounded_height_framework.gaussian_theta_transformations
