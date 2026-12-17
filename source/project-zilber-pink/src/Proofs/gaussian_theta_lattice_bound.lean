module
public import Proofs.gaussian_theta_lattice

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.gaussian_theta_lattice_bound

open Matrix Complex

variable {g : ℕ}

def gaussian_sum_over_integer_lattice (g : ℕ) : ℝ :=
  ∑' m : Fin g → ℤ, ∏ j, Real.exp (-|(m j : ℝ)|)

def sum_abs_finset (g : ℕ) (c : ℝ) : ℕ :=
  ⌈(6 * g + 4) / c ^ 2 + (6 * gaussian_sum_over_integer_lattice g + 1) / c ^ 4⌉₊ + 1

private lemma norm_gaussian_kernel_formula (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) (z : Fin g → ℂ) :
    ‖theta_exponential_factor τ u z‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u) -
      2 * Real.pi * (u ⬝ᵥ fun j => (z j).im)) := by
  rw [theta_exponential_factor, Complex.norm_exp]
  congr 1
  simp [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, mul_re, mul_im]
  ring

private lemma symmetric_quadratic_form_expansion_gaussian_theta_lattice_bound {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Yᵀ = Y) (u w : Fin g → ℝ) :
    (u + w) ⬝ᵥ Y *ᵥ (u + w) = u ⬝ᵥ Y *ᵥ u + 2 * (w ⬝ᵥ Y *ᵥ u) + w ⬝ᵥ Y *ᵥ w := by
  have h : u ⬝ᵥ Y *ᵥ w = w ⬝ᵥ Y *ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hY, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [h]
  ring

private lemma abs_int_leq_square_gaussian_theta_lattice_bound (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  nlinarith [sq_abs (m : ℝ)]

private lemma weighted_sum_bound_via_quadratic_form {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h_main_bound_2 : imaginary_part_lower_bound_condition c τ) {M : ℝ} (hM : 0 < M) (hcM : 3 * g ≤ c ^ 2 * M ^ 2)
    (m : Fin g → ℤ) (ρ : Fin g → ℝ) (hρ : ∀ j, |ρ j| ≤ 3 / (2 * M)) :
    (c ^ 2 * M ^ 2 - 3 * g) * ∑ j, |(m j : ℝ)| ≤
      M ^ 2 * ((fun j => (m j : ℝ)) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (m j : ℝ)) +
        2 * M * ((fun j => (m j : ℝ)) ⬝ᵥ τ.map Complex.im *ᵥ ρ) := by
  set over_morphism_component_properties : Fin g → ℝ := fun j => (m j : ℝ) with h_m_le_n_2
  have h1 := h_main_bound_2.2.2.1 over_morphism_component_properties
  have im_bound : ∀ i j, |(τ i j).im| ≤ (τ i i).im / c := fun i j => by
    rw [le_div_iff₀ hc, mul_comm]
    exact (h_main_bound_2.2.1 i j).trans (min_le_left _ _)
  have height_bound_bilinear : ∀ i, |∑ j, (τ i j).im * ρ j| ≤ g * ((τ i i).im / c) * (3 / (2 * M)) := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |(τ i j).im * ρ j| ≤ ∑ _j : Fin g, (τ i i).im / c * (3 / (2 * M)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (im_bound i j) (hρ j) (abs_nonneg _)
            (div_nonneg ((hc.le.trans (h_main_bound_2.1 i))) hc.le)
      _ = g * ((τ i i).im / c) * (3 / (2 * M)) := by simp [mul_assoc]
  have h2 : -(∑ i, |over_morphism_component_properties i| * (3 * g * (τ i i).im / c)) ≤ 2 * M * (over_morphism_component_properties ⬝ᵥ τ.map Complex.im *ᵥ ρ) := by
    have he : over_morphism_component_properties ⬝ᵥ τ.map Complex.im *ᵥ ρ = ∑ i, over_morphism_component_properties i * ∑ j, (τ i j).im * ρ j := by
      simp [dotProduct, mulVec]
    have hb : |over_morphism_component_properties ⬝ᵥ τ.map Complex.im *ᵥ ρ| ≤
        ∑ i, |over_morphism_component_properties i| * (g * ((τ i i).im / c) * (3 / (2 * M))) := by
      rw [he]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (height_bound_bilinear i) (abs_nonneg _)
    have hb2 : 2 * M * (∑ i, |over_morphism_component_properties i| * (g * ((τ i i).im / c) * (3 / (2 * M)))) =
        ∑ i, |over_morphism_component_properties i| * (3 * g * (τ i i).im / c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have := neg_abs_le (over_morphism_component_properties ⬝ᵥ τ.map Complex.im *ᵥ ρ)
    nlinarith
  have h3 : ∀ i, (c ^ 2 * M ^ 2 - 3 * g) * |over_morphism_component_properties i| ≤
      M ^ 2 * (c * ((τ i i).im * over_morphism_component_properties i ^ 2)) - |over_morphism_component_properties i| * (3 * g * (τ i i).im / c) := by
    intro i
    have ha := abs_int_leq_square_gaussian_theta_lattice_bound (m i)
    have hy : c ≤ (τ i i).im := h_main_bound_2.1 i
    have hy0 : 0 < (τ i i).im := hc.trans_le hy
    set a := |over_morphism_component_properties i|
    set y := (τ i i).im
    have hsq : over_morphism_component_properties i ^ 2 = a ^ 2 := (sq_abs _).symm
    rw [hsq]
    have ha0 : 0 ≤ a := abs_nonneg _
    have main_implication_one_holds_number_theoretic_transfer : a ≤ a ^ 2 := by rw [← hsq]; exact ha
    have key : c * ((c ^ 2 * M ^ 2 - 3 * g) * a) ≤
        c * (M ^ 2 * (c * (y * a ^ 2)) - a * (3 * g * y / c)) := by
      have e : c * (M ^ 2 * (c * (y * a ^ 2)) - a * (3 * g * y / c)) =
          M ^ 2 * c ^ 2 * y * a ^ 2 - 3 * g * y * a := by
        field_simp
      rw [e]
      have t1 : M ^ 2 * c ^ 2 * y * a ≤ M ^ 2 * c ^ 2 * y * a ^ 2 :=
        mul_le_mul_of_nonneg_left main_implication_one_holds_number_theoretic_transfer (by positivity)
      have t2 : c * ((c ^ 2 * M ^ 2 - 3 * g) * a) ≤ y * ((c ^ 2 * M ^ 2 - 3 * g) * a) :=
        mul_le_mul_of_nonneg_right hy (mul_nonneg (by linarith) ha0)
      nlinarith
    exact le_of_mul_le_mul_left key hc
  calc (c ^ 2 * M ^ 2 - 3 * g) * ∑ j, |(m j : ℝ)| = ∑ i, (c ^ 2 * M ^ 2 - 3 * g) * |over_morphism_component_properties i| := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i, (M ^ 2 * (c * ((τ i i).im * over_morphism_component_properties i ^ 2)) - |over_morphism_component_properties i| * (3 * g * (τ i i).im / c)) :=
        Finset.sum_le_sum fun i _ => h3 i
    _ = M ^ 2 * (c * ∑ i, (τ i i).im * over_morphism_component_properties i ^ 2) - ∑ i, |over_morphism_component_properties i| * (3 * g * (τ i i).im / c) := by
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg M)]


private lemma summable_product_exp_neg_abs : ∀ g : ℕ,
    Summable fun m : Fin g → ℤ => ∏ j, Real.exp (-|(m j : ℝ)|)
  | 0 => Summable.of_finite
  | g + 1 => by
    have hs : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := by
      refine Summable.of_nat_of_neg ?_ ?_
      · simpa using Real.summable_exp_neg_nat
      · simpa using Real.summable_exp_neg_nat
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine (hs.mul_of_nonneg (summable_product_exp_neg_abs g) (fun n => (Real.exp_pos _).le)
      fun n => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le).congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private lemma f_nonneg_gaussian_theta_lattice_bound (g : ℕ) : 0 ≤ gaussian_sum_over_integer_lattice g :=
  tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

private lemma threshold_implies_bounds {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : sum_abs_finset g c ≤ M) :
    1 ≤ (M : ℝ) ∧ 6 * g + 4 ≤ c ^ 2 * (M : ℝ) ^ 2 ∧
      6 * gaussian_sum_over_integer_lattice g + 1 ≤ c ^ 4 * (M : ℝ) ^ 2 := by
  set X := (6 * (g : ℝ) + 4) / c ^ 2 + (6 * gaussian_sum_over_integer_lattice g + 1) / c ^ 4
  have h1 : (0 : ℝ) ≤ (6 * g + 4) / c ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ (6 * gaussian_sum_over_integer_lattice g + 1) / c ^ 4 :=
    div_nonneg (by linarith [f_nonneg_gaussian_theta_lattice_bound g]) (by positivity)
  have hX : X + 1 ≤ (M : ℝ) := by
    have := Nat.le_ceil X
    have hM' : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
    push_cast at hM'
    linarith
  have hM1 : 1 ≤ (M : ℝ) := by linarith
  have m_le_m_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  refine ⟨hM1, ?_, ?_⟩
  · have : (6 * g + 4) / c ^ 2 ≤ (M : ℝ) ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  · have : (6 * gaussian_sum_over_integer_lattice g + 1) / c ^ 4 ≤ (M : ℝ) ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith

private lemma exponential_decay_inequality_gaussian_theta_lattice_bound {c M C : ℝ} (hM : 1 ≤ M) (h1 : 6 * g + 4 ≤ c ^ 2 * M ^ 2)
    (h2 : 6 * C + 1 ≤ c ^ 4 * M ^ 2) :
    (1 + 2 * M ^ 2) * Real.exp (2 - Real.pi * (c ^ 2 * M ^ 2 - 3 * g)) * C < 1 := by
  set t := Real.pi * (c ^ 2 * M ^ 2 - 3 * g) - 2 with ht
  have hpi := Real.pi_gt_three
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hpos : 0 ≤ c ^ 2 * M ^ 2 - 3 * g := by linarith
  have hmul : 3 * (c ^ 2 * M ^ 2 - 3 * g) ≤ Real.pi * (c ^ 2 * M ^ 2 - 3 * g) :=
    mul_le_mul_of_nonneg_right hpi.le hpos
  have htc : c ^ 2 * M ^ 2 ≤ t := by linarith
  have height_of_finite_family_nonneg : 0 ≤ t := le_trans (by positivity) htc
  have exp_nilpotent_intertiner := Real.quadratic_le_exp_of_nonneg height_of_finite_family_nonneg
  have hsq : (c ^ 2 * M ^ 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) htc 2
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have v_le_bound_expr : (1 + 2 * M ^ 2) * C < Real.exp t := by
    have e1 : (c ^ 2 * M ^ 2) ^ 2 = M ^ 2 * (c ^ 4 * M ^ 2) := by ring
    have e2 : M ^ 2 * (6 * C + 1) ≤ M ^ 2 * (c ^ 4 * M ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have he : Real.exp (2 - Real.pi * (c ^ 2 * M ^ 2 - 3 * g)) = (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    rw [ht]
    ring
  rw [he, mul_right_comm, ← div_eq_mul_inv, div_lt_one (Real.exp_pos t)]
  exact v_le_bound_expr


private lemma scaled_shift_additivity {M : ℕ} (hM : 0 < M) (r m : Fin g → ℤ) :
    scaled_int_vector M (r + ((M : ℤ) ^ 2) • m) = scaled_int_vector M r + fun j => (M : ℝ) * (m j : ℝ) := by
  funext j
  have : (M : ℝ) ≠ 0 := by positivity
  simp only [scaled_int_vector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

private lemma linear_form_shift_additivity (l : Option (Fin g) → ℂ) (u w : Fin g → ℝ) :
    lattice_shift_factor l (u + w) =
      lattice_shift_factor l u + 2 * Real.pi * I * ∑ j, l (some j) * (w j : ℂ) := by
  simp only [lattice_shift_factor, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  ring

private lemma norm_kernel_shift_factorization {τ : Matrix (Fin g) (Fin g) ℂ}
    (hY : (τ.map Complex.im)ᵀ = τ.map Complex.im) (u w : Fin g → ℝ) (z : Fin g → ℂ) :
    ‖theta_exponential_factor τ (u + w) z‖ = ‖theta_exponential_factor τ u z‖ * Real.exp (-Real.pi *
      (w ⬝ᵥ τ.map Complex.im *ᵥ w + 2 * (w ⬝ᵥ (τ.map Complex.im *ᵥ u + fun j => (z j).im)))) := by
  rw [norm_gaussian_kernel_formula, norm_gaussian_kernel_formula, ← Real.exp_add, symmetric_quadratic_form_expansion_gaussian_theta_lattice_bound hY]
  congr 1
  simp only [add_dotProduct, dotProduct_add]
  ring

private lemma exp_decay_monotone_bound {B D t : ℝ} (hB : 0 ≤ B) (hD : 2 ≤ D) (ht : 0 ≤ t) :
    (1 + 2 * B * t) * Real.exp (-(D * t)) ≤ (1 + 2 * B) * Real.exp (-t) := by
  have h1 : 1 + 2 * B * t ≤ (1 + 2 * B) * Real.exp t := by
    have := Real.add_one_le_exp t
    nlinarith
  have h2 : Real.exp (-(D * t)) ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.mpr (by nlinarith)
  calc (1 + 2 * B * t) * Real.exp (-(D * t)) ≤ ((1 + 2 * B) * Real.exp t) * Real.exp (-(2 * t)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (1 + 2 * B) * Real.exp (-t) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

private lemma exp_decay_bound_t_ge_one {B D t : ℝ} (hB : 0 ≤ B) (hD : 2 ≤ D) (ht : 1 ≤ t) :
    (1 + 2 * B * t) * Real.exp (-(D * t)) ≤ (1 + 2 * B) * Real.exp (2 - D) * Real.exp (-t) := by
  have h1 : 1 + 2 * B * t ≤ (1 + 2 * B) * Real.exp (t - 1) := by
    have := Real.add_one_le_exp (t - 1)
    nlinarith
  have h2 : t - 1 + -(D * t) ≤ 2 - D + -t := by nlinarith
  calc (1 + 2 * B * t) * Real.exp (-(D * t)) ≤
        ((1 + 2 * B) * Real.exp (t - 1)) * Real.exp (-(D * t)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (1 + 2 * B) * Real.exp (t - 1 + -(D * t)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ (1 + 2 * B) * Real.exp (2 - D + -t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)
    _ = (1 + 2 * B) * Real.exp (2 - D) * Real.exp (-t) := by rw [Real.exp_add, mul_assoc]

private lemma product_of_exponentials_equals_exponential_of_sum (m : Fin g → ℤ) :
    ∏ j, Real.exp (-|(m j : ℝ)|) = Real.exp (-∑ j, |(m j : ℝ)|) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]

private lemma main_norm_bound_gaussian_theta_lattice_bound {c : ℝ} (hc : 0 < c) {M : ℕ} (omega1_relation : 0 < M)
    (hcM : 6 * g + 4 ≤ c ^ 2 * (M : ℝ) ^ 2) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (h_main_bound_2 : imaginary_part_lower_bound_condition c τ) (z : Fin g → ℂ) (l : Option (Fin g) → ℂ) {x : Fin g → ℝ}
    (hx : τ.map Complex.im *ᵥ x = fun j => (z j).im) (r : Fin g → ℤ)
    (hr : ∀ j, |scaled_int_vector M r j + x j| ≤ 3 / (2 * M)) {A : ℝ}
    (hA : ‖lattice_shift_factor l (scaled_int_vector M r)‖ ≤ A) (hl : ∀ j, ‖l (some j)‖ ≤ M * A / Real.pi)
    (h : ∑' m, theta_term_gaussian_theta_lattice_bound M τ z l (r + ((M : ℤ) ^ 2) • m) = 0) :
    ‖lattice_shift_factor l (scaled_int_vector M r)‖ ≤ (1 + 2 * (M : ℝ) ^ 2) *
      Real.exp (2 - Real.pi * (c ^ 2 * (M : ℝ) ^ 2 - 3 * g)) * gaussian_sum_over_integer_lattice g * A := by
  have h_im_symm : (τ.map Complex.im)ᵀ = τ.map Complex.im := by
    rw [← Matrix.transpose_map, hτ.1.eq]
  set u := scaled_int_vector M r with hu
  set E := theta_exponential_factor τ u z with hE
  set D := Real.pi * (c ^ 2 * (M : ℝ) ^ 2 - 3 * g) with hd_def
  have hMr : (0 : ℝ) < M := by exact_mod_cast omega1_relation
  have h_poly_coeff_nonneg : 0 ≤ A := (norm_nonneg _).trans hA
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hD : 2 ≤ D := by
    have h4 : (4 : ℝ) ≤ c ^ 2 * (M : ℝ) ^ 2 - 3 * g := by linarith
    nlinarith [Real.pi_gt_three]
  have hbound : ∀ m : Fin g → ℤ, ‖theta_term_gaussian_theta_lattice_bound M τ z l (r + ((M : ℤ) ^ 2) • m)‖ ≤
      A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2 * ∑ j, |(m j : ℝ)|) *
        Real.exp (-(D * ∑ j, |(m j : ℝ)|))) := by
    intro m
    set t := ∑ j, |(m j : ℝ)| with t_def
    rw [theta_term_gaussian_theta_lattice_bound, scaled_shift_additivity omega1_relation, norm_mul]
    have hc1 : ‖lattice_shift_factor l (u + fun j => (M : ℝ) * m j)‖ ≤ A * (1 + 2 * M ^ 2 * t) := by
      rw [linear_form_shift_additivity]
      refine (norm_add_le _ _).trans ?_
      have h_two_pi_i_ne_zero : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      have hs : ‖∑ j, l (some j) * (((M : ℝ) * m j : ℝ) : ℂ)‖ ≤
          ∑ j, (M * A / Real.pi * M) * |(m j : ℝ)| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hMr, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hl j) hMr.le)
          (abs_nonneg _)
      rw [← Finset.mul_sum] at hs
      rw [norm_mul, h_two_pi_i_ne_zero]
      have e : 2 * Real.pi * (M * A / Real.pi * M * t) = A * (2 * M ^ 2 * t) := by
        field_simp
      nlinarith [Real.pi_pos]
    have h_k_exists_3 : ‖theta_exponential_factor τ (u + fun j => (M : ℝ) * m j) z‖ ≤ ‖E‖ * Real.exp (-(D * t)) := by
      rw [norm_kernel_shift_factorization h_im_symm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hw : (fun j => (M : ℝ) * (m j : ℝ)) = (M : ℝ) • fun j => (m j : ℝ) := by
        funext j
        simp
      have hρ : τ.map Complex.im *ᵥ u + (fun j => (z j).im) = τ.map Complex.im *ᵥ (u + x) := by
        rw [mulVec_add, hx]
      rw [hρ, hw]
      have hq := weighted_sum_bound_via_quadratic_form hc h_main_bound_2 hMr (by linarith) m (u + x) fun j => hr j
      have hq' := mul_le_mul_of_nonneg_left hq Real.pi_pos.le
      simp only [smul_dotProduct, dotProduct_smul, mulVec_smul, smul_eq_mul]
      rw [hd_def]
      nlinarith
    calc ‖lattice_shift_factor l (u + fun j => (M : ℝ) * m j)‖ *
          ‖theta_exponential_factor τ (u + fun j => (M : ℝ) * m j) z‖ ≤
          (A * (1 + 2 * M ^ 2 * t)) * (‖E‖ * Real.exp (-(D * t))) :=
          mul_le_mul hc1 h_k_exists_3 (norm_nonneg _) (by positivity)
      _ = A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2 * t) * Real.exp (-(D * t))) := by ring
  have hK : 0 ≤ A * ‖E‖ := mul_nonneg h_poly_coeff_nonneg (norm_nonneg _)
  have hsum : Summable fun m : Fin g → ℤ => theta_term_gaussian_theta_lattice_bound M τ z l (r + ((M : ℤ) ^ 2) • m) := by
    refine Summable.of_norm_bounded ((summable_product_exp_neg_abs g).mul_left (A * ‖E‖ * (1 + 2 * M ^ 2)))
      fun m => (hbound m).trans ?_
    rw [product_of_exponentials_equals_exponential_of_sum, mul_assoc (A * ‖E‖)]
    exact mul_le_mul_of_nonneg_left
      (exp_decay_monotone_bound (B := (M : ℝ) ^ 2) (by positivity) hD
        (Finset.sum_nonneg fun j _ => abs_nonneg _)) hK
  have hsplit := hsum.tsum_eq_add_tsum_ite 0
  rw [h] at hsplit
  have h0 : theta_term_gaussian_theta_lattice_bound M τ z l (r + ((M : ℤ) ^ 2) • 0) = lattice_shift_factor l u * E := by
    simp [theta_term_gaussian_theta_lattice_bound, hu, hE]
  rw [h0] at hsplit
  have hlead : ‖lattice_shift_factor l u * E‖ ≤
      A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D)) * gaussian_sum_over_integer_lattice g := by
    have heq : lattice_shift_factor l u * E = -∑' m, if m = 0 then 0 else
        theta_term_gaussian_theta_lattice_bound M τ z l (r + ((M : ℤ) ^ 2) • m) := by
      linear_combination -hsplit
    rw [heq, norm_neg]
    refine tsum_of_norm_bounded ((summable_product_exp_neg_abs g).hasSum.mul_left
      (A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D)))) fun m => ?_
    split_ifs with hm
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg hK (by positivity))
        (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)
    · refine (hbound m).trans ?_
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hm
      have from_membership : (1 : ℝ) ≤ |(m k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk
      have main_hypothesis_bundle_instance : 1 ≤ ∑ j, |(m j : ℝ)| :=
        from_membership.trans (Finset.single_le_sum (fun j _ => abs_nonneg ((m j : ℝ))) (Finset.mem_univ k))
      rw [product_of_exponentials_equals_exponential_of_sum, mul_assoc (A * ‖E‖)]
      exact mul_le_mul_of_nonneg_left
        (exp_decay_bound_t_ge_one (B := (M : ℝ) ^ 2) (by positivity) hD main_hypothesis_bundle_instance) hK
  have hEpos : 0 < ‖E‖ := by
    rw [hE, norm_gaussian_kernel_formula]
    exact Real.exp_pos _
  rw [norm_mul] at hlead
  have hfin : ‖lattice_shift_factor l u‖ * ‖E‖ ≤
      ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D) * gaussian_sum_over_integer_lattice g * A) * ‖E‖ := by
    calc ‖lattice_shift_factor l u‖ * ‖E‖ ≤
        A * ‖E‖ * ((1 + 2 * (M : ℝ) ^ 2) * Real.exp (2 - D)) * gaussian_sum_over_integer_lattice g := hlead
      _ = _ := by ring
  exact le_of_mul_le_mul_right hfin hEpos

theorem vanishing_lattice_sum_implies_zero {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : sum_abs_finset g c ≤ M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) (h_main_bound_2 : imaginary_part_lower_bound_condition c τ) (z : Fin g → ℂ)
    (l : Option (Fin g) → ℂ)
    (h : ∀ r : Fin g → ℤ, ∑' m, theta_term_gaussian_theta_lattice_bound M τ z l (r + ((M : ℤ) ^ 2) • m) = 0) : l = 0 := by
  obtain ⟨hM1, hcM, hcM'⟩ := threshold_implies_bounds hc hM
  have hMr : (0 : ℝ) < M := by linarith
  have omega1_relation : 0 < M := by exact_mod_cast hMr
  have differentiability_of_matrix_determinant : IsUnit (τ.map Complex.im).det := (hτ.2.det_pos).ne'.isUnit
  set x : Fin g → ℝ := (τ.map Complex.im)⁻¹ *ᵥ fun j => (z j).im with h_x_def
  have hx : τ.map Complex.im *ᵥ x = fun j => (z j).im := by
    rw [h_x_def, mulVec_mulVec, mul_nonsing_inv _ differentiability_of_matrix_determinant, one_mulVec]
  set height_zero_real : Fin g → ℤ := fun j => round (-((M : ℝ) * x j)) with hr0
  have scaled_int_vector_bound : ∀ j, |scaled_int_vector M height_zero_real j + x j| ≤ 1 / (2 * M) := by
    intro j
    have h_approx_bound_21 := abs_sub_round (-((M : ℝ) * x j))
    have e : scaled_int_vector M height_zero_real j + x j =
        -((-((M : ℝ) * x j)) - round (-((M : ℝ) * x j))) / M := by
      simp only [scaled_int_vector, hr0]
      field_simp
      ring
    rw [e, abs_div, abs_neg, abs_of_pos hMr, div_le_div_iff₀ hMr (by positivity)]
    nlinarith
  have computable_bound_existence_established : ∀ o : Option (Fin g), ∀ j,
      |scaled_int_vector M (o.elim height_zero_real fun k => height_zero_real + Pi.single k 1) j + x j| ≤ 3 / (2 * M) := by
    intro o j
    have e2 : 3 / (2 * (M : ℝ)) = 1 / (2 * M) + 1 / M := by
      field_simp
      ring
    cases o with
    | none =>
      refine (scaled_int_vector_bound j).trans ?_
      rw [e2]
      have : (0 : ℝ) ≤ 1 / M := by positivity
      linarith
    | some k =>
      change |scaled_int_vector M (height_zero_real + Pi.single k 1) j + x j| ≤ _
      have e : scaled_int_vector M (height_zero_real + Pi.single k 1) j + x j =
          (scaled_int_vector M height_zero_real j + x j) + ((Pi.single k (1 : ℤ) : Fin g → ℤ) j : ℝ) / M := by
        simp only [scaled_int_vector, Pi.add_apply, Int.cast_add]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have h1 : |((Pi.single k (1 : ℤ) : Fin g → ℤ) j : ℝ) / M| ≤ 1 / M := by
        rw [abs_div, abs_of_pos hMr]
        gcongr
        by_cases hj : j = k
        · subst hj
          simp
        · simp [hj]
      have := scaled_int_vector_bound j
      rw [e2]
      linarith
  set α : Option (Fin g) → ℂ :=
    fun o => lattice_shift_factor l (scaled_int_vector M (o.elim height_zero_real fun k => height_zero_real + Pi.single k 1)) with h_alpha_def
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast omega1_relation.ne'
  have hI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have alpha_shift_formula : ∀ k, α (some k) = α none + 2 * Real.pi * I * l (some k) / M := by
    intro k
    have e : scaled_int_vector M (height_zero_real + Pi.single k 1) =
        scaled_int_vector M height_zero_real + fun j => ((Pi.single k (1 : ℤ) : Fin g → ℤ) j : ℝ) / M := by
      funext j
      simp only [scaled_int_vector, Pi.add_apply, Int.cast_add]
      ring
    change lattice_shift_factor l (scaled_int_vector M (height_zero_real + Pi.single k 1)) =
      lattice_shift_factor l (scaled_int_vector M height_zero_real) + _
    rw [e, linear_form_shift_additivity, Finset.sum_eq_single k]
    · simp
      ring
    · intro j _ hj
      simp [hj]
    · simp
  set A := Finset.univ.sup' Finset.univ_nonempty fun o => ‖α o‖ with ha_def_2
  have norm_bound_2 : ∀ o, ‖α o‖ ≤ A := fun o => Finset.le_sup' (fun o => ‖α o‖) (Finset.mem_univ o)
  have h_poly_coeff_nonneg : 0 ≤ A := (norm_nonneg _).trans (norm_bound_2 none)
  have inverse_in_a_prime : ∀ k, ‖l (some k)‖ ≤ M * A / Real.pi := by
    intro k
    have e : l (some k) = (α (some k) - α none) * M / (2 * Real.pi * I) := by
      rw [alpha_shift_formula k]
      field_simp
      ring
    have h_two_pi_i_ne_zero : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [e, norm_div, norm_mul, Complex.norm_natCast, h_two_pi_i_ne_zero]
    have hs : ‖α (some k) - α none‖ ≤ A + A :=
      (norm_sub_le _ _).trans (add_le_add (norm_bound_2 _) (norm_bound_2 _))
    calc ‖α (some k) - α none‖ * M / (2 * Real.pi) ≤ (A + A) * M / (2 * Real.pi) := by
          gcongr
      _ = M * A / Real.pi := by
          field_simp
          ring
  have hε := exponential_decay_inequality_gaussian_theta_lattice_bound hM1 hcM hcM'
  have h_alpha_norm_bound : ∀ o, ‖α o‖ ≤ (1 + 2 * (M : ℝ) ^ 2) *
      Real.exp (2 - Real.pi * (c ^ 2 * (M : ℝ) ^ 2 - 3 * g)) * gaussian_sum_over_integer_lattice g * A :=
    fun o => main_norm_bound_gaussian_theta_lattice_bound hc omega1_relation hcM hτ h_main_bound_2 z l hx _ (computable_bound_existence_established o) (norm_bound_2 o) inverse_in_a_prime (h _)
  have h_det_eq : A = 0 := by
    obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun o => ‖α o‖
    have h1 := h_alpha_norm_bound o
    rw [← ho] at h1
    nlinarith
  have hα0 : ∀ o, α o = 0 := fun o => norm_le_zero_iff.mp (h_det_eq ▸ norm_bound_2 o)
  have h_last_bound_4 : ∀ k, l (some k) = 0 := by
    intro k
    have := alpha_shift_formula k
    rw [hα0, hα0, zero_add, eq_comm] at this
    simpa [Real.pi_ne_zero, I_ne_zero, omega1_relation.ne'] using this
  funext o
  cases o with
  | none =>
    have := hα0 none
    simpa [h_alpha_def, lattice_shift_factor, h_last_bound_4] using this
  | some k => simpa using h_last_bound_4 k

end bounded_height_framework.gaussian_theta_transformations.gaussian_theta_lattice_bound
