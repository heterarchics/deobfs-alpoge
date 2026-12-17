module
public import Proofs.weierstrass_reduction_torsion

public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero

section Values

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}

private structure is_step_valuation_element (v : Valuation K ℤᵐ⁰) (γ : ℤᵐ⁰) : Prop where
  ne_zero : γ ≠ 0
  lt_one : γ < 1
  step : ∀ (z : K) (k : ℕ), v z < γ ^ k → v z ≤ γ ^ (k + 1)

private lemma is_step_valuation_element.step_valuation_pow_strictly_decreasing (hγ : is_step_valuation_element v γ) {i j : ℕ} (hij : i < j) : γ ^ j < γ ^ i :=
  pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hγ.ne_zero) hγ.lt_one hij

private lemma is_step_valuation_element.mono (hγ : is_step_valuation_element v γ) {a : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hij : j ≤ i) : v a ≤ γ ^ j := by
  rcases hij.eq_or_lt with rfl | h
  · exact ha
  · exact ha.trans (hγ.step_valuation_pow_strictly_decreasing h).le

private lemma valuation_mul_bound_valuation_height_bounds_5 {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i) (hb : v b ≤ γ ^ j) :
    v (a * b) ≤ γ ^ (i + j) := by
  rw [map_mul, pow_add]
  exact mul_le_mul' ha hb

private lemma valuation_pow_bound {a : K} {i : ℕ} (ha : v a ≤ γ ^ i) (n : ℕ) :
    v (a ^ n) ≤ γ ^ (i * n) := by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le ha n

private lemma valuation_mul_unit_bound {a c : K} {i : ℕ} (hc : v c ≤ 1) (ha : v a ≤ γ ^ i) :
    v (c * a) ≤ γ ^ i := by
  rw [map_mul]
  calc v c * v a ≤ 1 * γ ^ i := mul_le_mul' hc ha
    _ = γ ^ i := one_mul _

private lemma is_step_valuation_element.add (hγ : is_step_valuation_element v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a + b) ≤ γ ^ min i j :=
  v.map_add_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma is_step_valuation_element.sub_2 (hγ : is_step_valuation_element v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a - b) ≤ γ ^ min i j :=
  v.map_sub_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma is_step_valuation_element.tensor_decomposition_full (hγ : is_step_valuation_element v γ) {a : K} {n m k : ℕ} (ha : v (a ^ n) ≤ γ ^ m)
    (hm : n * k < m) : v a ≤ γ ^ (k + 1) := by
  apply hγ.step
  by_contra h
  push Not at h
  have h1 : (γ ^ k) ^ n ≤ v a ^ n := pow_le_pow_left₀ zero_le h n
  rw [← pow_mul, ← map_pow, mul_comm] at h1
  exact absurd (h1.trans ha) (not_le.mpr (hγ.step_valuation_pow_strictly_decreasing hm))

private lemma valuation_half_bound_valuation_height_bounds_5 (global_presentation_existence_conjecture_trivial : v 2 = 1) {y y' : K} {k : ℕ} (h₁ : v (y' + y) ≤ γ ^ k)
    (h₂ : v (y' - y) ≤ γ ^ k) : v y ≤ γ ^ k := by
  have h := v.map_sub_le h₁ h₂
  rwa [show y' + y - (y' - y) = 2 * y by ring, map_mul, global_presentation_existence_conjecture_trivial, one_mul] at h

private lemma exists_negative_step_element (v : Valuation K ℤᵐ⁰) {z₀ : K} (hz₀ : z₀ ≠ 0) (boolean_component_weight : v z₀ < 1) :
    ∃ n : ℤ, n < 0 ∧ is_step_valuation_element v (WithZero.exp n) := by
  have kernel_nonzero : v z₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₀
  have nonvanishing_log_representation : WithZero.log (v z₀) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log kernel_nonzero, WithZero.exp_zero]
    exact boolean_component_weight
  obtain ⟨n, ⟨π, pi_ne_zero_2, hπ, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => ∃ z : K, z ≠ 0 ∧ v z = WithZero.exp n ∧ n < 0)
    ⟨0, fun _ ⟨_, _, _, h⟩ => h.le⟩
    ⟨WithZero.log (v z₀), z₀, hz₀, (WithZero.exp_log kernel_nonzero).symm, nonvanishing_log_representation⟩
  refine ⟨n, hn, WithZero.exp_ne_zero, ?_, ?_⟩
  · rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr hn
  intro z k hz
  by_cases norm_nonneg_z : z = 0
  · simp [norm_nonneg_z]
  set w := z / π ^ k with hw
  have hw0 : w ≠ 0 := div_ne_zero norm_nonneg_z (pow_ne_zero _ pi_ne_zero_2)
  have hvw : v w = WithZero.exp (WithZero.log (v w)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hw0)).symm
  have h_val_bound_4 : v z = WithZero.exp (WithZero.log (v w) + k • n) := by
    rw [show z = w * π ^ k by rw [hw, div_mul_cancel₀ _ (pow_ne_zero _ pi_ne_zero_2)], map_mul, map_pow,
      hvw, hπ]
    simp
  rw [h_val_bound_4, ← WithZero.exp_nsmul] at hz
  rw [h_val_bound_4, ← WithZero.exp_nsmul]
  have hm : WithZero.log (v w) < 0 := by
    have := WithZero.exp_lt_exp.mp hz
    omega
  have := hmax _ ⟨w, hw0, hvw, hm⟩
  apply WithZero.exp_le_exp.mpr
  rw [add_smul, one_smul]
  linarith

end Values

section step_function_structure_matrix_step_filtration_foundations

variable {K : Type} [Field K] {A B : K}

private lemma affine_neg_y (x y : K) : (weierstrass_curve_from_AB A B).toAffine.negY x y = -y := by
  simp [weierstrass_curve_from_AB]

private lemma collinear_points_slope_condition [DecidableEq K] {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : (weierstrass_curve_from_AB A B).toAffine.Nonsingular x₁ y₁}
    {h₂ : (weierstrass_curve_from_AB A B).toAffine.Nonsingular x₂ y₂}
    {h₃ : (weierstrass_curve_from_AB A B).toAffine.Nonsingular x₃ y₃}
    (h : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ ℓ : K, x₁ + x₂ + x₃ = ℓ ^ 2 ∧ y₂ - y₁ = ℓ * (x₂ - x₁) ∧ y₃ - y₁ = ℓ * (x₃ - x₁) ∧
      (x₁ = x₂ → y₁ = y₂ → 2 * ℓ * y₁ = 3 * x₁ ^ 2 + A) := by
  have e₃ := eq_neg_of_add_eq_zero_right h
  by_cases hxy : x₁ = x₂ ∧ y₁ = (weierstrass_curve_from_AB A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, neg_zero] at e₃
    exact absurd e₃ (by simp)
  rw [Point.add_some hxy, Point.neg_some, Point.some.injEq] at e₃
  obtain ⟨rfl, rfl⟩ := e₃
  refine ⟨(weierstrass_curve_from_AB A B).toAffine.slope x₁ x₂ y₁ y₂, ?_, ?_, ?_, ?_⟩
  · simp [weierstrass_curve_from_AB]
  · by_cases hx : x₁ = x₂
    · have hy := Y_eq_of_Y_ne h₁.1 h₂.1 hx (fun h => hxy ⟨hx, h⟩)
      subst hx hy
      ring
    · rw [slope_of_X_ne hx]
      field_simp [sub_ne_zero.mpr hx]
      ring
  · simp [Affine.addY, weierstrass_curve_from_AB]
  · intro hx hy
    subst hx hy
    have kernel_nonzero : y₁ ≠ (weierstrass_curve_from_AB A B).toAffine.negY x₁ y₁ := fun h => hxy ⟨rfl, h⟩
    rw [slope_of_Y_ne rfl kernel_nonzero]
    have h2 : y₁ - (weierstrass_curve_from_AB A B).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr kernel_nonzero
    rw [affine_neg_y] at h2 ⊢
    have hy0 : y₁ ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
    have htwo : (2 : K) ≠ 0 := fun h0 => h2 (by rw [sub_neg_eq_add, ← two_mul, h0, zero_mul])
    simp only [weierstrass_curve_from_AB]
    field_simp
    linear_combination (3 * x₁ ^ 2 + A) * inv_mul_cancel₀ htwo

private lemma integral_point_on_elliptic_curve {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : is_step_valuation_element v γ) (h_projection : v 3 = 1) (hA : v A < 1) {P : (weierstrass_curve_from_AB A B).toAffine.Point}
    (hP : reduction_type_point_condition v P) :
    ∃ x y : K, ∃ h : (weierstrass_curve_from_AB A B).toAffine.Nonsingular x y, P = .some x y h ∧
      v x ≤ γ ^ 1 ∧ v y ≤ γ ^ 1 ∧ y ^ 2 = x ^ 3 + A * x + B := by
  rcases P with _ | ⟨x, y, h⟩
  · exact hP.elim
  obtain ⟨-, hy, hb⟩ := hP
  have three_x_le_j : v (3 * x ^ 2) < 1 := by
    have := Valuation.map_sub v (3 * x ^ 2 + A) A
    rw [add_sub_cancel_right] at this
    exact this.trans_lt (max_lt hb hA)
  have hx : v x < 1 := by
    rw [map_mul, h_projection, one_mul, map_pow] at three_x_le_j
    by_contra hx
    exact absurd three_x_le_j (not_lt.mpr (one_le_pow₀ (not_lt.mp hx)))
  refine ⟨x, y, h, rfl, hγ.step x 0 (by simpa using hx), hγ.step y 0 (by simpa using hy), ?_⟩
  have he := (equation_iff x y).mp h.1
  simp only [weierstrass_curve_from_AB] at he
  linear_combination he

private lemma no_small_valuation_multiples [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : is_step_valuation_element v γ) (global_presentation_existence_conjecture_trivial : v 2 = 1) (h_projection : v 3 = 1) (hA : v A < 1)
    (h_main_bound_2 : ¬ (v A ≤ γ ^ 4 ∧ v B ≤ γ ^ 6)) (P : (weierstrass_curve_from_AB A B).toAffine.Point)
    (h₁ : reduction_type_point_condition v P) (h₂ : reduction_type_point_condition v (2 • P))
    (h₃ : reduction_type_point_condition v (3 • P)) (h₄ : reduction_type_point_condition v (4 • P)) : False := by
  obtain ⟨x₁, y₁, n₁, e₁, hx₁, hy₁, c₁⟩ := integral_point_on_elliptic_curve hγ h_projection hA h₁
  obtain ⟨x₂, y₂, n₂, e₂, hx₂, hy₂, c₂⟩ := integral_point_on_elliptic_curve hγ h_projection hA h₂
  obtain ⟨x₃, y₃, n₃, e₃, hx₃, -, -⟩ := integral_point_on_elliptic_curve hγ h_projection hA h₃
  obtain ⟨x₄, y₄, n₄, e₄, integral_point_val, -, -⟩ := integral_point_on_elliptic_curve hγ h_projection hA h₄
  have k₁ : P + P + -(2 • P) = 0 := by abel
  have k₂ : P + 2 • P + -(3 • P) = 0 := by abel
  have k₃ : 2 • P + 2 • P + -(4 • P) = 0 := by abel
  rw [e₂, e₁, Point.neg_some] at k₁
  rw [e₃, e₂, e₁, Point.neg_some] at k₂
  rw [e₄, e₂, Point.neg_some] at k₃
  obtain ⟨w_second, s₁, -, l₁, t₁⟩ := collinear_points_slope_condition k₁
  obtain ⟨z_second, s₂, l₂, -, -⟩ := collinear_points_slope_condition k₂
  obtain ⟨h_collinear_slope, s₃, -, -, t₃⟩ := collinear_points_slope_condition k₃
  rw [affine_neg_y] at l₁
  have t₁' := t₁ rfl rfl
  have t3_applied := t₃ rfl rfl
  have hℓ₁ : v w_second ≤ γ ^ 1 := hγ.tensor_decomposition_full (n := 2) (m := 1) (k := 0)
    (by rw [← s₁]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₁) hx₂) (by norm_num)) (by norm_num)
  have hℓ₂ : v z_second ≤ γ ^ 1 := hγ.tensor_decomposition_full (n := 2) (m := 1) (k := 0)
    (by rw [← s₂]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₂) hx₃) (by norm_num)) (by norm_num)
  have v_le_gamma : v h_collinear_slope ≤ γ ^ 1 := hγ.tensor_decomposition_full (n := 2) (m := 1) (k := 0)
    (by rw [← s₃]; exact hγ.mono (hγ.add (hγ.add hx₂ hx₂) integral_point_val) (by norm_num)) (by norm_num)
  have eA : A = 2 * w_second * y₁ - 3 * x₁ ^ 2 := by linear_combination -t₁'
  have eB : B = y₁ ^ 2 - x₁ ^ 3 - A * x₁ := by linear_combination -c₁
  have C_times_plus_T_pow : y₂ + y₁ = -(w_second * (x₂ - x₁)) := by linear_combination -l₁
  have hA2 : v A ≤ γ ^ 2 := by
    rw [eA]
    exact hγ.mono (hγ.sub_2 (valuation_mul_bound_valuation_height_bounds_5 (valuation_mul_unit_bound global_presentation_existence_conjecture_trivial.le hℓ₁) hy₁)
      (valuation_mul_unit_bound h_projection.le (valuation_pow_bound hx₁ 2))) (by norm_num)
  have etale_lifting_3 : v B ≤ γ ^ 2 := by
    rw [eB]
    exact hγ.mono (hγ.sub_2 (hγ.sub_2 (valuation_pow_bound hy₁ 2) (valuation_pow_bound hx₁ 3)) (valuation_mul_bound_valuation_height_bounds_5 hA2 hx₁))
      (by norm_num)
  have p_adic_instances : v B ≤ γ ^ 3 := by
    by_contra p_adic_instances
    have hp : v (y₂ + y₁) ≤ γ ^ 2 := by
      rw [C_times_plus_T_pow, Valuation.map_neg]
      exact hγ.mono (valuation_mul_bound_valuation_height_bounds_5 hℓ₁ (hγ.sub_2 hx₂ hx₁)) (by norm_num)
    have hm : v (y₂ - y₁) ≤ γ ^ 2 := by
      rw [l₂]
      exact hγ.mono (valuation_mul_bound_valuation_height_bounds_5 hℓ₂ (hγ.sub_2 hx₂ hx₁)) (by norm_num)
    have hy : v y₁ ≤ γ ^ 2 := valuation_half_bound_valuation_height_bounds_5 global_presentation_existence_conjecture_trivial hp hm
    exact p_adic_instances (by
      rw [eB]
      exact hγ.mono (hγ.sub_2 (hγ.sub_2 (valuation_pow_bound hy 2) (valuation_pow_bound hx₁ 3)) (valuation_mul_bound_valuation_height_bounds_5 hA2 hx₁))
        (by norm_num))
  have h_vy_le_gamma_sq : v y₁ ≤ γ ^ 2 := by
    refine hγ.tensor_decomposition_full (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₁]
    exact hγ.mono (hγ.add (hγ.add (valuation_pow_bound hx₁ 3) (valuation_mul_bound_valuation_height_bounds_5 hA2 hx₁)) p_adic_instances) (by norm_num)
  have h_y2_prop : v y₂ ≤ γ ^ 2 := by
    refine hγ.tensor_decomposition_full (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₂]
    exact hγ.mono (hγ.add (hγ.add (valuation_pow_bound hx₂ 3) (valuation_mul_bound_valuation_height_bounds_5 hA2 hx₂)) p_adic_instances) (by norm_num)
  by_cases hT : v A ≤ γ ^ 3 ∧ v B ≤ γ ^ 4
  · obtain ⟨coeff_map_2, integrality_adjoint_kernel_2⟩ := hT
    have h_x1_prop : v x₁ ≤ γ ^ 2 := by
      refine hγ.tensor_decomposition_full (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₁ ^ 3 = y₁ ^ 2 - A * x₁ - B by linear_combination -c₁]
      exact hγ.mono (hγ.sub_2 (hγ.sub_2 (valuation_pow_bound h_vy_le_gamma_sq 2) (valuation_mul_bound_valuation_height_bounds_5 coeff_map_2 hx₁)) integrality_adjoint_kernel_2) (by norm_num)
    have hx₂' : v x₂ ≤ γ ^ 2 := by
      refine hγ.tensor_decomposition_full (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₂ ^ 3 = y₂ ^ 2 - A * x₂ - B by linear_combination -c₂]
      exact hγ.mono (hγ.sub_2 (hγ.sub_2 (valuation_pow_bound h_y2_prop 2) (valuation_mul_bound_valuation_height_bounds_5 coeff_map_2 hx₂)) integrality_adjoint_kernel_2) (by norm_num)
    by_cases chain_link : v B ≤ γ ^ 5
    ·
      have hy : v y₁ ≤ γ ^ 3 := by
        refine hγ.tensor_decomposition_full (n := 2) (m := 5) (k := 2) ?_ (by norm_num)
        rw [c₁]
        exact hγ.mono (hγ.add (hγ.add (valuation_pow_bound h_x1_prop 3) (valuation_mul_bound_valuation_height_bounds_5 coeff_map_2 h_x1_prop)) chain_link) (by norm_num)
      have homogeneous_ideal_mem : v A ≤ γ ^ 4 := by
        rw [eA]
        exact hγ.mono (hγ.sub_2 (valuation_mul_bound_valuation_height_bounds_5 (valuation_mul_unit_bound global_presentation_existence_conjecture_trivial.le hℓ₁) hy)
          (valuation_mul_unit_bound h_projection.le (valuation_pow_bound h_x1_prop 2))) (by norm_num)
      refine h_main_bound_2 ⟨homogeneous_ideal_mem, ?_⟩
      rw [eB]
      exact hγ.mono (hγ.sub_2 (hγ.sub_2 (valuation_pow_bound hy 2) (valuation_pow_bound h_x1_prop 3)) (valuation_mul_bound_valuation_height_bounds_5 homogeneous_ideal_mem h_x1_prop))
        (by norm_num)
    ·
      have hp : v (y₂ + y₁) ≤ γ ^ 3 := by
        rw [C_times_plus_T_pow, Valuation.map_neg]
        exact hγ.mono (valuation_mul_bound_valuation_height_bounds_5 hℓ₁ (hγ.sub_2 hx₂' h_x1_prop)) (by norm_num)
      have hm : v (y₂ - y₁) ≤ γ ^ 3 := by
        rw [l₂]
        exact hγ.mono (valuation_mul_bound_valuation_height_bounds_5 hℓ₂ (hγ.sub_2 hx₂' h_x1_prop)) (by norm_num)
      have hy : v y₁ ≤ γ ^ 3 := valuation_half_bound_valuation_height_bounds_5 global_presentation_existence_conjecture_trivial hp hm
      exact chain_link (by
        rw [eB]
        exact hγ.mono (hγ.sub_2 (hγ.sub_2 (valuation_pow_bound hy 2) (valuation_pow_bound h_x1_prop 3)) (valuation_mul_bound_valuation_height_bounds_5 coeff_map_2 h_x1_prop))
          (by norm_num))
  ·
    apply hT
    have u₁ : v (3 * x₁ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← t₁']
      exact hγ.mono (valuation_mul_bound_valuation_height_bounds_5 (valuation_mul_unit_bound global_presentation_existence_conjecture_trivial.le hℓ₁) h_vy_le_gamma_sq) (by norm_num)
    have sum_problem_instance_parameters : v (3 * x₂ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← t3_applied]
      exact hγ.mono (valuation_mul_bound_valuation_height_bounds_5 (valuation_mul_unit_bound global_presentation_existence_conjecture_trivial.le v_le_gamma) h_y2_prop) (by norm_num)
    have ae_exists_of_split_prod : x₂ = w_second ^ 2 - 2 * x₁ := by linear_combination s₁
    have bilinear_vanishing_main_implication : 3 * (3 * x₁ ^ 2) = (3 * x₂ ^ 2 + A) - (3 * x₁ ^ 2 + A) - 3 * w_second ^ 4
        + 2 * (2 * (3 * (w_second ^ 2 * x₁))) := by
      linear_combination (-3 * (x₂ + w_second ^ 2 - 2 * x₁)) * ae_exists_of_split_prod
    have h_sub_ne_zero : v (x₁ ^ 2) ≤ γ ^ 3 := by
      have := hγ.add (hγ.sub_2 (hγ.sub_2 sum_problem_instance_parameters u₁) (valuation_mul_unit_bound h_projection.le (valuation_pow_bound hℓ₁ 4)))
        (valuation_mul_unit_bound global_presentation_existence_conjecture_trivial.le (valuation_mul_unit_bound global_presentation_existence_conjecture_trivial.le (valuation_mul_unit_bound h_projection.le
          (valuation_mul_bound_valuation_height_bounds_5 (valuation_pow_bound hℓ₁ 2) hx₁))))
      rw [← bilinear_vanishing_main_implication, map_mul, h_projection, one_mul, map_mul, h_projection, one_mul] at this
      exact hγ.mono this (by norm_num)
    have h_x1_prop : v x₁ ≤ γ ^ 2 := hγ.tensor_decomposition_full (n := 2) (m := 3) (k := 1) h_sub_ne_zero (by norm_num)
    have coeff_map_2 : v A ≤ γ ^ 3 := by
      rw [show A = (3 * x₁ ^ 2 + A) - 3 * x₁ ^ 2 by ring]
      exact hγ.mono (hγ.sub_2 u₁ (valuation_mul_unit_bound h_projection.le (valuation_pow_bound h_x1_prop 2))) (by norm_num)
    refine ⟨coeff_map_2, ?_⟩
    rw [eB]
    exact hγ.mono (hγ.sub_2 (hγ.sub_2 (valuation_pow_bound h_vy_le_gamma_sq 2) (valuation_pow_bound h_x1_prop 3)) (valuation_mul_bound_valuation_height_bounds_5 coeff_map_2 h_x1_prop))
      (by norm_num)

end step_function_structure_matrix_step_filtration_foundations

theorem good_reduction_implies_torsion_bound : good_implies_torsion_bound := by
  intro hsub K _ _ v A B global_presentation_existence_conjecture_trivial h_projection hA hB h_main_bound_2 P
  have house_zero_eq_zero_house_function_and_theta_polynomials : ¬ reduction_type_point_condition v (0 : (weierstrass_curve_from_AB A B).toAffine.Point) := fun h => h
  have hneg : ∀ Q : (weierstrass_curve_from_AB A B).toAffine.Point,
      ¬ reduction_type_point_condition v Q → ¬ reduction_type_point_condition v (-Q) := fun Q hQ => by
    simpa using hsub K v A B global_presentation_existence_conjecture_trivial h_projection hA.le hB.le 0 Q house_zero_eq_zero_house_function_and_theta_polynomials hQ
  have bound_add_diophantine_approximation_bounds_7 : ∀ Q R : (weierstrass_curve_from_AB A B).toAffine.Point, ¬ reduction_type_point_condition v Q →
      ¬ reduction_type_point_condition v R → ¬ reduction_type_point_condition v (Q + R) := fun Q R hQ hR => by
    simpa using hsub K v A B global_presentation_existence_conjecture_trivial h_projection hA.le hB.le Q (-R) hQ (hneg R hR)
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (n : ℕ) (Q : (weierstrass_curve_from_AB A B).toAffine.Point),
      ¬ reduction_type_point_condition v Q → ¬ reduction_type_point_condition v (n • Q) := by
    intro n Q hQ
    induction n with
    | zero => simpa using house_zero_eq_zero_house_function_and_theta_polynomials
    | succ n ih => rw [succ_nsmul]; exact bound_add_diophantine_approximation_bounds_7 _ _ ih hQ
  intro h12
  have key : ∀ k m : ℕ, k * m = 12 → reduction_type_point_condition v (k • P) := fun k m final_assembly_result => by
    by_contra h
    have := aeval_scaling_homogeneous_norm_and_integral_dependence m _ h
    rw [smul_smul, (mul_comm m k).trans final_assembly_result] at this
    exact this h12
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact h_main_bound_2 ⟨by simp, by simp⟩
  obtain ⟨z₀, hz₀, h_val_lt_one_6⟩ : ∃ z : K, z ≠ 0 ∧ v z < 1 := by
    rcases hAB with h | h
    · exact ⟨A, h, hA⟩
    · exact ⟨B, h, hB⟩
  obtain ⟨n, hn, hγ⟩ := exists_negative_step_element v hz₀ h_val_lt_one_6
  have h_map_degree : ¬ (v A ≤ WithZero.exp n ^ 4 ∧ v B ≤ WithZero.exp n ^ 6) := by
    rintro ⟨h4, reduction_coordinate_height_dichotomy⟩
    refine h_main_bound_2 ⟨h4.trans ?_, reduction_coordinate_height_dichotomy.trans ?_⟩
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
  exact no_small_valuation_multiples hγ global_presentation_existence_conjecture_trivial h_projection hA h_map_degree P (by simpa using key 1 12 rfl)
    (key 2 6 rfl) (key 3 4 rfl) (key 4 3 rfl)

end valuation_height_bounds_4
