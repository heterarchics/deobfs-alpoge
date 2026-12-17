module
public import Proofs.lattice_point_conjectures
import Proofs.mv_polynomial_l1_norm

public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data bounded_height_framework.divisor_bound_lattice_geometry.pair_nonvanishing_indexed_family bounded_height_framework.divisor_bound_lattice_geometry.pair_with_step_bound

namespace ball_containment_properties
open bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height

theorem of_variable_ball_containment_properties {σ : Type} {k : ℕ} (hk : 1 ≤ k) (a : σ) : main_estimates_and_descent k (X a : MvPolynomial σ ℤ) :=
  integrality_degree_monotone_polynomial_homogenization_lift hk (X_var a)

theorem pred_holds_for_one {σ : Type} (k : ℕ) : main_estimates_and_descent k (1 : MvPolynomial σ ℤ) := by
  simpa using int_coeff_bounded (σ := σ) (g := k) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem diff_divisibility_increment {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact add_height_succ hP (neg_height hQ)

theorem sum_of_squares_minus_linear {σ : Type} (a b d e : σ) :
    main_estimates_and_descent 5 (X a ^ 2 + X b ^ 2 + X d ^ 2 - X e : MvPolynomial σ ℤ) :=
  diff_divisibility_increment (add_height_succ (integrality_degree_monotone_polynomial_homogenization_lift (by norm_num) (add_height_succ (pow_height_mul (X_var a) 2)
    (pow_height_mul (X_var b) 2))) (integrality_degree_monotone_polynomial_homogenization_lift (by norm_num) (pow_height_mul (X_var d) 2)))
    (of_variable_ball_containment_properties (by norm_num) e)

theorem linear_combination_ball_containment_properties {σ : Type} (a b d : σ) : main_estimates_and_descent 5 (X a - X b + X d : MvPolynomial σ ℤ) :=
  integrality_degree_monotone_polynomial_homogenization_lift (by norm_num) (add_height_succ (diff_divisibility_increment (of_variable_ball_containment_properties le_rfl a) (of_variable_ball_containment_properties le_rfl b))
    (of_variable_ball_containment_properties (by norm_num) d))

theorem linear_minus_const {σ : Type} (a b : σ) : main_estimates_and_descent 5 (X a - X b - 1 : MvPolynomial σ ℤ) :=
  integrality_degree_monotone_polynomial_homogenization_lift (by norm_num) (diff_divisibility_increment (diff_divisibility_increment (of_variable_ball_containment_properties le_rfl a) (of_variable_ball_containment_properties le_rfl b))
    (pred_holds_for_one 2))

theorem linear_plus_const {σ : Type} (a b d : σ) : main_estimates_and_descent 5 (X a - X b + X d - 1 : MvPolynomial σ ℤ) :=
  integrality_degree_monotone_polynomial_homogenization_lift (by norm_num) (diff_divisibility_increment (add_height_succ (diff_divisibility_increment (of_variable_ball_containment_properties le_rfl a)
    (of_variable_ball_containment_properties le_rfl b)) (of_variable_ball_containment_properties (by norm_num) d)) (pred_holds_for_one 3))

theorem family_2 (c : Fin 3) (i : Fin 10) : main_estimates_and_descent 5 (polynomial_system c i) := by
  fin_cases i
  · simp only [polynomial_system, Fin.zero_eta, Matrix.cons_val]; exact sum_of_squares_minus_linear _ _ _ _
  · simp only [polynomial_system, Fin.mk_one, Matrix.cons_val]; exact linear_combination_ball_containment_properties _ _ _
  · simp only [polynomial_system, Fin.reduceFinMk, Matrix.cons_val]; exact linear_combination_ball_containment_properties _ _ _
  · simp only [polynomial_system, Fin.reduceFinMk, Matrix.cons_val]; exact linear_combination_ball_containment_properties _ _ _
  · simp only [polynomial_system, Fin.reduceFinMk, Matrix.cons_val]; exact linear_minus_const _ _
  · simp only [polynomial_system, Fin.reduceFinMk, Matrix.cons_val]; exact linear_minus_const _ _
  · simp only [polynomial_system, Fin.reduceFinMk, Matrix.cons_val]; exact linear_minus_const _ _
  · simp only [polynomial_system, Fin.reduceFinMk, Matrix.cons_val]; exact linear_plus_const _ _ _
  · simp only [polynomial_system, Fin.reduceFinMk, Matrix.cons_val]; exact linear_plus_const _ _ _
  · simp only [polynomial_system, Fin.reduceFinMk, Matrix.cons_val]; exact linear_plus_const _ _ _


theorem coordinate_bound_by_sqrt_m {m : ℕ} {x : Fin 3 → ℤ} (hx : squared_norm x = m) (i : Fin 3) : |(x i : ℝ)| ≤ √(m : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h : ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) = m := by
    have := congrArg (fun n : ℤ => (n : ℝ)) hx
    simp only [squared_norm, dotProduct, Fin.sum_univ_three, Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    rw [← this]; ring
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0 : ℝ), sq_nonneg (x 1 : ℝ), sq_nonneg (x 2 : ℝ)]

theorem logHeight_bound_by_abs {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (hn : |(n : ℝ)| ≤ B) :
    Height.logHeight₁ (n : ℚ) ≤ Real.log B := by
  rw [Rat.logHeight₁_eq_log_max]
  simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
  exact Real.log_le_log (by positivity) (max_le hn hB)

theorem sum_logHeight_bound {m : ℕ} (hm : 1 ≤ m) {x₀ : Fin 3 → ℤ} (h : ∀ i, |(x₀ i : ℝ)| ≤ √(m : ℝ)) :
    ∑ j, Height.logHeight₁ (parameter_vector m x₀ j) ≤ 5 / 2 * Real.log m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm'
  have nonvanishing_log_representation : Real.log √(m : ℝ) = Real.log m / 2 := Real.log_sqrt (by positivity)
  have h0 : Height.logHeight₁ ((m : ℤ) : ℚ) ≤ Real.log m :=
    logHeight_bound_by_abs hm' (by simp)
  simp only [Fin.sum_univ_four, parameter_vector, Matrix.cons_val]
  have e : ((m : ℚ)) = ((m : ℤ) : ℚ) := by simp
  rw [e]
  have h1 := logHeight_bound_by_abs hs (h 0)
  have h2 := logHeight_bound_by_abs hs (h 1)
  have h3 := logHeight_bound_by_abs hs (h 2)
  linarith

theorem key_inequality_delta {δ L H box_dim g A : ℝ} (hδ : 0 < δ) (delta_bound_2 : δ ≤ 1 / 4) (hA : 0 ≤ A) (hL : 4 + 4 * A ≤ δ * L)
    (hg : 40 ≤ (g + 1) * δ) (h_alg_indep_apply : 0 ≤ H) (hH : H ≤ 5 / 2 * L) (h_log_height_nonneg_2 : 0 ≤ box_dim) (hX : box_dim ≤ L / 2 + 3 / 4) :
    1 / (g + 1) * (H + 12 * box_dim) + A < L / 2 - 2 * ((1 / 4 - δ) * L) - 1 := by
  have hg1 : 0 < g + 1 := by
    by_contra h; push Not at h; nlinarith
  have log_height_division_bound : 1 / (g + 1) ≤ δ / 40 := by
    rw [div_le_div_iff₀ hg1 (by norm_num)]; linarith
  have hB : 0 ≤ H + 12 * box_dim := by positivity
  have l_pos : 0 ≤ L := by
    by_contra h; push Not at h; nlinarith
  calc 1 / (g + 1) * (H + 12 * box_dim) + A ≤ δ / 40 * (H + 12 * box_dim) + A := by
        gcongr
    _ ≤ δ / 40 * (17 / 2 * L + 9) + A := by
        have : H + 12 * box_dim ≤ 17 / 2 * L + 9 := by linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ δ / 40)
        linarith
    _ < L / 2 - 2 * ((1 / 4 - δ) * L) - 1 := by nlinarith

theorem abs_d_bound_by_power {m δ d : ℝ} (hm : 0 < m) (h : d ^ 4 * m ^ (4 * δ) ≤ m) :
    |d| ≤ m ^ (1 / 4 - δ) := by
  have hδ : 0 < m ^ δ := Real.rpow_pos_of_pos hm δ
  have h4 : m ^ (4 * δ) = (m ^ δ) ^ 4 := by
    rw [show (4 : ℝ) * δ = δ * ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast hm.le]
  have hq : m = (m ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_mul_natCast hm.le]; norm_num
  have hsplit : m ^ (1 / 4 : ℝ) = m ^ (1 / 4 - δ) * m ^ δ := by
    rw [← Real.rpow_add hm]; norm_num
  have hp : (|d| * m ^ δ) ^ 4 ≤ (m ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [mul_pow, ← hq, ← h4, pow_abs, abs_of_nonneg (by positivity)]; exact h
  have hle : |d| * m ^ δ ≤ m ^ (1 / 4 : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hp
  rw [hsplit] at hle
  exact le_of_mul_le_mul_right hle hδ

theorem integer_d_is_zero {m δ : ℝ} {d : ℤ} (hm : 1 < m) (hδ : 1 / 4 < δ)
    (h : (d : ℝ) ^ 4 * m ^ (4 * δ) ≤ m) : d = 0 := by
  by_contra hd
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := by
    calc (1 : ℝ) ≤ |(d : ℝ)| ^ 4 := one_le_pow₀ h1
      _ = (d : ℝ) ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  have h3 : m < m ^ (4 * δ) := by
    conv_lhs => rw [← Real.rpow_one m]
    exact Real.rpow_lt_rpow_of_exponent_lt hm (by linarith)
  have h4 : 0 < m ^ (4 * δ) := by positivity
  nlinarith

theorem sqrt_plus_one_power_bound {m : ℕ} (hm : 1 ≤ m) {δ N : ℝ} (hN1 : 1 ≤ N) (hN : 1 / N ≤ δ) :
    (√(m : ℝ) + 1) ^ (1 / N) ≤ 2 * (m : ℝ) ^ (δ / 2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm'
  have valuation_bound_submodule_2 : 0 ≤ 1 / N := by positivity
  calc (√(m : ℝ) + 1) ^ (1 / N) ≤ (2 * √(m : ℝ)) ^ (1 / N) :=
        Real.rpow_le_rpow (by positivity) (by linarith) valuation_bound_submodule_2
    _ = 2 ^ (1 / N) * √(m : ℝ) ^ (1 / N) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ (1 : ℝ) * √(m : ℝ) ^ δ :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one (by linarith)).2 hN1))
          (Real.rpow_le_rpow_of_exponent_le hs hN) (by positivity) (by positivity)
    _ = 2 * (m : ℝ) ^ (δ / 2) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf

theorem linear_times_power_le_power {m K δ : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hm : (6 * K + 6) ^ (2 / δ) ≤ m) :
    6 * K * m ^ (δ / 2) ≤ m ^ δ := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hbase : 6 * K + 6 ≤ m ^ (δ / 2) := by
    calc 6 * K + 6 = ((6 * K + 6) ^ (2 / δ)) ^ (δ / 2) := by
          rw [← Real.rpow_mul (by positivity)]; field_simp; simp
      _ ≤ m ^ (δ / 2) := Real.rpow_le_rpow (by positivity) hm (by positivity)
  have hsq : m ^ δ = m ^ (δ / 2) * m ^ (δ / 2) := by
    rw [← Real.rpow_add hm0]; ring_nf
  have hp : 0 < m ^ (δ / 2) := by positivity
  rw [hsq]; nlinarith

theorem shift_map_injective (c : Fin 3) (x₀ : Fin 3 → ℤ) : Function.Injective fun x => evaluation_vector_lattice_point_cardinality_bounds c x x₀ := by
  intro x y h
  funext i
  have h4 := congrFun h (.inr 4)
  have h5 := congrFun h (.inr 5)
  have reduction_coordinate_height_dichotomy := congrFun h (.inr 6)
  simp only [evaluation_vector_lattice_point_cardinality_bounds, Sum.elim_inr, Matrix.cons_val] at h4 h5 reduction_coordinate_height_dichotomy
  fin_cases i <;> simp <;> omega

theorem shift_map_bound {c : Fin 3} {x x₀ : Fin 3 → ℤ} {B : ℝ} (hx : ∀ i, |(x i : ℝ)| ≤ B)
    (hd : ∀ i, |(x i : ℝ) - x₀ i| ≤ B) (l : Fin 2 ⊕ Fin 10) : |(evaluation_vector_lattice_point_cardinality_bounds c x x₀ l : ℝ)| ≤ B + 1 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx 0)
  rcases l with a | k
  · simp only [evaluation_vector_lattice_point_cardinality_bounds, Sum.elim_inl]; linarith [hx (pair_index_map_lattice_point_cardinality_bounds c a)]
  · have e1 := fun i => (abs_add_le (x i : ℝ) 1).trans_eq (by rw [abs_one])
    have e2 := fun i => (abs_add_le ((x i : ℝ) - x₀ i) 1).trans_eq (by rw [abs_one])
    fin_cases k <;> simp [evaluation_vector_lattice_point_cardinality_bounds] <;> first
      | linarith [hx c] | linarith [hd 0] | linarith [hd 1] | linarith [hd 2]
      | linarith [hx 0, e1 0] | linarith [hx 1, e1 1] | linarith [hx 2, e1 2]
      | linarith [hd 0, e2 0] | linarith [hd 1, e2 1] | linarith [hd 2, e2 2]

theorem g_delta_lower_bound_at_quarter {δ : ℝ} (delta_bound_2 : δ ≤ 1 / 4) : 40 / δ ≤ (base_threshold δ : ℝ) := by
  unfold base_threshold
  rw [min_eq_left delta_bound_2]
  push_cast
  linarith [Nat.le_ceil (40 / δ)]

theorem zero_set_card_bound {G : ℕ → ℕ} (fibre : unconditional_height_bound_implicit_height_bound_framework G) (to_multilinear_map : bounded_counting_function G) (count : main_counting_proposition)
    (vertical : existence_conjecture) (score : evaluation_vector_indices) (forall_transfer : polynomial_degree_leading_coeff) (ker_eval_power_saturation : sphere_polynomial_ideal)
    {δ : ℝ} (hδ : 0 < δ) (delta_bound_2 : δ ≤ 1 / 4) {m : ℕ} (hm : 1 ≤ m)
    (nonvanishing_log_representation : (4 + 4 * (G (base_threshold δ + 1) : ℝ)) / δ ≤ Real.log m) {S : Finset (Fin 3 → ℤ)}
    (hS : ∀ x ∈ S, squared_norm x = m ∧ vector_gcd x = 1) {x₀ : Fin 3 → ℤ} (hx₀ : x₀ ∈ S)
    (hdiff : ∀ x ∈ S, ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ (m : ℝ) ^ (1 / 4 - δ)) (c : Fin 3) :
    ((S.filter fun x => ∀ i, |x i| ≤ |x c|).card : ℝ) ≤
      2 * G (G (base_threshold δ) + base_threshold δ) * (m : ℝ) ^ (δ / 2) := by
  set g := base_threshold δ with def_g_def
  have h_iterate_bound_11 : 40 ≤ g := by rw [def_g_def]; unfold base_threshold; omega
  have hg : 40 / δ ≤ (g : ℝ) := g_delta_lower_bound_at_quarter delta_bound_2
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hs : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm'
  have rho_cont_diff : 1 ≤ (m : ℝ) ^ (1 / 4 - δ) := Real.one_le_rpow hm' (by linarith)
  have term_yproqc : (m : ℝ) ^ (1 / 4 - δ) ≤ √(m : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hm' (by linarith)
  have hT := count G G fibre to_multilinear_map g 2 10 (Fin 4) (polynomial_system c) (parameter_vector m x₀) (√(m : ℝ) + 1)
    ((S.filter fun x => ∀ i, |x i| ≤ |x c|).image fun x => evaluation_vector_lattice_point_cardinality_bounds c x x₀) (by simp; omega)
    (fun i => integrality_degree_monotone_polynomial_homogenization_lift (by omega) (family_2 c i)) (by linarith) ?coords ?vert ?frames
    (fun H hH _ => ⟨ker_eval_power_saturation c m x₀ H hH, fun _ _ _ => forall_transfer c m x₀ H _⟩)
  case coords =>
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    intro x hx l
    refine shift_map_bound (fun i => coordinate_bound_by_sqrt_m (hS x hx.1).1 i) (fun i => ?_) l
    have := hdiff x hx.1 i
    push_cast at this
    linarith
  case vert =>
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    intro x hx
    refine vertical c m x x₀ (hS x hx.1).1 fun h0 => ?_
    have hx0 : x = 0 := funext fun i => by
      have := hx.2 i
      rw [h0, abs_zero] at this
      exact abs_nonpos_iff.1 this
    have := (hS x hx.1).1
    rw [hx0] at this
    simp [squared_norm] at this
    omega
  case frames =>
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    intro x hx v boolean_component_weight
    obtain ⟨I, b, h1, h2, h3⟩ := score c m x x₀ _ (by omega) rho_cont_diff (hS x hx.1).1 (hS x hx.1).2 hx.2
      (hdiff x hx.1) v boolean_component_weight
    refine ⟨I, b, h1, h2, lt_of_lt_of_le ?_ h3⟩
    rw [Real.log_rpow hm0]
    unfold height_threshold_prime_ideal_dimension_extension
    have hH := sum_logHeight_bound hm fun i => coordinate_bound_by_sqrt_m (hS x₀ hx₀).1 i
    have h_alg_indep_apply : 0 ≤ ∑ j, Height.logHeight₁ (parameter_vector m x₀ j) :=
      Finset.sum_nonneg fun j _ => Height.zero_le_logHeight₁ _
    have h_log_height_nonneg_2 : 0 ≤ Real.log (√(m : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hX : Real.log (√(m : ℝ) + 1) ≤ Real.log m / 2 + 3 / 4 := by
      calc Real.log (√(m : ℝ) + 1) ≤ Real.log (2 * √(m : ℝ)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log m / 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt hm0.le]
        _ ≤ Real.log m / 2 + 3 / 4 := by linarith [Real.log_two_lt_d9]
    have h_g_delta_bound : 40 ≤ ((g : ℝ) + 1) * δ := by
      have := (div_le_iff₀ hδ).1 hg
      nlinarith
    have hL : 4 + 4 * (G (g + 1) : ℝ) ≤ δ * Real.log m := by
      have := (div_le_iff₀ hδ).1 nonvanishing_log_representation
      linarith
    have := key_inequality_delta hδ delta_bound_2 (Nat.cast_nonneg _) hL h_g_delta_bound h_alg_indep_apply hH h_log_height_nonneg_2 hX
    push_cast
    norm_num at this ⊢
    linarith
  rw [Finset.card_image_of_injective _ (shift_map_injective c x₀)] at hT
  have hN1 : 1 ≤ (G g : ℝ) + g + 1 := by
    have := (Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)
    have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  have hN : 1 / ((G g : ℝ) + g + 1) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hδ).1 hg
    nlinarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
  calc _ ≤ _ := hT
    _ ≤ (G (G g + g) : ℝ) * (2 * (m : ℝ) ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left (sqrt_plus_one_power_bound hm hN1 hN) (Nat.cast_nonneg _)
    _ = 2 * G (G g + g) * (m : ℝ) ^ (δ / 2) := by ring

end ball_containment_properties

open ball_containment_properties in
theorem main_conjecture_holds_lattice_point_cardinality_bounds : ball_containment_properties := by
  intro G _ fibre to_multilinear_map count vertical score forall_transfer ker_eval_power_saturation δ hδ m hm S hS hdiff
  set a := (4 + 4 * (G (base_threshold δ + 1) : ℝ)) / min δ (1 / 4) with ha
  have exists_orthogonal_nilpotent_element : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  have ha0 : 0 < a := by positivity
  have hcast : Real.exp a + ((6 * G (G (base_threshold δ) + base_threshold δ) + 6 : ℕ) : ℝ) ^ (2 / δ) ≤ m := by
    have h := (Nat.cast_le (α := ℝ)).2 hm
    unfold growth_bound_lattice_point_cardinality_bounds at h
    push_cast at h
    have h1 := Nat.le_ceil (Real.exp a)
    have h2 := Nat.le_ceil (((6 * G (G (base_threshold δ) + base_threshold δ) + 6 : ℕ) : ℝ) ^ (2 / δ))
    push_cast at h1 h2 ⊢
    linarith
  have h_nonneg_pow : 0 ≤ ((6 * G (G (base_threshold δ) + base_threshold δ) + 6 : ℕ) : ℝ) ^ (2 / δ) := by positivity
  have exp_nilpotent_intertiner : Real.exp a ≤ m := by linarith
  have hm1 : (1 : ℝ) < m := lt_of_lt_of_le (Real.one_lt_exp_iff.2 ha0) exp_nilpotent_intertiner
  have hm0 : 0 < (m : ℝ) := by linarith
  by_cases delta_bound_2 : δ ≤ 1 / 4
  · rw [min_eq_left delta_bound_2] at ha
    have nonvanishing_log_representation : a ≤ Real.log m := by
      rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) exp_nilpotent_intertiner
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp; positivity
    have hd : ∀ x ∈ S, ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ (m : ℝ) ^ (1 / 4 - δ) := fun x hx i =>
      abs_d_bound_by_power hm0 (hdiff x hx x₀ hx₀ i)
    have hcover : S ⊆ Finset.univ.biUnion fun c => S.filter fun x => ∀ i, |x i| ≤ |x c| := by
      intro x hx
      obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨c, hx, fun i => hc i (Finset.mem_univ i)⟩
    have hcard : (S.card : ℝ) ≤ ∑ c : Fin 3, ((S.filter fun x => ∀ i, |x i| ≤ |x c|).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hK := linear_times_power_le_power (m := (m : ℝ)) hδ (Nat.cast_nonneg (G (G (base_threshold δ) + base_threshold δ)))
      (by push_cast at hcast ⊢; linarith [Real.exp_pos a])
    calc (S.card : ℝ) ≤ ∑ c : Fin 3, ((S.filter fun x => ∀ i, |x i| ≤ |x c|).card : ℝ) := hcard
      _ ≤ ∑ _c : Fin 3, 2 * (G (G (base_threshold δ) + base_threshold δ) : ℝ) * (m : ℝ) ^ (δ / 2) :=
          Finset.sum_le_sum fun c _ => zero_set_card_bound fibre to_multilinear_map count vertical score forall_transfer ker_eval_power_saturation hδ delta_bound_2
            (by exact_mod_cast hm1.le) (by rw [← ha]; exact nonvanishing_log_representation) hS hx₀ hd c
      _ = 6 * (G (G (base_threshold δ) + base_threshold δ) : ℝ) * (m : ℝ) ^ (δ / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (m : ℝ) ^ δ := hK
  · push Not at delta_bound_2
    have house_one_le_one_house_function_and_theta_polynomials : S.card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx y hy => funext fun i => ?_
      have h0 : x i - y i = 0 := integer_d_is_zero hm1 delta_bound_2 (hdiff x hx y hy i)
      omega
    calc (S.card : ℝ) ≤ 1 := by exact_mod_cast house_one_le_one_house_function_and_theta_polynomials
      _ ≤ (m : ℝ) ^ δ := Real.one_le_rpow hm1.le hδ.le

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
