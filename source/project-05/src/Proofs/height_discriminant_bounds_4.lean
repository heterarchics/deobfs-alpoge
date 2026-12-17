import Proofs.diophantine_height_resolution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace height_place_norm_bounds

variable {F : Type} [Field F] [NumberField F]

theorem discriminant_log_bound_at_least_one_height_bound_monomial_system (F : Type) [Field F] [NumberField F] : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discr_log_bound_height_bound_monomial_system
  linarith

theorem triple_linear_bound_by_auxiliary_function (d q r : ℕ) : 3 * d + 2 * q + 2 ≤ combined_degree_bound_root_height_bounds_3 d q r := by
  unfold combined_degree_bound_root_height_bounds_3
  have h1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : d + q + 2 ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by nlinarith
  have h4 : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 = 100 * ((q + 1) ^ 3 * (d + q + 2) ^ 2) := by ring
  omega

theorem upper_and_lower_bound_with_L_B (d q r : ℕ) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    (d : ℝ) * L + Real.log (2 * ((d : ℝ) + q + 1)) < combined_degree_bound_root_height_bounds_3 d q r * (L + B) ∧
      L ≤ combined_degree_bound_root_height_bounds_3 d q r * (L + B) := by
  have hn : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hc : (3 * d + 2 * q + 2 : ℝ) ≤ combined_degree_bound_root_height_bounds_3 d q r := by exact_mod_cast triple_linear_bound_by_auxiliary_function d q r
  have supported_by_k : (3 * d + 2 * q + 2 : ℝ) * L ≤ combined_degree_bound_root_height_bounds_3 d q r * L :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h_nonvanishing_11 : (combined_degree_bound_root_height_bounds_3 d q r : ℝ) * L ≤ combined_degree_bound_root_height_bounds_3 d q r * (L + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hL' : 0 ≤ ((d : ℝ) + q + 1) * (L - 1) := mul_nonneg (by positivity) (by linarith)
  constructor <;> nlinarith

theorem height_as_sum_over_infinite_places (x : 𝓞 F) (hx : x ≠ 0) :
    place_weight_place_norm_weight_bound x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  unfold place_weight_place_norm_weight_bound
  rw [e, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx').ne')]
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]

theorem finite_place_log_norm_bounded_by_algebraic_norm (x : 𝓞 F) : place_weight_place_norm_weight_bound x ≤ bounded_height_framework.negation_vector (Algebra.norm ℤ x) := by
  unfold place_weight_place_norm_weight_bound bounded_height_framework.negation_vector
  rcases eq_or_ne (Algebra.norm ℤ x) 0 with h | h
  · simp [h]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem height_pow_mul (x : 𝓞 F) (k : ℕ) : place_weight_place_norm_weight_bound (x ^ k) = k * place_weight_place_norm_weight_bound x := by
  unfold place_weight_place_norm_weight_bound
  rw [map_pow, Int.cast_pow, abs_pow, Real.log_pow]

variable {q r : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : number_field_data_structure_height_bound_framework_4 F r}

theorem numerator_nonzero_height_place_norm_bounds (hR : R.good_function_structure_probabilistic_independence_bounds q G a b B) : R.power_param ≠ 0 := by
  have H_product_rule : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro hp
    have hs := hR.split
    rw [hp, zero_mul] at hs
    exact mul_ne_zero (by exact_mod_cast hR.nonzero_bounds.2.1) hR.nonzero_iff_nonvanishing hs
  intro h0
  unfold number_field_data_structure_height_bound_framework_4.power_param at h0
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
  have hex : ex r j - 1 ≠ 0 := by
    intro he
    rw [he, pow_zero] at hj
    exact one_ne_zero hj
  have valuation_bound_estimate_discriminant_solution_decomposition : R.part j = 0 := pow_eq_zero_iff hex |>.mp hj
  exact H_product_rule (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [valuation_bound_estimate_discriminant_solution_decomposition, zero_pow (by omega)]))

theorem height_bound_with_nonzero_num (hR : R.good_function_structure_probabilistic_independence_bounds q G a b B) (hnum : R.num ≠ 0) :
    finrank ℚ F * (diophantine_approximation_height_bounds.ht ((a : F) / b) - finrank ℚ F * discr_log_bound_height_bound_monomial_system F - Real.log (2 * (finrank ℚ F + q + 1))) ≤
      place_weight_place_norm_weight_bound R.num := by
  have h_nonzero_conductor : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hs := Finset.sum_le_sum fun (w : InfinitePlace F) (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hR.h_place_bound_3 w) (Nat.cast_nonneg (α := ℝ) w.mult)
  rw [← Finset.sum_mul, h_nonzero_conductor] at hs
  rw [height_as_sum_over_infinite_places _ hnum]
  exact hs

end height_place_norm_bounds

open height_place_norm_bounds in
theorem main_theorem_46 : height_place_norm_bounds := by
  intro hc F _ _ q r K' G B a b R _ _ hB hR hh
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlt, h_covering_condition⟩ := upper_and_lower_bound_with_L_B (finrank ℚ F) q r (discr_log_bound_height_bound_monomial_system F) B (discriminant_log_bound_at_least_one_height_bound_monomial_system F) hB
  have hnum : R.num ≠ 0 := by
    intro h0
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hw := hR.h_place_bound_3 w
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  have cl_plus_aj_bound := numerator_nonzero_height_place_norm_bounds hR
  have hX := height_bound_with_nonzero_num hR hnum
  have H_product_rule : place_weight_place_norm_weight_bound (R.num ^ K' * R.power_param) = K' * place_weight_place_norm_weight_bound R.num + place_weight_place_norm_weight_bound R.power_param := by
    rw [(hc F _ _).2.2.2.2.2.2.1 (pow_ne_zero _ hnum) cl_plus_aj_bound, height_pow_mul]
  have ring_equiv_mul_div_identity := finite_place_log_norm_bounded_by_algebraic_norm (R.num ^ K' * R.power_param)
  have hg := hR.height_ineq
  have delta_bound_hypothesis := hR.radical
  have hgcd := hR.log_norm_bound_2
  set o : ℝ := (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * (discr_log_bound_height_bound_monomial_system F + B)
  set h := diophantine_approximation_height_bounds.ht ((a : F) / b)
  have h_subset_orbit : (finrank ℚ F : ℝ) * (h - o) ≤ place_weight_place_norm_weight_bound R.num := by nlinarith
  have k_le_x_pow_nine : (K' : ℝ) * ((finrank ℚ F : ℝ) * (h - o)) ≤ K' * place_weight_place_norm_weight_bound R.num :=
    mul_le_mul_of_nonneg_left h_subset_orbit (Nat.cast_nonneg _)
  have le_mul_of_one : (finrank ℚ F : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ finrank ℚ F * o := mul_le_mul_of_nonneg_left h_covering_condition hd.le
  have e : (finrank ℚ F : ℝ) * ((1 - 2 / (r : ℝ)) * (place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / finrank ℚ F)) =
      (1 - 2 / (r : ℝ)) * place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) := by
    field_simp
  nlinarith

end bounded_height_framework.height_bound_framework
