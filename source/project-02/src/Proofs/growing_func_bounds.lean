import Proofs.radical_mahler_measure
import Proofs.pairwise_root_product_bound
import Proofs.shifted_polynomial_homogenization
import Proofs.galois_roots_discriminant_height
import Proofs.vandermonde_divisibility
import Proofs.root_separation_bound
import Proofs.nonarchimedean_absval_divisibility
import Proofs.main_result_2
import Proofs.polynomial_root_approximation
import Proofs.roots_degree_combined
import Proofs.discriminant_height_conj
import Proofs.homogenization_discriminant
import Proofs.nonarchimedean_valuation_bounds_3
import Proofs.split_poly_discriminant
import Proofs.finite_place_valuation_lemma
import Proofs.place_multiplicity_product_formula
import Proofs.different_ideal_norm_bound
import Proofs.valuation_integral_element_2
import Proofs.unramified_valuation_criterion
import Proofs.dixon_vojta_bound
import Proofs.bivariate_poly_bounds
import Proofs.discriminant_ramified_bound
import Proofs.root_separation_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module Polynomial bounded_height_framework.V.algebraic_independence_bounding
open adelic_structure

theorem growing_func_lower_bound_linear (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem growing_func_lower_bound_exponential (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 ^ b ≤ G b :=
  ((Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (hG.2 b)

theorem growing_func_lower_bound_quadratic (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b * b ≤ G b := by
  have h1 : b * b ≤ (b + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact (h1.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

theorem growing_func_lower_bound_polynomial (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) (g d : ℕ) (main_theorem_assembly_3 : d ≤ g) (hd : 3 ≤ d) :
    2 * d * (g + 1) ≤ G g ∧ (d + 2) ^ 3 * (6 * d) ≤ G g := by
  have h5 : (g + 2) ^ 5 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ g + 2)).trans (hG.2 g)
  constructor
  · calc 2 * d * (g + 1) ≤ (g + 2) * (g + 2) * (g + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h5
  · calc (d + 2) ^ 3 * (6 * d) ≤ (g + 2) ^ 3 * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (by nlinarith)
      _ = (g + 2) ^ 5 := by ring
      _ ≤ G g := h5

theorem lifted_func_growth_bound (G G' : ℕ → ℕ) (hl : Lift G G') (g d : ℕ) (main_theorem_assembly_3 : d ≤ g)
    (hd : 3 ≤ d) : (G (G g) : ℝ) * box_set d ^ (6 * d) ≤ G' g := by
  obtain ⟨hG, is_match_at⟩ := hl
  have hE := (growing_func_lower_bound_polynomial G hG g d main_theorem_assembly_3 hd).2
  have h_poly_ineq : box_set d ^ (6 * d) = ((2 ^ ((d + 2) ^ 3 * (6 * d)) : ℕ) : ℝ) := by
    unfold box_set; push_cast; rw [← pow_mul]
  rw [h_poly_ineq]
  have hA : 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G g) :=
    (Nat.pow_le_pow_right (by norm_num) hE).trans (growing_func_lower_bound_exponential G hG _)
  have h3 : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G (G g)) :=
    (Nat.mul_le_mul_left _ hA).trans (growing_func_lower_bound_quadratic G hG _)
  have hmono : Monotone (fun n => G^[n] g) := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact growing_func_lower_bound_linear G hG _
  have h_iterate_bound_42 : G^[3] g ≤ G^[99] g := hmono (by norm_num)
  have hfin : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G' g := h3.trans (h_iterate_bound_42.trans (is_match_at g))
  exact_mod_cast hfin

theorem bound_property_monotone {d : ℕ} {ε B B' : ℝ} (h : homogeneous_squarefree_coprime_bound d ε B) (hB : B ≤ B') :
    homogeneous_squarefree_coprime_bound d ε B' := by
  intro G L hG hsq hL x y H hxy hV0 hH
  have h1 := h G L hG hsq hL x y H hxy hV0 hH
  have l_pos : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h_alg_indep_apply : 0 ≤ H := by rw [hH]; exact (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0 ≤ max_distance (MvPolynomial.eval ![x, y] G) := by
    linarith [radical_at_least_one_discriminant_height_main (MvPolynomial.eval ![x, y] G)]
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg h_alg_indep_apply l_pos) _
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg l_pos _)
  exact mul_le_mul_of_nonneg_right hB hr

set_option maxHeartbeats 800000 in
theorem bound_property_construction (hsize : auxiliary_prop_6) (h_upper_unipotent_eq : squarefree_binary_form_decomposition_lift_preservation_main_theorems_2) {d : ℕ} (hd : 3 ≤ d)
    {ε e nested_bool_fin_sum_type : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hde : 2 * d * e ≤ ε) (h_nested_sum_nonneg : 0 ≤ nested_bool_fin_sum_type)
    (h_size_3 : homogenized_polynomial_coprime_bound d e nested_bool_fin_sum_type) : homogeneous_squarefree_coprime_bound d ε (nested_bool_fin_sum_type * box_set d ^ (6 * d)) := by
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with h_eval_5
  obtain ⟨f, t, ht, rational_in_zmultiples_implies_zero, hfd, hD0, bilinear_form_sub_left, hfG⟩ := h_upper_unipotent_eq d G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have h_f_property : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := h_size_3 f hfd hD0 x (y - t * x) V hcop h_f_property hV0
  obtain ⟨h_param_power_bound, -, -, h_decomp_component⟩ := hsize d f rational_in_zmultiples_implies_zero hfd
  have hS1 : 1 ≤ size f := polynomial_size_at_least_one f rational_in_zmultiples_implies_zero
  set c := box_set d with hc
  clear_value c
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with one_le_h
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have specialization_transfer_preservation_polynomial_evaluation_and_n : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have x_abs_le_h1 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have h_yt_bound : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have h_witness_26 : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have w_h1_nonneg : 0 ≤ H1 := (abs_nonneg _).trans x_abs_le_h1
  have h_h_le_scaled : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [specialization_transfer_preservation_polynomial_evaluation_and_n]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have h1_le_bound : H1 ≤ ((d : ℝ) + 1) * H := by
    have h_alg_indep_apply : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [specialization_transfer_preservation_polynomial_evaluation_and_n]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have height_ge_one : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at h_witness_26 <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [h_eval_5])
  have complexification_tensor_lift : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp h_min_spec
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have sl_condition : S ≤ c * L := bilinear_form_sub_left
  have hS0 : 0 ≤ S := by linarith
  have hc1 : 1 ≤ c := by rw [hc]; unfold box_set; exact one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ c := by linarith
  have h_mem_filter_5 : min (max_distance D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √c * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(c * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt h_param_power_bound
        _ = √c * S ^ (d - 1) := by
          rw [Real.sqrt_mul hc0]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (max_distance D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √c * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √c * (c * L) ^ (2 * d - 3) := by gcongr
      _ = √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  set K : ℝ := c ^ 2 * c ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  have hR : max_distance (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have h_third_2 : max_distance (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := radical_submultiplicative_discriminant_height_main V D
      have h2 := radical_le_abs V hV0
      have h3 := radical_le_abs D hD0
      have h4 := radical_at_least_one_discriminant_height_main D
      calc max_distance (V * D) ≤ max_distance V * max_distance D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have h_abs_bound_4 : |(V : ℝ)| ≤ c * S * H1 ^ d := by
      have := h_decomp_component x (y - t * x)
      rw [← h_f_property] at this
      simpa [one_le_h] using this
    have hbound : max_distance (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have l_pos : 0 ≤ L := by linarith
      calc max_distance (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := h_third_2
        _ ≤ (c * S * H1 ^ d) * (c * S ^ (2 * d - 2)) := by
          apply mul_le_mul h_abs_bound_4 h_param_power_bound (abs_nonneg _); positivity
        _ = c ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ c ^ 2 * (c * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ max_distance (V * D) := by linarith [radical_at_least_one_discriminant_height_main (V * D)]
    have hHL : 1 ≤ H * L := by nlinarith
    have h_nonneg_prod_4 : 0 ≤ H * L := by linarith
    calc max_distance (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0
      _ = K ^ e * (H * L) ^ ((2 * d : ℕ) * e) := by
        rw [Real.mul_rpow hK0 (pow_nonneg h_nonneg_prod_4 _), ← Real.rpow_natCast, ← Real.rpow_mul h_nonneg_prod_4]
      _ ≤ K ^ e * (H * L) ^ ε := by
        gcongr
        push_cast
        linarith
  have h_max_dist_nonneg : 0 ≤ max_distance V := by linarith [radical_at_least_one_discriminant_height_main V]
  have hm0 : 0 ≤ min (max_distance D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (max_distance D) √|(D : ℝ)| :=
      le_min (by linarith [radical_at_least_one_discriminant_height_main D]) (Real.sqrt_nonneg _)
    positivity
  have valuation_compat_3 : 0 ≤ max_distance (V * D) ^ e :=
    Real.rpow_nonneg (by linarith [radical_at_least_one_discriminant_height_main (V * D)]) _
  have hT' : H1 ^ (d - 2) ≤ nested_bool_fin_sum_type * max_distance V * (min (max_distance D) √|(D : ℝ)| * S ^ (d - 2)) *
      max_distance (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ nested_bool_fin_sum_type * max_distance V * min (max_distance D) √|(D : ℝ)| * S ^ (d - 2) * max_distance (V * D) ^ e := hT
      _ = nested_bool_fin_sum_type * max_distance V * (min (max_distance D) √|(D : ℝ)| * S ^ (d - 2)) * max_distance (V * D) ^ e := by ring
  have h_alg_indep_apply : 0 ≤ H := by linarith
  have hdc : (d : ℝ) + 1 ≤ c := by
    have h1 : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (d + 1) ≤ 2 ^ ((d + 2) ^ 3) :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _))
    have h3 : d + 1 ≤ 2 ^ ((d + 2) ^ 3) := by omega
    rw [hc]; unfold box_set; exact_mod_cast h3
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (one_le_pow₀ hc1))
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
  have contrapositive_vanishing_witt_vector : K ^ e ≤ K := by
    calc K ^ e ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 he1
      _ = K := Real.rpow_one K
  have hKc : K ≤ c ^ 2 * c ^ (2 * d - 1) * c ^ d := by rw [hK]; gcongr
  have h_submodule_2 : √c ≤ c := by
    calc √c ≤ √(c ^ 2) := Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left hc0 hc1)
      _ = c := Real.sqrt_sq hc0
  have hconst : ((d : ℝ) + 1) ^ (d - 2) * nested_bool_fin_sum_type * (√c * c ^ (2 * d - 3)) * K ^ e ≤
      nested_bool_fin_sum_type * c ^ (6 * d) := by
    calc ((d : ℝ) + 1) ^ (d - 2) * nested_bool_fin_sum_type * (√c * c ^ (2 * d - 3)) * K ^ e
        ≤ c ^ (d - 2) * nested_bool_fin_sum_type * (c * c ^ (2 * d - 3)) * (c ^ 2 * c ^ (2 * d - 1) * c ^ d) := by
          gcongr
          exact contrapositive_vanishing_witt_vector.trans hKc
      _ = nested_bool_fin_sum_type * c ^ (6 * d - 3) := by
          rw [show 6 * d - 3 = (d - 2) + 1 + (2 * d - 3) + 2 + (2 * d - 1) + d by omega]
          simp only [pow_add, pow_one]
          ring
      _ ≤ nested_bool_fin_sum_type * c ^ (6 * d) := by
          gcongr
          omega
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h_rpow_nonneg : 0 ≤ K ^ e := Real.rpow_nonneg hK0 _
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ h_alg_indep_apply h_h_le_scaled _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (nested_bool_fin_sum_type * max_distance V * (√c * c ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = (((d : ℝ) + 1) ^ (d - 2) * nested_bool_fin_sum_type * (√c * c ^ (2 * d - 3)) * K ^ e) * max_distance V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring
    _ ≤ nested_bool_fin_sum_type * c ^ (6 * d) * max_distance V * L ^ (2 * d - 3) * (H * L) ^ ε := by
      apply mul_le_mul_of_nonneg_right _ hp
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_right hconst h_max_dist_nonneg

theorem main_result_44 : lift_implication_conditional_on_binary_form := by
  intro hsize h_upper_unipotent_eq G G' hlift hP g d main_theorem_assembly_3 hd
  have hB := lifted_func_growth_bound G G' hlift g d main_theorem_assembly_3 hd
  have h_g_dominates : 2 * d * (g + 1) ≤ G g := (growing_func_lower_bound_polynomial G hlift.1 g d main_theorem_assembly_3 hd).1
  have d_hyp : d ≤ G g := by nlinarith
  have hT := hP (G g) d d_hyp hd
  have he1 : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
  have hde : 2 * (d : ℝ) * (1 / ((G g : ℕ) + 1 : ℝ)) ≤ 1 / ((g : ℝ) + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * d * (g + 1) : ℝ) ≤ G g := by exact_mod_cast h_g_dominates
    nlinarith
  exact bound_property_monotone
    (bound_property_construction hsize h_upper_unipotent_eq hd (by positivity) he1 hde (by positivity) hT) hB

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
