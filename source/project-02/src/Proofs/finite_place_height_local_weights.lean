import Proofs.derivation_height_bundle
import Proofs.log_height_decomposition
import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace multivariate_polynomial_homogeneous

variable {F : Type} [Field F] [NumberField F]

def indicator_one (w : AbsoluteValue F ℝ) (a : F) : Fin 2 := if w a ≤ w (1 - a) then 0 else 1

open Classical in
def max_distance (a : F) (w : FinitePlace F) : ℝ := if w a ≠ 1 ∨ w (1 - a) ≠ 1 then chart_data_matrix_quadratic_forms.cone_height w else 0

lemma log_ratio_identity_finite_place_height_local_weights (w : AbsoluteValue F ℝ) {a : F} (z : Fin 2 → F) (ha : a ≠ 0) (imaginary_part_inequality : a ≠ 1) (ht : z 0 ≠ 0)
    (hz : z 1 = -z 0) :
    Real.log (w (z (indicator_one w a) / (![a, 1 - a] : Fin 2 → F) (indicator_one w a))) =
      Real.log (w (z 0)) - Real.log (w a) - Real.log (w (1 - a)) + Real.log (max (w a) (w (1 - a))) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm imaginary_part_inequality)
  have pa := w.pos ha
  have p1 := w.pos h1
  have pt := w.pos ht
  unfold indicator_one
  split_ifs with h
  · simp only [Matrix.cons_val_zero, map_div₀]
    rw [Real.log_div pt.ne' pa.ne', max_eq_right h]
    ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, hz, map_div₀, w.map_neg]
    rw [Real.log_div pt.ne' p1.ne', max_eq_left (not_le.1 h).le]
    ring

lemma log_max_sup_bound (w : AbsoluteValue F ℝ) {a : F} {κ : ℝ} (h_nonneg_expression : 0 < κ) (h_kappa_ge_one : κ ≤ 1)
    (h : κ ≤ max (w a) (w (1 - a))) :
    Real.log (max (w a) 1) + Real.log κ ≤ Real.log (max (w a) (w (1 - a))) := by
  rw [← Real.log_mul (lt_max_of_lt_right one_pos).ne' h_nonneg_expression.ne']
  apply Real.log_le_log (mul_pos (lt_max_of_lt_right one_pos) h_nonneg_expression)
  rcases le_total 1 (w a) with h1 | h1
  · rw [max_eq_left h1]
    exact (mul_le_of_le_one_right (w.nonneg a) h_kappa_ge_one).trans (le_max_left _ _)
  · rw [max_eq_right h1, one_mul]
    exact h

lemma max_abs_value_lower_bound (w : AbsoluteValue F ℝ) (a : F) : 2⁻¹ ≤ max (w a) (w (1 - a)) := by
  have h := w.add_le a (1 - a)
  rw [add_sub_cancel, w.map_one] at h
  have := le_max_left (w a) (w (1 - a))
  have := le_max_right (w a) (w (1 - a))
  linarith

lemma finite_place_max_lower_bound (w : FinitePlace F) (a : F) : 1 ≤ max (w a) (w (1 - a)) := by
  have h := w.add_le a (1 - a)
  rwa [add_sub_cancel, map_one] at h

lemma height_upper_bound_finite_place_height_local_weights (a : F) (ha : a ≠ 0) (imaginary_part_inequality : a ≠ 1) (z : Fin 2 → F) (ht : z 0 ≠ 0) (hz : z 1 = -z 0) :
    logHeight₁ a - finrank ℚ F * Real.log 2 -
        (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), chart_data_matrix_quadratic_forms.cone_height w) ≤
      height_sum_diophantine_approximation_framework_2_2 (fun l => z l / (![a, 1 - a] : Fin 2 → F) l) (fun l (_ : Unit) => (![a, 1 - a] : Fin 2 → F) l)
        (fun v => indicator_one v.1 a) (fun w => indicator_one w.1 a) := by
  classical
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm imaginary_part_inequality)
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w ∉ S, w (z 0) = 1 ∧ w a = 1 ∧ w (1 - a) = 1 := by
    have h₁ : (Function.mulSupport fun w : FinitePlace F => w (z 0)).Finite := FinitePlace.hasFiniteMulSupport ht
    have h₂ : (Function.mulSupport fun w : FinitePlace F => w a).Finite := FinitePlace.hasFiniteMulSupport ha
    have h₃ : (Function.mulSupport fun w : FinitePlace F => w (1 - a)).Finite := FinitePlace.hasFiniteMulSupport h1
    refine ⟨(h₁.union (h₂.union h₃)).toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hw
    exact hw
  have hunit : ∀ w ∉ S, ∀ l, w ((![a, 1 - a] : Fin 2 → F) l) = 1 := fun w hw l => by
    fin_cases l
    · simpa using (hS w hw).2.1
    · simpa using (hS w hw).2.2
  have delta_bound_hypothesis : (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), chart_data_matrix_quadratic_forms.cone_height w) = ∑ w ∈ S, max_distance a w := by
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · exact Finset.sum_congr rfl fun w _ => by rw [finsum_eq_if]; rfl
    · intro w hw
      by_contra w_in_s
      apply hw
      have := hS w w_in_s
      simp [this.2.1, this.2.2]
  simp only [height_sum_diophantine_approximation_framework_2_2]
  rw [delta_bound_hypothesis, finsum_eq_sum_of_support_subset (s := S)]
  swap
  · intro w hw
    by_contra w_in_s
    apply hw
    beta_reduce
    have e := log_ratio_identity_finite_place_height_local_weights w.1 z ha imaginary_part_inequality ht hz
    simp only [← FinitePlace.coe_apply] at e
    rw [e, (hS w w_in_s).1, (hS w w_in_s).2.1, (hS w w_in_s).2.2]
    simp [hunit w w_in_s]
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (z 0)) - Real.log (v a) - Real.log (v (1 - a)) +
      Real.log (max (v a) 1) - Real.log 2) ≤
        (v.mult : ℝ) * Real.log (v (z (indicator_one v.1 a) / (![a, 1 - a] : Fin 2 → F) (indicator_one v.1 a))) := fun v => by
    have e := log_ratio_identity_finite_place_height_local_weights v.1 z ha imaginary_part_inequality ht hz
    have k := log_max_sup_bound v.1 (a := a) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) (max_abs_value_lower_bound v.1 a)
    simp only [← InfinitePlace.coe_apply] at e k
    rw [Real.log_inv] at k
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have P0 := height_bound_algebraic_independence.product_formula_log_matrix_determinant_and_linear_system (z 0) ht S fun w hw => (hS w hw).1
  have valuation_derivation_degree := height_bound_algebraic_independence.product_formula_log_matrix_determinant_and_linear_system a ha S fun w hw => (hS w hw).2.1
  have valuation_subring_matrix_transfer := height_bound_algebraic_independence.product_formula_log_matrix_determinant_and_linear_system (1 - a) h1 S fun w hw => (hS w hw).2.2
  have H := height_bound_algebraic_independence.log_height_one_decomposition_height_bound_algebraic_independence a S fun w hw => by rw [(hS w hw).2.1, max_self]
  have D : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log 2 = finrank ℚ F * Real.log 2 := by
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast InfinitePlace.sum_mult_eq
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v)
    (Finset.sum_le_sum (f := fun w => Real.log (w (z 0)) - Real.log (w a) - Real.log (w (1 - a)) +
      Real.log (max (w a) 1) - max_distance a w) fun w _ => ?_))
  · simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  · have e := log_ratio_identity_finite_place_height_local_weights w.1 z ha imaginary_part_inequality ht hz
    have k := log_max_sup_bound w.1 (a := a) one_pos le_rfl (finite_place_max_lower_bound w a)
    simp only [← FinitePlace.coe_apply] at e k
    rw [Real.log_one, add_zero] at k
    have hr0 : 0 ≤ max_distance a w := by
      unfold max_distance chart_data_matrix_quadratic_forms.cone_height
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    try dsimp only
    rw [e]
    split_ifs with hc
    · have hr : max_distance a w = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        unfold max_distance chart_data_matrix_quadratic_forms.cone_height
        rw [if_pos]
        by_contra hr
        push_neg at hr
        obtain ⟨_, hc⟩ := hc
        apply hc
        generalize indicator_one w.1 a = l
        fin_cases l
        · simpa using hr.1
        · simpa using hr.2
      linarith
    · linarith

end multivariate_polynomial_homogeneous

open multivariate_polynomial_homogeneous in
theorem lift_preserves_log_height_inequality : lift_preserves_property_i_height_conjecture_bundle := by
  intro G G' hGG' hT g F _ _ a hg ha imaginary_part_inequality
  have hG := hGG'.1
  have moller_character_formula : 0 < finrank ℚ F := Module.finrank_pos
  have hx : ∀ l, (![a, 1 - a] : Fin 2 → F) l ≠ 0 := by
    intro l
    fin_cases l
    · simpa using ha
    · simpa [sub_eq_zero] using Ne.symm imaginary_part_inequality
  obtain ⟨u, h_intro_100, cons_le_sum_pairs, h_boolean_weight⟩ :=
    hT (2 * g + 2) (Fin 2) F ![a, 1 - a] (by simp only [Fintype.card_fin]; omega) (by omega) hx
  have hB1 : 2 * g + 2 ≤ G^[1 + 1] g := by
    have h1 : g + 1 ≤ G^[1] g := hG.iterate_growth_bound_growing_function_iteration_bounds 1 g
    have := hG.c_plus_8_le_C h1 h1
    omega
  have h_thousand_le : G (2 * g + 2) ≤ G^[1 + 1 + 1] g := hG.iterate_bound_apply_g hB1
  have h2g : 2 * g ≤ G^[1 + 1 + 1] g := hG.up (by omega : 2 * g ≤ G^[1 + 1] g) (by norm_num)
  have hg3 : g ≤ G^[1 + 1 + 1] g := hG.le_iterate_self _ g
  have hB : 2 * g + G (2 * g + 2) ≤ G' g := Lift.le hGG' (hG.c_plus_8_le_C h2g h_thousand_le) (by norm_num)
  have b_le_approximation : g * G (2 * g + 2) ≤ G' g := Lift.le hGG' (hG.entropy_subadditive hg3 h_thousand_le) (by norm_num)
  have log_height_nonneg_3 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), chart_data_matrix_quadratic_forms.cone_height w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ logHeight₁ a := zero_le_logHeight₁ a
  have main_theorem_assembly_3 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hg
  have zero_character_bounded_denominator : 0 ≤ logHeight₁ a / ((g : ℝ) + 1) := by positivity
  by_cases hu : u 0 = 0
  · have h_approx_bound_16 : ht a ≤ G (2 * g + 2) := by simpa using (cons_le_sum_pairs 0).resolve_left (not_not.2 hu)
    have kernel_nonzero : (finrank ℚ F : ℝ) ≠ 0 := by positivity
    have e : logHeight₁ a = finrank ℚ F * ht   a := by unfold ht; field_simp
    have ht_nonneg : 0 ≤ ht a := by unfold ht; positivity
    have : logHeight₁ a ≤ G' g := by
      rw [e]
      calc (finrank ℚ F : ℝ) * ht a ≤ g * G    (2 * g + 2) := mul_le_mul main_theorem_assembly_3 h_approx_bound_16 ht_nonneg (Nat.cast_nonneg _)
        _ ≤ G' g := by exact_mod_cast b_le_approximation
    linarith
  · have hp : bounded_height_number_field_structure (2 * g + 2) (X 0 + X 1 + C (-1) : MvPolynomial (Fin 2) ℤ) := by
      have hL := bounded_poly_closure_properties_holds (Fin 2) (Fin 2)
      have hX : ∀ i, bounded_height_number_field_structure 1 (X i : MvPolynomial (Fin 2) ℤ) := (hL 0 0 0 0).2.2.1
      have h2 : bounded_height_number_field_structure (1 + 1) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) := (hL 1 0 (X 0) (X 1)).2.2.2.2.2.1 (hX 0) (hX 1)
      have hc : bounded_height_number_field_structure (1 + 1) (C (-1) : MvPolynomial (Fin 2) ℤ) := (hL (1 + 1) 0 0 0).2.2.2.1 (-1) (by norm_num)
      have h3 := (hL (1 + 1) 0 (X 0 + X 1) (C (-1))).2.2.2.2.2.1 h2 hc
      exact (hL (1 + 1 + 1) (2 * g + 2) _ 0).1 (by omega) h3
    have hd := h_intro_100 _ hp (by simp)
    simp [one_point_from_gamma, Fin.sum_univ_two, pderiv_X, Pi.single_apply] at hd
    have hz : u 1 = -u 0 := by linear_combination hd
    have ideal_restriction_norm_bound := height_upper_bound_finite_place_height_local_weights a ha imaginary_part_inequality u hu hz
    have bound_monotone_exponent := h_boolean_weight (fun v => indicator_one v.1 a) (fun w => indicator_one w.1 a)
    have hsum : ∑ l, logHeight₁ ((![a, 1 - a] : Fin 2 → F) l) = logHeight₁ a + logHeight₁ (1 - a) := by
      simp [Fin.sum_univ_two]
    rw [hsum] at bound_monotone_exponent
    have witness_exists_7 : logHeight₁ (1 - a) ≤ finrank ℚ F * Real.log 2 + logHeight₁ a := by
      have := logHeight₁_sub_le (1 : F) a
      rw [logHeight₁_one, totalWeight_eq_finrank] at this
      linarith
    have h_log_two_nonneg : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h_log_nonneg_18 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have l_pos : 0 ≤ (finrank ℚ F : ℝ) * Real.log 2 := by positivity
    have hL2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ g := by nlinarith
    have hc : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have hcast : (((2 * g + 2 : ℕ) : ℝ) + 1) = 2 * ((g : ℝ) + 1) + 1 := by push_cast; ring
    have v_le_bound_expr : (logHeight₁ a + logHeight₁ (1 - a)) / (((2 * g + 2 : ℕ) : ℝ) + 1) ≤
        logHeight₁ a / ((g : ℝ) + 1) + finrank ℚ F * Real.log 2 := by
      rw [hcast, div_le_iff₀ (by positivity), add_mul]
      have e : logHeight₁ a / ((g : ℝ) + 1) * (2 * ((g : ℝ) + 1) + 1) =
          2 * logHeight₁ a + logHeight₁ a / ((g : ℝ) + 1) := by
        field_simp
      rw [e]
      nlinarith [mul_nonneg l_pos hc.le]
    have log_height_bound_7 : (2 * (g : ℝ) + G (2 * g + 2)) ≤ G' g := by exact_mod_cast hB
    linarith

end bounded_height_framework.height_conjecture_bundle
