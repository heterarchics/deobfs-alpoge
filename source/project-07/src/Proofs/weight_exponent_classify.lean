module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial Finsupp

namespace weight_exponent_classification

theorem fin2_finsupp_ext_weight_exponent_classification {m n : Fin 2 →₀ ℕ} (h0 : m 0 = n 0) (h1 : m 1 = n 1) : m = n := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem weight_two_thirds_formula (m : Fin 2 →₀ ℕ) : 3 * wt (2 / 3) m = ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) := by
  simp only [wt]; push_cast; ring

theorem weight_two_thirds_le_four_iff (m : Fin 2 →₀ ℕ) : wt (2 / 3) m ≤ 4 ↔ 2 * m 0 + 3 * m 1 ≤ 12 := by
  have h := weight_two_thirds_formula m
  constructor
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) ≤ 12 := by linarith
    exact_mod_cast this
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) ≤ 12 := by exact_mod_cast hw
    linarith

theorem weight_two_thirds_eq_four_iff (m : Fin 2 →₀ ℕ) : wt (2 / 3) m = 4 ↔ 2 * m 0 + 3 * m 1 = 12 := by
  have h := weight_two_thirds_formula m
  constructor
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) = 12 := by linarith
    exact_mod_cast this
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) = 12 := by exact_mod_cast hw
    linarith

abbrev exponent_six : Fin 2 →₀ ℕ := single 0 6

abbrev exponent_three_two : Fin 2 →₀ ℕ := single 0 3 + single 1 2

abbrev exponent_four : Fin 2 →₀ ℕ := single 1 4

theorem classify_solutions_2m0_3m1_eq_12 {m : Fin 2 →₀ ℕ} (h : 2 * m 0 + 3 * m 1 = 12) :
    m = exponent_six ∨ m = exponent_three_two ∨ m = exponent_four := by
  rcases (by omega : (m 0 = 6 ∧ m 1 = 0) ∨ (m 0 = 3 ∧ m 1 = 2) ∨ (m 0 = 0 ∧ m 1 = 4))
    with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl (fin2_finsupp_ext_weight_exponent_classification (by simp [h0]) (by simp [h1]))
  · exact Or.inr (Or.inl (fin2_finsupp_ext_weight_exponent_classification (by simp [h0]) (by simp [h1])))
  · exact Or.inr (Or.inr (fin2_finsupp_ext_weight_exponent_classification (by simp [h0]) (by simp [h1])))

theorem leading_part_lambda_two_thirds_explicit_form (f : lie_adjoint_and_bilinear_forms) : of_option f (2 / 3) 4 = Polynomial.C (f.coeff exponent_six) * Polynomial.X ^ 6 +
    Polynomial.C (f.coeff exponent_three_two) * Polynomial.X ^ 3 + Polynomial.C (f.coeff exponent_four) := by
  classical
  have hW : ∀ m ∈ ({exponent_six, exponent_three_two, exponent_four} : Finset (Fin 2 →₀ ℕ)),
      wt (2 / 3) m = 4 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [weight_two_thirds_eq_four_iff]
    rcases hm with rfl | rfl | rfl <;> simp
  unfold of_option
  rw [Finset.sum_subset (s₂ := ({exponent_six, exponent_three_two, exponent_four} : Finset (Fin 2 →₀ ℕ)))]
  · rw [Finset.sum_insert
      (by simp [Finset.mem_insert, Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_insert (by simp [Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_singleton]
    simp [Polynomial.C_mul_X_pow_eq_monomial, add_assoc]
  · intro m hm
    rw [Finset.mem_filter, weight_two_thirds_eq_four_iff] at hm
    rcases classify_solutions_2m0_3m1_eq_12 hm.2 with rfl | rfl | rfl <;> simp
  · intro m hm hm'
    have : m ∉ f.support := fun hs => hm' (Finset.mem_filter.2 ⟨hs, hW m hm⟩)
    rw [MvPolynomial.mem_support_iff, not_not] at this
    simp [this]

theorem double_root_cubic_coefficient (main_result_50 matrix_divisibility_implies_subspace_preservation c0 : ℚ) (a : ℝ) (ha : 0 < a)
    (hm : ((Polynomial.C main_result_50 * Polynomial.X ^ 6 + Polynomial.C matrix_divisibility_implies_subspace_preservation * Polynomial.X ^ 3 +
      Polynomial.C c0).map (algebraMap ℚ ℝ)).rootMultiplicity a = 2) :
    matrix_divisibility_implies_subspace_preservation ≠ 0 ∧ ((-2 * c0 / matrix_divisibility_implies_subspace_preservation : ℚ) : ℝ) = a ^ 3 := by
  set p := (Polynomial.C main_result_50 * Polynomial.X ^ 6 + Polynomial.C matrix_divisibility_implies_subspace_preservation * Polynomial.X ^ 3 +
      Polynomial.C c0).map (algebraMap ℚ ℝ) with hp
  have hp0 : p ≠ 0 := by
    intro h; rw [h, Polynomial.rootMultiplicity_zero] at hm; exact absurd hm (by norm_num)
  have h2 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).1 (by rw [hm]; norm_num)
  obtain ⟨he, hd⟩ := h2
  simp only [hp, Polynomial.IsRoot, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add,
    Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C,
    add_zero, eq_ratCast] at he hd
  push_cast at he hd
  have main_implication_one_holds_number_theoretic_transfer : a ^ 2 ≠ 0 := by positivity
  have hk : 3 * a ^ 2 * (2 * (main_result_50 : ℝ) * a ^ 3 + matrix_divisibility_implies_subspace_preservation) = 0 := by linear_combination hd
  have hk' : 2 * (main_result_50 : ℝ) * a ^ 3 + matrix_divisibility_implies_subspace_preservation = 0 := by
    rcases mul_eq_zero.1 hk with h | h
    · exact absurd h (by positivity)
    · exact h
  have hc3 : matrix_divisibility_implies_subspace_preservation ≠ 0 := by
    intro h3
    have h_g3_fixed : (matrix_divisibility_implies_subspace_preservation : ℝ) = 0 := by exact_mod_cast h3
    have reduction_coordinate_height_dichotomy : (main_result_50 : ℝ) = 0 := by
      have : (main_result_50 : ℝ) * (2 * a ^ 3) = 0 := by linear_combination hk' - h_g3_fixed
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by positivity)
    have h0 : (c0 : ℝ) = 0 := by linear_combination he - a ^ 6 * reduction_coordinate_height_dichotomy - a ^ 3 * h_g3_fixed
    apply hp0
    have h_main_result_zero : main_result_50 = 0 := by exact_mod_cast reduction_coordinate_height_dichotomy
    have h0q : c0 = 0 := by exact_mod_cast h0
    rw [hp, h_main_result_zero, h3, h0q]; simp
  refine ⟨hc3, ?_⟩
  have h_deriv_bound_2 : (matrix_divisibility_implies_subspace_preservation : ℝ) ≠ 0 := by exact_mod_cast hc3
  have key : -2 * (c0 : ℝ) = matrix_divisibility_implies_subspace_preservation * a ^ 3 := by linear_combination (-2) * he + a ^ 3 * hk'
  push_cast
  rw [key]; field_simp

theorem expand_x1_times_x0cubed_minus_rcx1sq (r : ℚ) : (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) : lie_adjoint_and_bilinear_forms) =
    monomial (single 0 3 + single 1 1) 1 - monomial (single 1 3) r := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial,
    show (X 1 : lie_adjoint_and_bilinear_forms) = monomial (single 1 1) 1 from rfl, mul_sub,
    monomial_mul_monomial, monomial_mul_monomial,
    add_comm (single 1 1), ← single_add]
  norm_num

end weight_exponent_classification

open weight_exponent_classification in
theorem partial_derivative_factorization_holds : partial_derivative_factorization := by
  intro f a htop ha hm
  rw [summand_weight, leading_part_lambda_two_thirds_explicit_form] at hm
  obtain ⟨hc3, hr⟩ := double_root_cubic_coefficient _ _ _ a ha hm
  have hc : 2 * f.coeff exponent_three_two ≠ 0 := mul_ne_zero two_ne_zero hc3
  have hw : ∀ n ∈ f.support, 2 * n 0 + 3 * n 1 ≤ 12 := fun n hn => (weight_two_thirds_le_four_iff n).1 (htop.1 n hn)
  refine ⟨2 * f.coeff exponent_three_two, -2 * f.coeff exponent_four / f.coeff exponent_three_two,
    C (1 / (2 * f.coeff exponent_three_two)) * pderiv 1 f -
      X 1 * (X 0 ^ 3 - C (-2 * f.coeff exponent_four / f.coeff exponent_three_two) * X 1 ^ 2),
    hc, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((-2 * f.coeff exponent_four / f.coeff exponent_three_two : ℚ) : ℝ) := hr ▸ pow_pos ha 3
    exact_mod_cast this
  · intro m hm'
    by_contra hlt
    apply (MvPolynomial.mem_support_iff.1 hm')
    rw [coeff_sub, coeff_C_mul, coeff_pderiv, expand_x1_times_x0cubed_minus_rcx1sq, coeff_sub, coeff_monomial, coeff_monomial]
    have kernel_nonzero : (single 1 3 : Fin 2 →₀ ℕ) ≠ single 0 3 + single 1 1 := fun h => by
      simpa using congrArg (fun n => n 0) h
    by_cases h_sub_ne_zero : 2 * m 0 + 3 * m 1 = 9
    · rcases (by omega : (m 0 = 3 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 3)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hm1 : m = single 0 3 + single 1 1 := fin2_finsupp_ext_weight_exponent_classification (by simp [h0]) (by simp [h1])
        have he : single 0 3 + single 1 1 + single 1 1 = exponent_three_two := fin2_finsupp_ext_weight_exponent_classification (by simp) (by simp)
        rw [hm1, he, ite_eq_left rfl, ite_eq_right kernel_nonzero]
        simp only [Finsupp.add_apply, single_eq_same, single_apply]
        field_simp
        norm_num
      · have hm1 : m = single 1 3 := fin2_finsupp_ext_weight_exponent_classification (by simp [h0]) (by simp [h1])
        have he : single 1 3 + single 1 1 = exponent_four := fin2_finsupp_ext_weight_exponent_classification (by simp) (by simp)
        rw [hm1, he, ite_eq_left rfl, ite_eq_right (Ne.symm kernel_nonzero)]
        simp only [single_eq_same]
        field_simp
        norm_num
        ring
    · have hz : f.coeff (m + single 1 1) = 0 := by
        by_contra h
        have := hw _ (MvPolynomial.mem_support_iff.2 h)
        simp at this
        omega
      have hn1 : single 0 3 + single 1 1 ≠ m := fun h => h_sub_ne_zero (by subst h; simp)
      have hn2 : single 1 3 ≠ m := fun h => h_sub_ne_zero (by subst h; simp)
      rw [hz, ite_eq_right hn1, ite_eq_right hn2]
      simp
  · have hsub : ∀ x y : lie_adjoint_and_bilinear_forms, x + (y - x) = y := fun x y => by ring
    rw [hsub, ← mul_assoc, ← C_mul, mul_one_div_cancel hc, C_1,    one_mul]

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
