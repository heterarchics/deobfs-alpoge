import Proofs.effective_degree_bound
import Proofs.geometric_sum_valuation_bounds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open entropy_decomposition_determinant MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system
open bounded_height_framework.height_bound_framework.log_house_valuation_properties (integral_height_mul_le_add valuation_neg_log_house_valuation_properties valuation_one_log_house_valuation_properties valuation_zero_valuation_coeff_bounds integral_height_pow_le_mul)
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace multivariate_poly_coeff_bounds

section Degree
variable {R : Type} [CommRing R]

abbrev two_variable_inclusion (r : ℕ) : Fin 2 → index_type_algebraic_number_theory_minkowski r := ![.inl 0, .inl 1]

theorem product_is_homogeneous (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (index_type_algebraic_number_theory_minkowski r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem product_two_vars_total_degree_le_two_mahler_measure_degree_bounds {σ : Type} (x y : σ) :
    (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

theorem homogeneous_poly_substitution_degree_bound {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (constraint_system_algebraic_number_theory_minkowski r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (two_variable_inclusion r) G).totalDegree ≤ q :=
      (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := height_bound_framework.homogeneous_degree_bounds_2.weighted_log_sum_le_log_m hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have h_r_le_r_pow4 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [constraint_system_algebraic_number_theory_minkowski, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (two_variable_inclusion r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (index_type_algebraic_number_theory_minkowski r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [constraint_system_algebraic_number_theory_minkowski, Matrix.cons_val_one]
    have hC : (C n₀ * rename (two_variable_inclusion r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) :
        MvPolynomial (index_type_algebraic_number_theory_minkowski r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((product_is_homogeneous r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [constraint_system_algebraic_number_theory_minkowski, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (product_two_vars_total_degree_le_two_mahler_measure_degree_bounds _ _).trans (by omega)
    · exact (product_two_vars_total_degree_le_two_mahler_measure_degree_bounds _ _).trans (by omega)
  · simp only [constraint_system_algebraic_number_theory_minkowski, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (index_type_algebraic_number_theory_minkowski r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) :
        MvPolynomial (index_type_algebraic_number_theory_minkowski r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (product_is_homogeneous r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [constraint_system_algebraic_number_theory_minkowski, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (product_two_vars_total_degree_le_two_mahler_measure_degree_bounds _ _).trans (by omega)
    · exact (product_two_vars_total_degree_le_two_mahler_measure_degree_bounds _ _).trans (by omega)

end Degree

section bounded_degree_algebraic_independence_prop
variable {R : Type} [CommRing R] {r : ℕ}

theorem two_variable_inclusion_injective : Function.Injective (two_variable_inclusion r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem rename_coeff_either_zero_or_original (G : MvPolynomial (Fin 2) R) (c : index_type_algebraic_number_theory_minkowski r →₀ ℕ) :
    (rename (two_variable_inclusion r) G).coeff c = 0 ∨ ∃ u, (rename (two_variable_inclusion r) G).coeff c =
        G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (two_variable_inclusion r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ two_variable_inclusion_injective G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem rename_coeff_zero_for_new_variable (G : MvPolynomial (Fin 2) R) (c : index_type_algebraic_number_theory_minkowski r →₀ ℕ)
    (x : index_type_algebraic_number_theory_minkowski r)
    (hx : x ∉ Set.range (two_variable_inclusion r)) (hc : c x ≠ 0) :
        (rename (two_variable_inclusion r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem inl_not_in_range_embedding {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : index_type_algebraic_number_theory_minkowski r) ∉ Set.range (two_variable_inclusion r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all

theorem X_eq_monomial_single_multivariate_poly_coeff_bounds_3 {σ : Type} (x : σ) : (X x : MvPolynomial σ R) =
    monomial (Finsupp.single x 1) 1 := rfl

theorem product_X_powers_eq_monomial_multivariate_poly_coeff_bounds {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) =
        monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end bounded_degree_algebraic_independence_prop

section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem coeff_bound_rename_minus_monomial (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, log_house (G.coeff c) ≤ o) (α : 𝓞 F) (m : index_type_algebraic_number_theory_minkowski r →₀ ℕ) (x : index_type_algebraic_number_theory_minkowski r)
    (hx : x ∉ Set.range (two_variable_inclusion r)) (hm : m x ≠ 0) (c : index_type_algebraic_number_theory_minkowski r →₀ ℕ) :
    log_house ((C α * rename (two_variable_inclusion r) G - monomial m 1).coeff c) ≤ log_house α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [rename_coeff_zero_for_new_variable G m x hx hm, mul_zero, zero_sub, valuation_neg_log_house_valuation_properties, valuation_one_log_house_valuation_properties]
    linarith [nonneg_height_bound_monomial_system_2 α]
  · rw [sub_zero]
    refine (integral_height_mul_le_add _ _).trans (add_le_add le_rfl ?_)
    rcases rename_coeff_either_zero_or_original G c with h | ⟨u, h⟩
    · rw [h, valuation_zero_valuation_coeff_bounds]
      exact ho
    · rw [h]
      exact hG u

theorem coeff_monomial_diff_nonpos (m₁ m₂ c : index_type_algebraic_number_theory_minkowski r →₀ ℕ) :
    log_house ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (index_type_algebraic_number_theory_minkowski r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [valuation_one_log_house_valuation_properties, valuation_zero_valuation_coeff_bounds, valuation_neg_log_house_valuation_properties]

theorem coeff_bound_binomial_minus_constant {m₁ m₂ : index_type_algebraic_number_theory_minkowski r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : index_type_algebraic_number_theory_minkowski r →₀ ℕ) :
    log_house ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (index_type_algebraic_number_theory_minkowski r) (𝓞 F)).coeff c) ≤
               log_house k := by
  have hk := nonneg_height_bound_monomial_system_2 k
  have bound_add_diophantine_approximation_bounds_7 (p p' : MvPolynomial (index_type_algebraic_number_theory_minkowski r) (𝓞 F)) : (p + p').coeff c =
      p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, bound_add_diophantine_approximation_bounds_7, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [valuation_one_log_house_valuation_properties, valuation_zero_valuation_coeff_bounds, valuation_neg_log_house_valuation_properties]

theorem coeff_bound_product_sum_minus_constant {x y z w : index_type_algebraic_number_theory_minkowski r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F)
    (c : index_type_algebraic_number_theory_minkowski r →₀ ℕ) :
    log_house ((X x * X y + X z * X w - C k : MvPolynomial (index_type_algebraic_number_theory_minkowski r) (𝓞 F)).coeff c) ≤ log_house k := by
  simp only [X_eq_monomial_single_multivariate_poly_coeff_bounds_3, monomial_mul_monomial, one_mul]
  refine coeff_bound_binomial_minus_constant (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this

end Coeff

end multivariate_poly_coeff_bounds

open multivariate_poly_coeff_bounds in
theorem construction_degree_coeff_bound_holds : multivariate_poly_coeff_bounds := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨homogeneous_poly_substitution_degree_bound hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : log_house s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [nonneg_height_bound_monomial_system_2 s₀]
  have hsr : log_house (s₀ ^ r) ≤ o := (integral_height_pow_le_mul s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [constraint_system_algebraic_number_theory_minkowski, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : index_type_algebraic_number_theory_minkowski r)), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    refine (coeff_bound_rename_minus_monomial G ho hG' _ _ (Sum.inl 3)
        (inl_not_in_range_embedding (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [constraint_system_algebraic_number_theory_minkowski, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [product_X_powers_eq_monomial_multivariate_poly_coeff_bounds, ← pow_one (X (Sum.inl 6 : index_type_algebraic_number_theory_minkowski r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (coeff_bound_rename_minus_monomial G ho hG' _ _ (Sum.inl 6)
        (inl_not_in_range_embedding (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [constraint_system_algebraic_number_theory_minkowski, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (coeff_bound_product_sum_minus_constant (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [constraint_system_algebraic_number_theory_minkowski, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [product_X_powers_eq_monomial_multivariate_poly_coeff_bounds, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        X_eq_monomial_single_multivariate_poly_coeff_bounds_3]
    exact (coeff_monomial_diff_nonpos _ _ c).trans (by linarith)
  · simp only [constraint_system_algebraic_number_theory_minkowski, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (coeff_bound_product_sum_minus_constant (by simp) (by simp) M c).trans ?_
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
