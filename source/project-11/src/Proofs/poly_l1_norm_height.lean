import Proofs.root_height_bound_aux
import Proofs.homogenize_height_bounds
import Proofs.height_valuation_bound

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
open bounded_height_framework bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition witt_vector_height_assembly.polynomial_homogenization_height _root_.diophantine_approximation_height_bounds
  NumberField Height MvPolynomial Module

private def coeff_sum_of_function {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|

private theorem poly_weighted_sum_expansion {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : coeff_sum_of_function P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp

private theorem weighted_sum_subadditive_house_gauss_norm_bounds {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    coeff_sum_of_function (P + Q) ≤ coeff_sum_of_function P + coeff_sum_of_function Q := by
  classical
  set S := P.support ∪ Q.support
  rw [poly_weighted_sum_expansion (P + Q) (support_add), poly_weighted_sum_expansion P Finset.subset_union_left,
    poly_weighted_sum_expansion Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _

private theorem coeff_sum_finsum_le_height_bound_transcendence {σ α : Type} [DecidableEq σ] (S : Finset α)
    (f : α → MvPolynomial σ ℤ) :
    coeff_sum_of_function (∑ s ∈ S, f s) ≤ ∑ s ∈ S, coeff_sum_of_function (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeff_sum_of_function]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (weighted_sum_subadditive_house_gauss_norm_bounds _ _).trans (by linarith)

private theorem monomial_weighted_sum_value {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    coeff_sum_of_function (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [coeff_sum_of_function, hc]
  · simp [coeff_sum_of_function, support_monomial, hc, coeff_monomial]

private theorem weight_truncation_bound {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    coeff_sum_of_function (polynomial_homogenization_height.homogenize_polynomial_polynomial_homogenization_height D b) ≤ coeff_sum_of_function b := by
  classical
  refine (coeff_sum_finsum_le_height_bound_transcendence _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, monomial_weighted_sum_value]

private theorem log_height_subadditivity_algebraic_independence_height_bounds_2 {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (root_height_bounds.measure_minkowski_constructions.log_height_le_sum_log_height_one_height_bounds_valuations (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)

private theorem height_bound_for_algebraic_element {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ}
    (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : main_estimates_and_descent g p) (hq : main_estimates_and_descent g q) (zero_character_bounded_denominator : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => polynomial_homogenization_height.homogenize_polynomial_polynomial_homogenization_height g (![p, q] j)
  have hb : ∀ j, main_estimates_and_descent g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (polynomial_homogenization_height.homogenize_is_homogeneous_height_bounds_valuations fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have complex_sign_to_zmod2 : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, polynomial_homogenization_height.homogenize_eval_compat]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (weight_truncation_bound g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold coeff_sum_of_function
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := polynomial_homogenization_height.mul_height_bound_le_power_finrank (F := F) h (one_le_pow₀
      (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have log_b_nonneg : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (log_height_subadditivity_algebraic_independence_height_bounds_2 _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff zero_character_bounded_denominator, mul_comm, hx]
  rw [complex_sign_to_zmod2] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

private theorem le_round_up (a b : ℕ) : b ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

theorem main_result : single_element_height_bound_for_V := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, zero_character_bounded_denominator, hx⟩
  have fiber_product_construction : ∀ b, id b ≤ G b := fun b => (le_round_up a b).trans (hs.1.2 b)
  have h_g_dominates : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le fiber_product_construction 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := height_bound_for_algebraic_element w hp hq zero_character_bounded_denominator hx
  have hsum : ∑ l, logHeight₁ (w l) = finrank ℚ F * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    field_simp
  have hH : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => by
    unfold ht
    exact div_nonneg (zero_le_logHeight₁ _) hd.le
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg h_log_two_nonneg) hd.le
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤
      G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right h_g_dominates (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
