module
public import Proofs.auxiliary_vanishing_height
public import Proofs.homogenize_height_bounds
public import Proofs.log_height_sum_bound_3

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.bounded_height_number_field_conditions diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

private def sum_nat_abs_coeffs_height_bounds_transfer {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|

private theorem height_eq_sum_nat_abs_coeff {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : sum_nat_abs_coeffs_height_bounds_transfer P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp

private theorem mvpoly_coeff_sum_triangle {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (P + Q) ≤ sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer Q := by
  classical
  set S := P.support ∪ Q.support
  rw [height_eq_sum_nat_abs_coeff (P + Q) (support_add), height_eq_sum_nat_abs_coeff P Finset.subset_union_left,
    height_eq_sum_nat_abs_coeff Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _

private theorem l1_norm_sum_triangle_inequality {σ α : Type} [DecidableEq σ] (S : Finset α) (f : α → MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (∑ s ∈ S, f s) ≤ ∑ s ∈ S, sum_nat_abs_coeffs_height_bounds_transfer (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sum_nat_abs_coeffs_height_bounds_transfer]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (mvpoly_coeff_sum_triangle _ _).trans (by linarith)

private theorem norm_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [sum_nat_abs_coeffs_height_bounds_transfer, hc]
  · simp [sum_nat_abs_coeffs_height_bounds_transfer, support_monomial, hc, coeff_monomial]

private theorem l1_norm_truncation_decreases {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (homogenize_mvpolynomial D b) ≤ sum_nat_abs_coeffs_height_bounds_transfer b := by
  classical
  refine (l1_norm_sum_triangle_inequality _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, norm_monomial]

private theorem log_height_sum_bound_auxiliary_vanishing_and_main_results {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (log_height_le_sum_log_height_one_height_bounds_valuations (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)

private theorem log_height_solution_bound {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ} (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : bounded_height_number_field_conditions g p) (hq : bounded_height_number_field_conditions g q) (zero_character_bounded_denominator : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => homogenize_mvpolynomial g (![p, q] j)
  have hb : ∀ j, bounded_height_number_field_conditions g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (homogenize_is_homogeneous_height_bounds_valuations fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have complex_sign_to_zmod2 : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, homogenize_eval_recovers_original]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (l1_norm_truncation_decreases g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold sum_nat_abs_coeffs_height_bounds_transfer
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := mul_height_bound_by_coeff_sum (F := F) h (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have log_b_nonneg : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (log_height_sum_bound_auxiliary_vanishing_and_main_results _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff zero_character_bounded_denominator, mul_comm, hx]
  rw [complex_sign_to_zmod2] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

private theorem le_round_up (a b : ℕ) : b ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

theorem main_result_auxiliary_vanishing_and_main_results : auxiliary_vanishing_via_height_bound_witness := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, zero_character_bounded_denominator, hx⟩
  have fiber_product_construction : ∀ b, id b ≤ G b := fun b => (le_round_up a b).trans (hs.1.2 b)
  have h_g_dominates : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le fiber_product_construction 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := log_height_solution_bound w hp hq zero_character_bounded_denominator hx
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
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤ G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right h_g_dominates (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
