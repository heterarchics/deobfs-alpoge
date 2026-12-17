import Proofs.hilbert_17_height_bound
import Proofs.homogenization_height_bounds
import Proofs.log_height_coefficient_lift
import Proofs.cramer_rule_extension

section

namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices

def auxiliary_vanishing_via_height_bound_witness : Prop := induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_growth_bound_algebraic_independence_bounding

def auxiliary_vanishing_via_height_bound_polynomial_root : Prop := induction_scheme_wrapper_number_field_approximation_and_witt_vectors parametrized_height_bounds.log_height_bounds_2

def submatrix_determinant_properties : Prop := induction_scheme_wrapper_number_field_approximation_and_witt_vectors growth_function_dominance

def auxiliary_vanishing_via_nonvanishing_denominator : Prop := induction_scheme_wrapper_number_field_approximation_and_witt_vectors resultant_height_bounds_3

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.main_estimates_and_descent diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

private def sum_nat_abs_coeffs_height_bounds_transfer {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|

private theorem nat_abs_sum_coeff_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : sum_nat_abs_coeffs_height_bounds_transfer P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp

private theorem height_add_le_coefficient_sum_height_bounds {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (P + Q) ≤ sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer Q := by
  classical
  set S := P.support ∪ Q.support
  rw [nat_abs_sum_coeff_support_subset (P + Q) (support_add), nat_abs_sum_coeff_support_subset P Finset.subset_union_left,
    nat_abs_sum_coeff_support_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _

private theorem height_sum_le_sum_height_field_jacobian_criterion_main {σ α : Type} [DecidableEq σ] (S : Finset α)
    (f : α → MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (∑ s ∈ S, f s) ≤ ∑ s ∈ S, sum_nat_abs_coeffs_height_bounds_transfer (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sum_nat_abs_coeffs_height_bounds_transfer]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (height_add_le_coefficient_sum_height_bounds _ _).trans (by linarith)

private theorem sum_abs_coeffs_monomial_coefficient_sum_height_bounds {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [sum_nat_abs_coeffs_height_bounds_transfer, hc]
  · simp [sum_nat_abs_coeffs_height_bounds_transfer, support_monomial, hc, coeff_monomial]

private theorem l1_norm_truncation_decreases {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (homogenize_polynomial_polynomial_homogenization_height D b) ≤ sum_nat_abs_coeffs_height_bounds_transfer b := by
  classical
  refine (height_sum_le_sum_height_field_jacobian_criterion_main _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, sum_abs_coeffs_monomial_coefficient_sum_height_bounds]

private theorem log_height_sum_bound_auxiliary_vanishing_and_main_results {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (log_height_le_sum_log_height_one_height_bounds_valuations (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)

private theorem log_height_bound_algebraic_element {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ}
    (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : main_estimates_and_descent g p) (hq : main_estimates_and_descent g q) (zero_character_bounded_denominator : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => homogenize_polynomial_polynomial_homogenization_height g (![p, q] j)
  have hb : ∀ j, main_estimates_and_descent g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (homogenize_is_homogeneous_height_bounds_valuations fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have complex_sign_to_zmod2 : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, homogenize_eval_compat]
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
  have hB := mul_height_bound_le_power_finrank (F := F) h (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hsum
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

theorem main_result_5 : auxiliary_vanishing_via_height_bound_witness := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, zero_character_bounded_denominator, hx⟩
  have fiber_product_construction : ∀ b, id b ≤ G b := fun b => (le_round_up a b).trans (hs.1.2 b)
  have h_g_dominates : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le fiber_product_construction 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := log_height_bound_algebraic_element w hp hq zero_character_bounded_denominator hx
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

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open diophantine_approximation_height_bounds NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices

namespace log_height_bounds_2

variable {F : Type} [Field F] [NumberField F]

theorem log_height_of_specific_vector : logHeight (![0, 1, -1] : Fin 3 → F) = 0 := by
  rw [logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_neg,
      logHeight₁_one]

theorem finprod_ite_eq_pow {M : Type} [CommMonoid M] (a : M) {k g : ℕ} (hk : k ≤ g) :
    ∏ i : Fin g, (if (i : ℕ) < k then a else 1) = a ^ k := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < k then a else 1) g, Finset.prod_ite,
      Finset.prod_const_one,
    mul_one, Finset.prod_const]
  have h : (Finset.range g).filter (· < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

theorem log_height_product_bound_log_height_bounds_2 {τ ι : Type} [Fintype τ] [Fintype ι] (w : τ → F) (g : ℕ)
    (m : ι → τ →₀ ℕ)
    (hm : ∀ i l, m i l ≤ g) :
    logHeight (fun o : Option ι => o.elim 1 fun i => ∏ l, w l ^ m i l) ≤ g * ∑ l,
        logHeight₁ (w l) := by
  classical
  let x : τ × Fin g → Fin 2 → F := fun a => ![w a.1, 1]
  let f : Option ι → τ × Fin g → Fin 2 :=
    fun o => o.elim (fun _ => 1) fun i a => if (a.2 : ℕ) < m i a.1 then 0 else 1
  have hx : ∀ a, x a ≠ 0 := fun a h => one_ne_zero (congrFun h 1)
  have he : (fun o : Option ι => o.elim 1 fun i => ∏ l, w l ^ m i l) =
      (fun I : τ × Fin g → Fin 2 => ∏ a, x a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [x, f]
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, f, x, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← finprod_ite_eq_pow (w l) (hm i l)]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
  rw [he]
  refine (logHeight_comp_le _ _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq hx, Fintype.sum_prod_type]
  simp [x, ← logHeight₁_eq_logHeight, Finset.mul_sum]

theorem logHeight_bound_aeval {τ : Type} [Fintype τ] (w : τ → F) {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : main_estimates_and_descent g P) :
    logHeight₁ (aeval w P) ≤ finrank ℚ F * ((g + 1) * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  let v : Option (Σ m : P.support, Fin (P.coeff m).natAbs) → F :=
    fun o => o.elim 1 fun i => ∏ l, w l ^ (i.1 : τ →₀ ℕ) l
  let c : Fin 2 × Option (Σ m : P.support, Fin (P.coeff m).natAbs) → Fin 3 := fun left_cancel_J_mul_Jprime =>
    left_cancel_J_mul_Jprime.2.elim (if left_cancel_J_mul_Jprime.1 = 0 then 0 else 1) fun i => if left_cancel_J_mul_Jprime.1 =
        0 then (if 0 < P.coeff i.1 then 1 else 2) else 0
  let A := (![0, 1, -1] : Fin 3 → F) ∘ c
  have hA : logHeight A ≤ 0 := (logHeight_comp_le _ _).trans (log_height_of_specific_vector (F := F)).le
  have total_coeff_degree (i : Σ m : P.support, Fin (P.coeff m).natAbs) (l : τ) : (i.1 : τ →₀ ℕ) l ≤ g :=
    ((Finsupp.le_degree l (i.1 : τ →₀ ℕ)).trans (le_totalDegree i.1.2)).trans hP.1
  have boolean_component_weight : logHeight v ≤ g * ∑ l, logHeight₁ (w l) := log_height_product_bound_log_height_bounds_2 w g _ total_coeff_degree
  have log_height_bound (m : τ →₀ ℕ) (hm : m ∈ P.support) :
      (P.coeff m).natAbs • ((if 0 < P.coeff m then (1 : F) else -1) * ∏ l, w l ^ m l) =
        (P.coeff m : F) * ∏ l, w l ^ m l := by
    rw [nsmul_eq_mul, ← mul_assoc, Nat.cast_natAbs]
    have h0 : P.coeff m ≠ 0 := mem_support_iff.mp hm
    split_ifs with h
    · rw [abs_of_pos h, mul_one]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) h0), Int.cast_neg, neg_mul_neg, mul_one]
  have hsum : aeval w P = ∑ m ∈ P.support, (P.coeff m : F) * ∏ l, w l ^ m l := by
    simp [aeval_def, eval₂_eq']
  have hAv : (fun j => ∑ i, A (j, i) * v i) = ![aeval w P, 1] := by
    funext j
    fin_cases j
    · simp only [Fintype.sum_option, Fintype.sum_sigma, A, c, v, Function.comp_apply]
      simp [hsum, ← Finset.sum_coe_sort P.support]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← log_height_bound i i.2]
      split_ifs <;> simp
    · simp [Fintype.sum_option, A, c, v]
  have hcard : Real.log (Nat.card (Option (Σ m : P.support, Fin (P.coeff m).natAbs))) ≤
      (g + 1) * Real.log 2 := by
    have h1 : Nat.card (Option (Σ m : P.support, Fin (P.coeff m).natAbs)) ≤ 2 ^ (g + 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Finset.sum_coe_sort P.support fun m => (P.coeff m).natAbs, pow_succ]
      have := hP.2
      have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
      omega
    rw [show ((g : ℝ) + 1) * Real.log 2 =
        Real.log (2 ^ (g + 1)) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast h1)
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  rw [logHeight₁_eq_logHeight, ← hAv]
  refine (logHeight_linearMap_apply_le A v).trans ?_
  rw [totalWeight_eq_finrank]
  nlinarith [mul_le_mul_of_nonneg_left hcard hd]

theorem lower_bound_G_prime_log_height_bounds_2 {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (g : ℕ) : 2 * (g + 1) ^ 2 + 1 ≤ G' g := by
  have he : 3 ≤ (a + 10) ^ 2 := (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have hf (b : ℕ) : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := by
    have := h.1.2 b
    rwa [tower_growth_function_number_field_approximation_and_witt_vectors] at this
  have h_growth_axioms : (g + 2) ^ 3 ≤ G g :=
    ((Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) he)).trans (hf g)
  have fiber_product_construction : id ≤ G := fun b =>
    (Nat.le_add_left b (a + 2)).trans ((Nat.le_self_pow (by positivity) _).trans
        (by simpa [add_assoc, add_comm, add_left_comm] using hf b))
  have hG : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le fiber_product_construction 8 (G g)
  have hc : 2 * (g + 1) ^ 2 + 1 ≤ (g + 2) ^ 3 := by
    rw [show (g + 2) ^ 3 = g ^ 3 + 6 * g ^ 2 + 12 * g +
        8 by ring, show (g + 1) ^ 2 = g ^ 2 + 2 * g + 1 by ring]
    omega
  exact hc.trans (h_growth_axioms.trans (hG.trans (h.2 g)))

end log_height_bounds_2

open log_height_bounds_2 in
theorem prop_def_2_trivial : auxiliary_vanishing_via_height_bound_polynomial_root := by
  intro a G G' reduce_polynomial_identity_to_S g F τ _ _ _ w x R hR ⟨k, hk⟩ hx
  obtain ⟨p, poly_map_exists⟩ : ∃ p : Polynomial F, p = R.map (aeval w).toRingHom := ⟨_, rfl⟩
  have hcoeff : ∀ j, p.coeff j = aeval w (R.coeff j) := fun j => by
    rw [poly_map_exists, Polynomial.coeff_map]
    rfl
  have hp : p ≠ 0 := fun h => hk (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hpx : p.eval x = 0 := by
    rw [poly_map_exists, Polynomial.eval_map]
    exact hx
  have total_coeff_degree : p.natDegree ≤ g := by
    rw [poly_map_exists]
    exact Polynomial.natDegree_map_le.trans hR.1
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hH : ∑ l, logHeight₁ (w l) = (finrank ℚ F : ℝ) * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ht]
    field_simp
  have hS : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ =>
      div_nonneg (zero_le_logHeight₁ _) hd.le
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := ∑ l, ht (w l)
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have complexification_tensor_lift : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set B := d * ((g + 1) * Real.log 2) + g * (d * S)
  have complex_sign_to_zmod2 : ∀ j, logHeight₁ (p.coeff j) ≤ B := fun j => by
    have h := logHeight_bound_aeval w (hR.2 j)
    rw [hH] at h
    rw [hcoeff]
    exact h
  have hquot : ∀ j, logHeight₁ (p.coeff j / p.leadingCoeff) ≤ 2 * B := fun j => by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    have h2 : logHeight₁ p.leadingCoeff ≤ B := complex_sign_to_zmod2 p.natDegree
    linarith [complex_sign_to_zmod2 j]
  have hB : 0 ≤ B := by positivity
  have hsum : ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) ≤
      (g + 1) * (2 * B) := by
    calc ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff)
        ≤ ∑ _e : Fin (p.natDegree + 1), 2 * B := Finset.sum_le_sum fun e _ => hquot e
      _ = (p.natDegree + 1) * (2 * B) := by simp
      _ ≤ (g + 1) * (2 * B) := by
          gcongr
  have bounded_integral_power_and_root := bounded_height_framework.V.main_estimates_and_descent.root_height_bound_for_number_fields F p x hp hpx
  have co_intertwining := bounded_height_framework.V.main_estimates_and_descent.equal_sums_powers_main.log_height_coefficient.log_height_coeff_bound_lift_bound_coefficient_height_3 p hp
  have hc : (2 * ((g : ℝ) + 1) ^ 2 + 1) ≤ G' g := by exact_mod_cast lower_bound_G_prime_log_height_bounds_2 reduce_polynomial_identity_to_S g
  show logHeight₁ x / d ≤ _
  rw [div_le_iff₀ hd]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have key : (g + 1) * (2 * B) + d * Real.log 2 ≤ (2 * ((g : ℝ) + 1) ^ 2 + 1) * (1 + S) * d := by
    simp only [B]
    have h1 : (g : ℝ) * S ≤ (g + 1) * S := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left complexification_tensor_lift hd.le, mul_nonneg hd.le hS, mul_nonneg hg hS,
      mul_nonneg (mul_nonneg hd.le hS) hg, mul_nonneg hd.le hL, mul_nonneg (mul_nonneg hd.le hL) hg,
      mul_nonneg (mul_nonneg (mul_nonneg hd.le hL) hg) hg,
          mul_nonneg (mul_nonneg (mul_nonneg hd.le hS) hg) hg]
  calc logHeight₁ x ≤ (g + 1) * (2 * B) + d * Real.log 2 := by linarith
    _ ≤ (2 * ((g : ℝ) + 1) ^ 2 + 1) * (1 + S) * d := key
    _ ≤ G' g * (1 + S) * d := by gcongr
end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.single_point_extension
open Fintype (card)

namespace growth_function_dominance

theorem g_dominates_b_under {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (Nat.one_le_pow _ _ (by omega))

theorem iterate_grow_increasing {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (g_dominates_b_under hG _)

theorem double_g_bounded_by (a g : ℕ) : g * (g + g) ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem double_g_leq_Gprime {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have h_sub_ne_zero : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (iterate_grow_increasing h.1 8 g)
  exact (double_g_bounded_by a g).trans ((h.1.2 g).trans (h_sub_ne_zero.trans (h.2 g)))

end growth_function_dominance

open growth_function_dominance in
theorem prop_def_3_trivial : submatrix_determinant_properties := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA h_solution_exists
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, det_bound_divisibility, h_deformation⟩ := size_parameter_class.cramer_rule_determinant.matrix_rank_factorization M
  have he := nonzero_det_implies_injective M det_bound_divisibility
  obtain ⟨l₀, hl₀⟩ := annihilator_implies_extra_index M det_bound_divisibility h_solution_exists
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    extend_with_single_linear_algebra_extension e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have is_unit_preserved_under_ring_map : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = extend_with_single_linear_algebra_extension e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [extend_with_single_ring_hom]
    congr 1
    · funext k
      simp only [Function.comp_apply, is_unit_preserved_under_ring_map]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, is_unit_preserved_under_ring_map]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (double_g_leq_Gprime hS g)
  have bounded_height_matrix : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, main_estimates_and_descent g (N i j)) →
      main_estimates_and_descent (G' g) N.det := fun N hN =>
    polynomial_l1_norm_height.height_le_mono (by simpa using hsize) (polynomial_l1_norm_height.gheight_matrix_det N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have kernel_nonzero : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, extend_with_single_linear_algebra_extension, Pi.add_apply, he.extend_apply, Pi.single_apply, kernel_nonzero, ↓reduceIte,
          add_zero]
      refine bounded_height_matrix _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, extend_with_single_linear_algebra_extension, Pi.add_apply,
          Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩),
        Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact polynomial_l1_norm_height.height_bound_neg (bounded_height_matrix _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact polynomial_l1_norm_height.of_zero_x _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [extend_with_single_linear_algebra_extension, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact det_bound_divisibility
  · have h := cramer_rule_orthogonality M he l₀ h_deformation m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results

end

end
