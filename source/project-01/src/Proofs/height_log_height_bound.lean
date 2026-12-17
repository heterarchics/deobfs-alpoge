import Proofs.height_bound_nullstellensatz
import Proofs.multivar_poly_construction_2
set_option autoImplicit false

attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

namespace parametrization_bound_main_framework.diophantine_log_height_bounds
end parametrization_bound_main_framework.diophantine_log_height_bounds
namespace effective_nullstellensatz_2.diophantine_log_height_bounds
open parametrization_bound_main_framework parametrization_bound_main_framework.diophantine_log_height_bounds
variable [height_bound_class]
open MvPolynomial Height Matrix
open E291425 (dual_algebraic_closure_Q)
noncomputable section

theorem division_cast_commutes (a b : carrier_type) : ((a / b : carrier_type) : dual_algebraic_closure_Q) = (a : dual_algebraic_closure_Q) / (b : dual_algebraic_closure_Q) := map_div₀ (algebraMap carrier_type dual_algebraic_closure_Q) a b
theorem cast_ne_zero_2 {a : carrier_type} (h : a ≠ 0) : (a : dual_algebraic_closure_Q) ≠ 0 := (map_ne_zero (algebraMap carrier_type dual_algebraic_closure_Q)).2 h
theorem smul_eq_mul_cast (a : carrier_type) (x : dual_algebraic_closure_Q) : a • x = (a : dual_algebraic_closure_Q) * x := Algebra.smul_def a x
theorem empty_columns_is_zero : (0 : ℝ) < Module.finrank ℚ carrier_type := Nat.cast_pos.2 Module.finrank_pos

theorem log_height_pair_eq_logHeight1 (x : carrier_type) : height_chain_conjectures.log_house ![1, x] = logHeight₁ x / Module.finrank ℚ carrier_type := by
  rw [height_chain_conjectures.log_house, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem logHeight_nat_bound (n : ℕ) : logHeight₁ (n : carrier_type) ≤ Module.finrank ℚ carrier_type * n := by
  have := logHeight₁_sum_le (Finset.range n) fun _ => (1 : carrier_type)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_one, logHeight₁_one, smul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) empty_columns_is_zero.le)

theorem hint (k : ℤ) : logHeight₁ (k : carrier_type) ≤ Module.finrank ℚ carrier_type * k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.cast_natCast, Int.natAbs_natCast]; exact logHeight_nat_bound n
  · rw [Int.cast_neg, logHeight₁_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]; exact logHeight_nat_bound n

theorem log_height_division_bound {κ : Type} [Fintype κ] (r : κ → carrier_type) (i j : κ) : height_chain_conjectures.log_house ![1, r i / r j] ≤ height_chain_conjectures.log_house r := by
  rw [log_height_pair_eq_logHeight1, logHeight₁_div_eq_logHeight, height_chain_conjectures.log_house]
  refine div_le_div_of_nonneg_right ?_ empty_columns_is_zero.le
  calc logHeight ![r i, r j] = logHeight (r ∘ ![i, j]) := by
        congr 1; funext l; fin_cases l <;> rfl
    _ ≤ logHeight r := logHeight_comp_le _ _

theorem quadratic_times_pow_two_le_T6 (g : ℕ) : (2 + g * g) * 2 ^ g ≤ hilbert_function_degree_bounds.T 6 g := by
  have a0 : hilbert_function_degree_bounds.Le 0 (hilbert_function_degree_bounds.T 0 g) g := hilbert_function_degree_bounds.Le.le_of_le_R (hilbert_function_degree_bounds.shifted_iterate_le_self 0 g)
  have h2 : hilbert_function_degree_bounds.Le 2 (hilbert_function_degree_bounds.T 0 g) (2 + g * g) := (hilbert_function_degree_bounds.Le.le_of_le_default (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : hilbert_function_degree_bounds.Le 2 (hilbert_function_degree_bounds.T 0 g) (2 ^ g) := (hilbert_function_degree_bounds.Le.le_of_le_default (j := 0) (a := 2)).pow a0
  exact hilbert_function_degree_bounds.T_inequality_via_sum_indices 3 0 (h2.mul h3)

theorem double_n_squared_le_T10 (n : ℕ) : 2 * n * n ≤ hilbert_function_degree_bounds.T 10 n := by
  have a0 : hilbert_function_degree_bounds.Le 0 (hilbert_function_degree_bounds.T 0 n) n := hilbert_function_degree_bounds.Le.le_of_le_R (hilbert_function_degree_bounds.shifted_iterate_le_self 0 n)
  have h1 : hilbert_function_degree_bounds.Le 1 (hilbert_function_degree_bounds.T 0 n) (2 * n) := (hilbert_function_degree_bounds.Le.le_of_le_default (j := 0) (a := 2)).mul a0
  exact hilbert_function_degree_bounds.T_inequality_via_sum_indices 2 0 (h1.mul (a0.mono (k := 1)))

theorem logHeight_le_sum_logHeight1 {κ : Type} [Fintype κ] (x : κ → carrier_type) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → carrier_type := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := carrier_type) (x := t) t0
  let f : κ → κ → Fin 2 := fun l l' => if l' = l then 1 else 0
  have hx : x = (fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f := by
    funext l
    simp only [Function.comp, f, t]
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  calc logHeight x = logHeight ((fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f) := congrArg logHeight hx
    _ ≤ _ := logHeight_comp_le _ _
    _ = ∑ l, logHeight (t l) := e
    _ = ∑ l, logHeight₁ (x l) := Finset.sum_congr rfl fun l _ => by
        rw [logHeight₁_eq_logHeight, logHeight_swap]

theorem ev_field_point_unit (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → carrier_type) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions g R) (hU : 1 ≤ U) (hc : effective_nullstellensatz_2.M.ge_pow_two U c) :
    height_chain_conjectures.log_house ![1, aeval c R] ≤ (hilbert_function_degree_bounds.T 6 g : ℕ) * U := by
  classical
  obtain ⟨total_coeff_degree, hsum⟩ := hR
  rw [log_height_pair_eq_logHeight1, div_le_iff₀ empty_columns_is_zero, mul_assoc]
  have hc' : ∀ i, logHeight₁ (c i) ≤ U * Module.finrank ℚ carrier_type := fun i => (div_le_iff₀ empty_columns_is_zero).1 (log_height_pair_eq_logHeight1 (c i) ▸ hc i)
  have hd : (Module.finrank ℚ carrier_type : ℝ) ≤ U * Module.finrank ℚ carrier_type := le_mul_of_one_le_left empty_columns_is_zero.le hU
  clear hc hU
  generalize U * Module.finrank ℚ carrier_type = U at hc' hd ⊢
  have h_bound_54 : (0 : ℝ) ≤ U := empty_columns_is_zero.le.trans hd
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have log_height_bound_2 : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : carrier_type) * ∏ i, c i ^ a i) ≤
      U * (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add ((hint _).trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans total_coeff_degree)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) h_bound_54)
      _ = g * g * U := by ring
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank]
  have hs := Finset.sum_le_sum log_height_bound_2
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have nonvanishing_log_representation : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_bound_54
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (hilbert_function_degree_bounds.T 6 g : ℕ) := by exact_mod_cast quadratic_times_pow_two_le_T6 g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h1 := mul_le_mul hd (nonvanishing_log_representation.trans hA) (Real.log_natCast_nonneg _) h_bound_54
  have h2 := mul_le_mul_of_nonneg_left hS1 h_bound_54
  have hTU := mul_le_mul_of_nonneg_right hT h_bound_54
  linarith

theorem ev : effective_nullstellensatz_2.M.height_estimates := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => ev_field_point_unit γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [log_height_pair_eq_logHeight1, log_height_pair_eq_logHeight1, log_height_pair_eq_logHeight1, ← add_div, div_eq_mul_inv a]
    exact div_le_div_of_nonneg_right ((logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])) empty_columns_is_zero.le
  · rw [log_height_pair_eq_logHeight1, div_le_iff₀' empty_columns_is_zero]; exact logHeight_nat_bound n

end
end effective_nullstellensatz_2.diophantine_log_height_bounds

