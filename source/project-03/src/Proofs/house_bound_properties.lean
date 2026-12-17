import Mathlib.LinearAlgebra.Lagrange
import Proofs.log_height_subadditivity
import Proofs.height_subadditivity
import Proofs.height_normalization
import Proofs.height_power_multiplicativity

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

private theorem log_two_le_one_exponential_and_computability_lemmas : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem house_abs_bound_integer {K : Type} [Field K] [NumberField K] (z : ℤ) :
    log_height_single_element (z : K) ≤ |(z : ℝ)| := by
  have h1 := (height_axioms_height_and_lattice_definitions_2 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  linarith

private theorem house_bound_natural {K : Type} [Field K] [NumberField K] (m : ℕ) :
    log_height_single_element (m : K) ≤ m := by
  have h := house_abs_bound_integer (K := K) (m : ℤ)
  simpa using h

private theorem house_bound_neg_natural {K : Type} [Field K] [NumberField K] (m : ℕ) :
    log_height_single_element (-(m : K)) ≤ m := by
  have h := house_abs_bound_integer (K := K) (-(m : ℤ))
  simpa using h

private theorem house_mul_subadditive_exponential_and_computability_lemmas {K : Type} [Field K] [NumberField K] (a b : K) :
    log_height_single_element (a * b) ≤ log_height_single_element a + log_height_single_element b :=
  (height_subadditivity_from_normalization height_normalization_conjecture_theorem K a b).1

private theorem house_add_subadditive {K : Type} [Field K] [NumberField K] (a b : K) :
    log_height_single_element (a + b) ≤ log_height_single_element a + log_height_single_element b + Real.log 2 :=
  (height_subadditivity_from_normalization height_normalization_conjecture_theorem K a b).2

private theorem house_pow_homogeneous {K : Type} [Field K] [NumberField K] (a : K) (l : ℕ) :
    log_height_single_element (a ^ l) = l * log_height_single_element a := by
  have h := height_power_multiplicativity_from_normalization height_normalization_conjecture_theorem K a (l : ℤ)
  simpa using h

private theorem house_inv_eq_self {K : Type} [Field K] [NumberField K] (a : K) :
    log_height_single_element a⁻¹ = log_height_single_element a := by
  simpa using height_power_multiplicativity_from_normalization height_normalization_conjecture_theorem K a (-1)

def eval_bound_formula (E h n : ℕ) : ℕ := (E + 1) * (h + E * n + 1)

theorem eval_house_bound {K : Type} [Field K] [NumberField K] {p : K[X]} {E h n j : ℕ}
    (total_coeff_degree : p.natDegree ≤ E) (hh : ∀ l, log_height_single_element (p.coeff l) ≤ h) (hj : j ≤ n) :
    log_height_single_element (p.eval (j : K)) ≤ eval_bound_formula E h n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le total_coeff_degree)]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have log_height_bound_2 : ∀ l ∈ Finset.range (E + 1),
      log_height_single_element (p.coeff l * (j : K) ^ l) ≤ (h : ℝ) + E * n := by
    intro l hl
    have hl' : (l : ℝ) ≤ E := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := house_mul_subadditive_exponential_and_computability_lemmas (p.coeff l) ((j : K) ^ l)
    rw [house_pow_homogeneous] at h1
    have h2 := house_bound_natural (K := K) j
    have h3 : (l : ℝ) * log_height_single_element (j : K) ≤ E * n :=
      mul_le_mul hl' (h2.trans hj') ((height_axioms_height_and_lattice_definitions_2 K).2.2.1 _) (Nat.cast_nonneg E)
    linarith [hh l]
  have hsum := (height_axioms_height_and_lattice_definitions_2 K).1 ℕ (Finset.range (E + 1))
    (fun l => p.coeff l * (j : K) ^ l)
  have hle := Finset.sum_le_sum log_height_bound_2
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have nonvanishing_log_representation : ((E : ℝ) + 1) * Real.log 2 ≤ (E : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) log_two_le_one_exponential_and_computability_lemmas
  unfold eval_bound_formula
  push_cast at hle hsum ⊢
  linarith

private theorem prod_linear_coeff_house_bound {K : Type} [Field K] [NumberField K]
    (n : ℕ) (S : Finset ℕ) :
    (∀ l ∈ S, l ≤ n) → ∀ t, log_height_single_element ((∏ l ∈ S, (X - C (l : K))).coeff t) ≤
      3 ^ S.card * ((n : ℝ) + 1) := by
  have h0 : log_height_single_element (0 : K) ≤ 0 := by
    simpa using (height_axioms_height_and_lattice_definitions_2 K).1 Unit ∅ fun _ => (0 : K)
  induction S using Finset.induction_on with
  | empty =>
    intro _ t
    have h1 : log_height_single_element (1 : K) ≤ 0 := by
      simpa using (height_axioms_height_and_lattice_definitions_2 K).2.1 Unit ∅ fun _ => (0 : K)
    have hn : (0 : ℝ) ≤ 3 ^ (∅ : Finset ℕ).card * ((n : ℝ) + 1) := by positivity
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · linarith
    · linarith
  | insert a S ha ih =>
    intro hS t
    have hS' : ∀ l ∈ S, l ≤ n := fun l hl => hS l (Finset.mem_insert_of_mem hl)
    have han : (a : ℝ) ≤ n := by exact_mod_cast hS a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hF : 0 ≤ (3 : ℝ) ^ S.card * ((n : ℝ) + 1) := by positivity
    have spectrum_map_composition_2 : (n : ℝ) + 1 ≤ 3 ^ S.card * ((n : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have norm_map_le_x : log_height_single_element ((X * ∏ l ∈ S, (X - C (l : K))).coeff t) ≤
        3 ^ S.card * ((n : ℝ) + 1) := by
      cases t with
      | zero => rw [coeff_X_mul_zero]; exact h0.trans hF
      | succ t => rw [coeff_X_mul]; exact ih hS' t
    have co_intertwining : ((X - C (a : K)) * ∏ l ∈ S, (X - C (l : K))).coeff t =
        (X * ∏ l ∈ S, (X - C (l : K))).coeff t +
          (-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      ring
    rw [co_intertwining]
    have h1 := house_add_subadditive ((X * ∏ l ∈ S, (X - C (l : K))).coeff t)
      ((-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t)
    have h2 := house_mul_subadditive_exponential_and_computability_lemmas (-(a : K)) ((∏ l ∈ S, (X - C (l : K))).coeff t)
    have h3 := house_bound_neg_natural (K := K) a
    have h4 := ih hS' t
    have nonvanishing_log_representation := log_two_le_one_exponential_and_computability_lemmas
    linarith

def coeff_bound_formula (n H : ℕ) : ℕ :=
  (n + 1) * (H + (n + 1) * n + 3 ^ (n + 1) * (n + 1) + 1)

theorem coeff_house_bound_from_evals {K : Type} [Field K] [NumberField K] {q : K[X]} {n H : ℕ}
    (total_coeff_degree : q.natDegree ≤ n) (complex_sign_to_zmod2 : ∀ j ≤ n, log_height_single_element (q.eval (j : K)) ≤ H) (t : ℕ) :
    log_height_single_element (q.coeff t) ≤ coeff_bound_formula n H := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => (j : K)) (Finset.range (n + 1) : Set ℕ) :=
    fun a _ b _ hab => Nat.cast_injective hab
  have h_deriv_degree_le : q.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range, degree_lt_iff_coeff_zero]
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hq := Lagrange.eq_interpolate hinj h_deriv_degree_le
  have hbasis : ∀ j, Lagrange.basis (Finset.range (n + 1)) (fun j : ℕ => (j : K)) j =
      C (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        ∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K)) := by
    intro j
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
  have hcoeff : q.coeff t = ∑ j ∈ Finset.range (n + 1), q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) := by
    conv_lhs => rw [hq]
    rw [Lagrange.interpolate_apply, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbasis j, coeff_C_mul, coeff_C_mul]
  rw [hcoeff]
  have log_height_bound_2 : ∀ j ∈ Finset.range (n + 1), log_height_single_element (q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)) ≤
      (H : ℝ) + (n + 1) * n + 3 ^ (n + 1) * (n + 1) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hmem : ∀ l ∈ (Finset.range (n + 1)).erase j, l ≤ n := fun l hl =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
    have hcard : ((Finset.range (n + 1)).erase j).card ≤ n + 1 :=
      Finset.card_erase_le.trans (Finset.card_range _).le
    have h_antidiag_card_bound : (((Finset.range (n + 1)).erase j).card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
    have hc : log_height_single_element (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) ≤
        (n + 1) * n := by
      have hp := (height_axioms_height_and_lattice_definitions_2 K).2.1 ℕ ((Finset.range (n + 1)).erase j)
        (fun l => ((j : K) - l)⁻¹)
      have hl : ∀ l ∈ (Finset.range (n + 1)).erase j, log_height_single_element (((j : K) - l)⁻¹) ≤ n := by
        intro l hl
        rw [house_inv_eq_self]
        have h1 := house_abs_bound_integer (K := K) ((j : ℤ) - l)
        push_cast at h1
        have hl' : (l : ℝ) ≤ n := by exact_mod_cast hmem l hl
        have hab : |(j : ℝ) - l| ≤ n :=
          abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)],
            by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
        linarith
      have pfaffian_as_determinant_of_submatrix := Finset.sum_le_sum hl
      beta_reduce at hp pfaffian_as_determinant_of_submatrix
      rw [Finset.sum_const, nsmul_eq_mul] at pfaffian_as_determinant_of_submatrix
      have h3 : (((Finset.range (n + 1)).erase j).card : ℝ) * n ≤ (n + 1) * n :=
        mul_le_mul_of_nonneg_right h_antidiag_card_bound (Nat.cast_nonneg n)
      linarith
    have hP := prod_linear_coeff_house_bound (K := K) n ((Finset.range (n + 1)).erase j)
      hmem t
    have house_pow_le_pow_house : (3 : ℝ) ^ ((Finset.range (n + 1)).erase j).card ≤ 3 ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hP' : log_height_single_element ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) ≤
        3 ^ (n + 1) * ((n : ℝ) + 1) :=
      hP.trans (mul_le_mul_of_nonneg_right house_pow_le_pow_house (by positivity))
    have h1 := house_mul_subadditive_exponential_and_computability_lemmas (q.eval (j : K))
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h2 := house_mul_subadditive_exponential_and_computability_lemmas (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹)
      ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h3 := complex_sign_to_zmod2 j hjn
    linarith
  have hsum := (height_axioms_height_and_lattice_definitions_2 K).1 ℕ (Finset.range (n + 1)) (fun j => q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t))
  have hle := Finset.sum_le_sum log_height_bound_2
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have nonvanishing_log_representation : ((n : ℝ) + 1) * Real.log 2 ≤ (n : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) log_two_le_one_exponential_and_computability_lemmas
  unfold coeff_bound_formula
  push_cast at hle hsum ⊢
  linarith

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
