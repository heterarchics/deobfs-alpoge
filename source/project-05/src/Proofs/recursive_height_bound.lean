module
public import Proofs.diophantine_approximation_bounds_2
public import Proofs.diophantine_coefficient_bound

@[expose] public section

namespace valuation_height_bounds_4

open Real Polynomial diophantine_approximation_height_bounds NumberField

def separable_polynomial_height_bound_valuation_height_bounds_5 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree ≤ n →
    n ≤ f.natDegree + 1 → ∀ partial_sum_of_derivative_norms : ℕ, 2 ≤ partial_sum_of_derivative_norms → (∀ i, |f.coeff i| ≤ (partial_sum_of_derivative_norms : ℤ)) →
      ∀ a b : ℤ, IsCoprime a b → eval_two_var_poly n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (partial_sum_of_derivative_norms : ℝ) ^ A n j * |((eval_two_var_poly n f a b : ℤ) : ℝ)|

def recursive_bound_step_valuation_height_bounds_5 (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ :=
  reindex_bound_function M n j + M (n - 1) j

private lemma natAbs_cast_le_abs {F : ℤ} (h : F ≠ 0) : (radical_diophantine_approximation_height_bounds F.natAbs : ℝ) ≤ |(F : ℝ)| := by
  have h1 : radical_diophantine_approximation_height_bounds F.natAbs ≤ F.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 h) (Nat.prod_primeFactors_dvd _)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h1

private lemma resultant_degree_eq (f : ℤ[X]) (a b : ℤ) :
    eval_two_var_poly f.natDegree f a b = homogenized_polynomial_value f a b := rfl

private lemma resultant_degree_plus_one_eq_b_times (f : ℤ[X]) (a b : ℤ) :
    eval_two_var_poly (f.natDegree + 1) f a b = b * homogenized_polynomial_value f a b := by
  rw [eval_two_var_poly, homogenized_polynomial_value, Finset.sum_range_succ _ (f.natDegree + 1),
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), Finset.mul_sum]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.sub_add_comm hi', pow_succ]
  ring

theorem recursive_bound_satisfies_height_property {M : ℕ → ℕ → ℕ} (h : resultant_height_bound_explicit M) :
    separable_polynomial_height_bound_valuation_height_bounds_5 (recursive_bound_step_valuation_height_bounds_5 M) := by
  intro n j f hsep h1 h2 partial_sum_of_derivative_norms h_def_2 h_deg a b hab hF
  have h_partial_sum_ge_one : (1 : ℝ) ≤ partial_sum_of_derivative_norms := by exact_mod_cast (by omega : 1 ≤ partial_sum_of_derivative_norms)
  rcases (by omega : n = f.natDegree ∨ n = f.natDegree + 1) with hn | hn
  · subst hn
    rw [resultant_degree_eq] at hF ⊢
    have hT := bound_property_from h f.natDegree j f hsep rfl partial_sum_of_derivative_norms h_def_2 h_deg
      a b hab hF
    refine hT.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact pow_le_pow_right₀ h_partial_sum_ge_one (Nat.le_add_right _ _)
  · subst hn
    rw [resultant_degree_plus_one_eq_b_times] at hF ⊢
    have hR := h f hsep partial_sum_of_derivative_norms j h_def_2 h_deg a b hab hF
    have exp_nilpotent_intertiner : ((f.natDegree : ℕ) : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
        ((f.natDegree + 1 : ℕ) : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
      push_cast; ring
    rw [exp_nilpotent_intertiner] at hR
    refine hR.trans (mul_le_mul ?_ (natAbs_cast_le_abs hF) (Nat.cast_nonneg _)
      (pow_nonneg (by positivity) _))
    refine pow_le_pow_right₀ h_partial_sum_ge_one ?_
    simp only [recursive_bound_step_valuation_height_bounds_5, Nat.add_sub_cancel]
    exact Nat.le_add_left _ _

theorem recursive_bound_computable {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (recursive_bound_step_valuation_height_bounds_5 M) := by
  have hsub : Computable₂ fun n _ : ℕ => n - 1 :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp
  have hpred : Computable₂ fun n j : ℕ => M (n - 1) j := hM.comp₂ hsub Computable.snd
  exact (Primrec.nat_add.to_comp : Computable₂ (· + · : ℕ → ℕ → ℕ)).comp₂ hM hpred

theorem recursive_bound_monotone {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n)
    (n j : ℕ) : recursive_bound_step_valuation_height_bounds_5 M n j ≤ recursive_bound_step_valuation_height_bounds_5 M' n j :=
  Nat.add_le_add (hMM' n j) (hMM' (n - 1) j)

theorem height_property_implies_main {A : ℕ → ℕ → ℕ}
    (h : separable_polynomial_height_bound_valuation_height_bounds_5 A) : bounded_coefficient_diophantine_bound := by
  intro n ε hε
  set j := ⌈1 / ε⌉₊ with hj
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep h1 h2 partial_sum_of_derivative_norms h_def_2 h_deg a b hab hF
  set H := ⌈partial_sum_of_derivative_norms⌉₊ with hH
  have h_sum_le_ceil : partial_sum_of_derivative_norms ≤ H := Nat.le_ceil partial_sum_of_derivative_norms
  have h_coeff_vanishes_3 : 2 ≤ H := by exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  have h_coeff_bound_7 : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    have : ((|f.coeff i| : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := by
      push_cast; exact (h_deg i).trans h_sum_le_ceil
    exact_mod_cast this
  have hW := h n j f hsep h1 h2 H h_coeff_vanishes_3 h_coeff_bound_7 a b hab hF
  have hmax : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases ha : a = 0
    · subst ha
      have hb : IsUnit b := isCoprime_zero_left.1 hab
      rcases Int.isUnit_iff.1 hb with rfl | rfl <;> simp
    · exact le_max_of_le_left (by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha)
  have poly_subst_rename : 1 / ((j : ℝ) + 1) ≤ ε := by
    have hcj : 1 / ε ≤ j := Nat.le_ceil _
    rw [div_le_iff₀ hε] at hcj
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpowle : (H : ℝ) ^ A n j ≤ partial_sum_of_derivative_norms ^ (2 * (A n j : ℝ)) := by
    have one_le_h : (H : ℝ) ≤ partial_sum_of_derivative_norms ^ 2 := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ partial_sum_of_derivative_norms)
      nlinarith
    rw [Real.rpow_mul (by linarith), Real.rpow_two, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) one_le_h _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hmax (by linarith)
    _ ≤ (H : ℝ) ^ A n j * |((eval_two_var_poly n f a b : ℤ) : ℝ)| := hW
    _ ≤ partial_sum_of_derivative_norms ^ (2 * (A n j : ℝ)) * |((eval_two_var_poly n f a b : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_right hpowle (abs_nonneg _)

end valuation_height_bounds_4
