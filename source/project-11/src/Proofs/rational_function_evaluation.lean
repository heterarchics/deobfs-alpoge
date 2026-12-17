module

public import Proofs.regular_point_evaluation

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
variable {K : Type} [Field K]

abbrev binomial_poly_def : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev teichm_ller_lift (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem eval_X_sub_C (c : K) : binomial_poly_def (X - C c) = teichm_ller_lift c := by simp
theorem eval_ne_zero_of_ne_zero {p : K[X]} (h : p ≠ 0) : binomial_poly_def p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem ne_zero_filtration_weighted_representation (c : K) : teichm_ller_lift c ≠ 0 := eval_X_sub_C c ▸ eval_ne_zero_of_ne_zero (X_sub_C_ne_zero c)
theorem denom_mul_ratFunc (r : RatFunc K) : binomial_poly_def r.denom * r = binomial_poly_def r.num := by
  have h := eval_ne_zero_of_ne_zero r.denom_ne_zero
  rw [mul_comm, ← eq_div_iff h, r.num_div_denom]

theorem eval_div_eval_at_point {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : regular_at_point (c : OnePoint K) (binomial_poly_def p / binomial_poly_def q) :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem eval_infty_iff_intDegree_le_zero {r : RatFunc K} : regular_at_point OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem eval_mul_of_eval {s : OnePoint K} {r r' : RatFunc K} (h : regular_at_point s r) (h' : regular_at_point s r') : regular_at_point s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [eval_infty_iff_intDegree_le_zero] at *
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    rw [RatFunc.intDegree_mul hr hr']; omega
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem eval_add_of_eval {s : OnePoint K} {r r' : RatFunc K} (h : regular_at_point s r) (h' : regular_at_point s r') : regular_at_point s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [eval_infty_iff_intDegree_le_zero] at *
    rcases eq_or_ne r' 0 with rfl | hr'
    · simpa using h
    rcases eq_or_ne (r + r') 0 with h₀ | h₀
    · simp [h₀]
    exact (RatFunc.intDegree_add_le hr' h₀).trans (max_le h h')
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem eval_C_always_defined (s : OnePoint K) (a : K) : regular_at_point s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => simp [eval_infty_iff_intDegree_le_zero]
  | coe c => simp [regular_at_point]

def computable_with_exp_bound (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | regular_at_point s r}
  mul_mem' := eval_mul_of_eval
  add_mem' := eval_add_of_eval
  algebraMap_mem' := eval_C_always_defined s

theorem mem_subalgebra_at_point_iff {s : OnePoint K} {r : RatFunc K} : r ∈ computable_with_exp_bound s ↔ regular_at_point s r := Iff.rfl
theorem eval_C_mem_subalgebra_at_point (c : K) (p : K[X]) : binomial_poly_def p ∈ computable_with_exp_bound (c : OnePoint K) := by simp [mem_subalgebra_at_point_iff, regular_at_point]
theorem mem_subalgebra_at_point (c c' : K) : teichm_ller_lift c' ∈ computable_with_exp_bound (c : OnePoint K) := eval_X_sub_C c' ▸ eval_C_mem_subalgebra_at_point c _
theorem eval_div_eval_mem_subalgebra_at_point {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : binomial_poly_def p / binomial_poly_def q ∈ computable_with_exp_bound (c : OnePoint K) :=
  eval_div_eval_at_point p hq
theorem inverse_unit_in_M {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (binomial_poly_def q)⁻¹ ∈ computable_with_exp_bound (c : OnePoint K) := by
  simpa using eval_div_eval_mem_subalgebra_at_point 1 hq
theorem pow_mem_subalgebra_at_point (c : K) {a : ℤ} (ha : 0 ≤ a) : teichm_ller_lift c ^ a ∈ computable_with_exp_bound (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (mem_subalgebra_at_point c c) a

theorem int_degree_X_pow (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rcases a with n | n
  · simpa using h n
  · rw [zpow_negSucc, RatFunc.intDegree_inv, h]; rfl

theorem vanish_at_infty_iff_degree_bound (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (binomial_poly_def p / binomial_poly_def q) ∈ computable_with_exp_bound (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [mem_subalgebra_at_point_iff, eval_infty_iff_intDegree_le_zero, RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
    (div_ne_zero (eval_ne_zero_of_ne_zero hp) (eval_ne_zero_of_ne_zero hq)), RatFunc.intDegree_div (eval_ne_zero_of_ne_zero hp) (eval_ne_zero_of_ne_zero hq),
    int_degree_X_pow, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem vanish_at_infty_of_degree_bound (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (binomial_poly_def p / binomial_poly_def q) ∈ computable_with_exp_bound (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (vanish_at_infty_iff_degree_bound a hp hq).2 h
theorem X_pow_nonpos_vanishes_at_infty {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ computable_with_exp_bound (OnePoint.infty : OnePoint K) := by
  rwa [mem_subalgebra_at_point_iff, eval_infty_iff_intDegree_le_zero, int_degree_X_pow]

theorem root_multiplicity_from_valuation {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ computable_with_exp_bound (c : OnePoint K))
    (h : binomial_poly_def p = teichm_ller_lift c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hc : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hr (dvd_iff_isRoot.1 hd)).pow_left
  refine hc.dvd_of_dvd_mul_left ⟨r.num, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, map_mul, map_pow, eval_X_sub_C, h, ← denom_mul_ratFunc r]
  ring

theorem taylor_coeff_vanishing {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  have h' := _root_.map_dvd (taylorAlgHom c) h
  simp only [map_pow, map_sum, map_smul, map_sub, taylorAlgHom_apply, taylor_X, taylor_C, add_sub_cancel_right] at h'
  have := X_pow_dvd_iff.1 h' j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section indexing_map_density_and_fiber_bounds
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def prod_linear_factors_filtration_weighted_representation : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem prod_linear_factors_monic_filtration_weighted_representation : (prod_linear_factors_filtration_weighted_representation b n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem prod_linear_factors_ne_zero : prod_linear_factors_filtration_weighted_representation b n ≠ 0 := (prod_linear_factors_monic_filtration_weighted_representation b n).ne_zero
theorem prod_linear_factors_nat_degree : (prod_linear_factors_filtration_weighted_representation b n).natDegree = ∑ v, n v := by
  rw [prod_linear_factors_filtration_weighted_representation, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp [natDegree_pow]
variable {b}
theorem prod_linear_factors_eval_nonzero {s : K} (hs : ∀ v, s ≠ b v) : (prod_linear_factors_filtration_weighted_representation b n).eval s ≠ 0 := by
  rw [prod_linear_factors_filtration_weighted_representation, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by simp [sub_eq_zero, hs v]
theorem prod_linear_factors_factor_at_root (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ prod_linear_factors_filtration_weighted_representation b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_, (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp [sub_eq_zero, hb.eq_iff, (Finset.ne_of_mem_erase hw).symm]
end indexing_map_density_and_fiber_bounds

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
