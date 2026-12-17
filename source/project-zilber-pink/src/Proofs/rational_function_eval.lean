module
public import Proofs.sl2_rational_approximation

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
variable {K : Type} [Field K]

abbrev to_mvpolynomial : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev teichm_ller_lift (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem algebraic_map_linear_poly (c : K) : to_mvpolynomial (X - C c) = teichm_ller_lift c := by simp [to_mvpolynomial, teichm_ller_lift]
theorem eval_ne_zero_of_ne_zero {p : K[X]} (h : p ≠ 0) : to_mvpolynomial p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem ne_zero_filtration_weighted_representation (c : K) : teichm_ller_lift c ≠ 0 := algebraic_map_linear_poly c ▸ eval_ne_zero_of_ne_zero (X_sub_C_ne_zero c)
theorem algebraic_map_mul_denom (r : RatFunc K) : to_mvpolynomial r.denom * r = to_mvpolynomial r.num := by
  rw [mul_comm, ← (div_eq_iff (eval_ne_zero_of_ne_zero r.denom_ne_zero)).1 (RatFunc.num_div_denom r)]

theorem eval_quotient_nonvanishing_denom {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : is_regular_at_point (c : OnePoint K) (to_mvpolynomial p / to_mvpolynomial q) := by
  obtain ⟨d, hd⟩ := (RatFunc.denom_dvd (q := q) (by rintro rfl; simp at hq)).2 ⟨p, rfl⟩
  exact fun h0 => hq (by rw [hd, eval_mul]; exact mul_eq_zero_of_left h0 _)

theorem eval_infty_iff_intDegree_le_zero {r : RatFunc K} : is_regular_at_point OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem eval_mul_closure {s : OnePoint K} {r r' : RatFunc K} (h : is_regular_at_point s r) (h' : is_regular_at_point s r') : is_regular_at_point s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r * r').intDegree ≤ 0
    rcases eq_or_ne r 0 with rfl | hr
    · simp [RatFunc.intDegree_zero]
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp [RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_mul hr hr').trans_le (add_nonpos h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_mul_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem eval_add_closure {s : OnePoint K} {r r' : RatFunc K} (h : is_regular_at_point s r) (h' : is_regular_at_point s r') : is_regular_at_point s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r + r').intDegree ≤ 0
    rcases eq_or_ne r' 0 with rfl | hr'
    · rw [add_zero]; exact h
    rcases eq_or_ne (r + r') 0 with hs | hs
    · simp [hs, RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_add_le hr' hs).trans (max_le h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_add_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem eval_constant_always (s : OnePoint K) (a : K) : is_regular_at_point s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => exact (RatFunc.intDegree_C a).le
  | coe c => exact (show (RatFunc.C a).denom.eval c ≠ 0 by simp [RatFunc.denom_C])

def main_hypotheses_bundle_automorphic_transfer_framework_2 (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | is_regular_at_point s r}
  mul_mem' := eval_mul_closure
  add_mem' := eval_add_closure
  algebraMap_mem' := eval_constant_always s

theorem mem_relation_subalgebra {s : OnePoint K} {r : RatFunc K} : r ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 s ↔ is_regular_at_point s r := Iff.rfl
theorem poly_in_local_ring (c : K) (p : K[X]) : to_mvpolynomial p ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K) :=
  show (to_mvpolynomial p).denom.eval c ≠ 0 by simp [RatFunc.denom_algebraMap]
theorem mem_subalgebra_at_point (c c' : K) : teichm_ller_lift c' ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K) := algebraic_map_linear_poly c' ▸ poly_in_local_ring c _
theorem quotient_in_local_ring {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : to_mvpolynomial p / to_mvpolynomial q ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K) := eval_quotient_nonvanishing_denom p hq
theorem inverse_denom_in_local_ring {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (to_mvpolynomial q)⁻¹ ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K) := by simpa using quotient_in_local_ring 1 hq
theorem pow_mem_subalgebra_at_point (c : K) {a : ℤ} (ha : 0 ≤ a) : teichm_ller_lift c ^ a ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (mem_subalgebra_at_point c c) a

theorem int_degree_of_X_pow (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, h]

theorem X_pow_times_frac_infty_iff (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (to_mvpolynomial p / to_mvpolynomial q) ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [mem_relation_subalgebra]
  change _ ≤ 0 ↔ _
  rw [RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
      (div_ne_zero (eval_ne_zero_of_ne_zero hp) (eval_ne_zero_of_ne_zero hq)),
    int_degree_of_X_pow, RatFunc.intDegree_div (eval_ne_zero_of_ne_zero hp) (eval_ne_zero_of_ne_zero hq),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem X_pow_times_frac_infty_sufficient (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (to_mvpolynomial p / to_mvpolynomial q) ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  exact (X_pow_times_frac_infty_iff a hp hq).2 h
theorem x_pow_neg_at_infinity {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (OnePoint.infty : OnePoint K) :=
  mem_relation_subalgebra.2 (show (RatFunc.X ^ a : RatFunc K).intDegree ≤ 0 by rw [int_degree_of_X_pow]; exact ha)

theorem valuation_ring_factor_of_root {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ main_hypotheses_bundle_automorphic_transfer_framework_2 (c : OnePoint K))
    (h : to_mvpolynomial p = teichm_ller_lift c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hd : r.denom.eval c ≠ 0 := mem_relation_subalgebra.1 hr
  have key : to_mvpolynomial (p * r.denom) = to_mvpolynomial ((X - C c) ^ j * r.num) := by
    simp only [map_mul, map_pow, algebraic_map_linear_poly, h, ← algebraic_map_mul_denom]
    ring
  have hdvd : (X - C c) ^ j ∣ p * r.denom :=
    ⟨r.num, IsFractionRing.injective K[X] (RatFunc K) key⟩
  have hcop : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).pow_left
  exact hcop.dvd_of_dvd_mul_right hdvd

theorem coeff_vanishes_higher_order_divisibility {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  obtain ⟨g, hg⟩ := h
  have hc := congrArg (fun q => q.comp (X + C c)) hg
  simp only [sum_comp, smul_comp, pow_comp, sub_comp, X_comp, C_comp, mul_comp,
    add_sub_cancel_right] at hc
  have := X_pow_dvd_iff.1 ⟨_, hc⟩ j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section indexing_map_density_and_fiber_bounds
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def prod_linear_factors_filtration_weighted_representation : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem prod_pow_x_minus_c_is_monic : (prod_linear_factors_filtration_weighted_representation b n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem prod_linear_factors_ne_zero : prod_linear_factors_filtration_weighted_representation b n ≠ 0 := (prod_pow_x_minus_c_is_monic b n).ne_zero
theorem prod_pow_x_minus_c_nat_degree : (prod_linear_factors_filtration_weighted_representation b n).natDegree = ∑ v, n v := by
  rw [prod_linear_factors_filtration_weighted_representation, natDegree_prod_of_monic (h := fun _ _ => (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]
variable {b}
theorem prod_pow_x_minus_c_nonzero_eval {s : K} (hs : ∀ v, s ≠ b v) : (prod_linear_factors_filtration_weighted_representation b n).eval s ≠ 0 := by
  rw [prod_linear_factors_filtration_weighted_representation, eval_prod, Finset.prod_ne_zero_iff]
  exact fun v _ => by simpa [eval_pow] using pow_ne_zero (n v) (sub_ne_zero.2 (hs v))
theorem prod_pow_x_minus_c_factorization (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ prod_linear_factors_filtration_weighted_representation b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_,
    (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 fun e => Finset.ne_of_mem_erase hw (hb e).symm)
end indexing_map_density_and_fiber_bounds

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
