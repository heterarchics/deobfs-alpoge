import Mathlib
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

open Polynomial Finset Lagrange

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.index_type_main
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {v : ℕ → ℂ} {T T' Y : A}

theorem stab_inter (h : T' * Y = Y * T) (p : ℂ[X]) : aeval T' p * Y = Y * aeval T p := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, Algebra.commutes]
  | add p q a b => rw [map_add, map_add, add_mul, mul_add, a, b]
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, mul_assoc, h, ← mul_assoc, ih, mul_assoc]

theorem eigenvector_derivation {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V) {x : V} {c : ℂ} (h : ρ T x = c • x) (p : ℂ[X]) :
    ρ (aeval T p) x = p.eval c • x := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, ρ.commutes, eval_C, Module.algebraMap_end_apply]
  | add p q a b => rw [map_add, map_add, LinearMap.add_apply, a, b, eval_add, add_smul]
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, aeval_X, map_mul ρ, Module.End.mul_apply, h, map_smul, ih, eval_mul_X,
      smul_smul, mul_comm c]

variable (n v) in
def card_product_bound_T : ℂ[X] := ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k • Lagrange.basis (range (n + 1)) v k

theorem mutual_span_equality (T : A) : ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k • aeval T (Lagrange.basis (range (n + 1)) v k) = aeval T (card_product_bound_T n v) := by
  simp only [card_product_bound_T, map_sum, map_smul]

theorem rel (re : ∀ j, ∃ r : ℝ, v j = r) (R : A → A → Prop) (h1 : R 1 1) (hT : R T T')
    (ha : ∀ x x' y y', R x x' → R y y' → R (x + y) (x' + y') ∧ R (x * y) (y' * x'))
    (hs : ∀ (c : ℝ) x x', R x x' → R ((c : ℂ) • x) ((c : ℂ) • x')) :
    (∀ k, R (aeval T (Lagrange.basis (range (n + 1)) v k)) (aeval T' (Lagrange.basis (range (n + 1)) v k))) ∧
      R (aeval T (card_product_bound_T n v)) (aeval T' (card_product_bound_T n v)) := by
  let P : ℂ[X] → Prop := fun p => R (aeval T p) (aeval T' p)
  have p1 : P 1 := by simpa only [P, map_one] using h1
  have pa : ∀ p q, P p → P q → P (p + q) := fun p q a b => by simpa only [P, map_add] using (ha _ _ _ _ a b).1
  have substitution_hom : ∀ (c : ℝ) p, P p → P ((c : ℂ) • p) := fun c p a => by simpa only [P, map_smul] using hs c _ _ a
  have b : ∀ k, P (Lagrange.basis (range (n + 1)) v k) := fun k => prod_induction _ P (fun p q a b => by
    have := (ha _ _ _ _ a b).2
    rwa [← map_mul, ← map_mul, mul_comm q] at this) p1 fun j _ => by
      obtain ⟨r, e⟩ := re k
      obtain ⟨s, e'⟩ := re j
      have := substitution_hom (r - s)⁻¹ _ (pa _ _ (show P X by simpa only [P, aeval_X] using hT) (substitution_hom (-s) _ p1))
      rw [e, e', basisDivisor]
      convert this using 1
      simp [smul_eq_C_mul, sub_eq_add_neg, mul_add]
  refine ⟨b, sum_induction _ P pa (by simpa using substitution_hom 0 _ p1) fun k _ => ?_⟩
  simpa using substitution_hom ((-1) ^ k) _ (b k)

variable (term_inv : Function.Injective v)
include term_inv

theorem ev (j : ℕ) {i : ℕ} (h : i ≤ n) : (Lagrange.basis (range (n + 1)) v j).eval (v i) = if j = i then 1 else 0 := by
  split_ifs with e
  · exact e ▸ eval_basis_self term_inv.injOn (mem_range_succ_iff.2 (e ▸ h))
  · exact eval_basis_of_ne e (mem_range_succ_iff.2 h)

theorem alternating_sum_eval_at_node {i : ℕ} (h : i ≤ n) : (card_product_bound_T n v).eval (v i) = (-1) ^ i := by
  simp [card_product_bound_T, eval_finset_sum, ev term_inv _ h, mem_range_succ_iff.2 h]

theorem norm_product_eq_combined (g : aeval T (nodal (range (n + 1)) v) = 0) {p q : ℂ[X]} (h : ∀ i ≤ n, p.eval (v i) = q.eval (v i)) :
    aeval T p = aeval T q := by
  obtain ⟨c, e⟩ : nodal (range (n + 1)) v ∣ p - q := prod_dvd_of_coprime ((pairwise_coprime_X_sub_C term_inv).set_pairwise _) fun i m =>
    dvd_iff_isRoot.2 (by rw [IsRoot, eval_sub, h i (mem_range_succ_iff.1 m), sub_self])
  rw [← sub_eq_zero, ← map_sub, e, map_mul, g, zero_mul]

theorem shift (st : ∀ i, v (i + 1) = v i - 2) (g : aeval T (nodal (range (n + 1)) v) = 0) (L R : A →ₗ[ℂ] A)
    (e : ∀ p : ℂ[X], L (aeval T p) = R (aeval (T - algebraMap ℂ A 2) p)) {p q : ℂ[X]}
    (h : ∀ i < n, p.eval (v (i + 1)) = q.eval (v i)) : L (aeval T p) = R (aeval T q) := by
  have k : ∀ p q : ℂ[X], (∀ i < n, p.eval (v (i + 1)) = q.eval (v i)) → L (aeval T p) = R (aeval T q) +
      (p.eval (v (n + 1)) - q.eval (v n)) • R (aeval T (Lagrange.basis (range (n + 1)) v n)) := fun p q h => by
    have c : aeval (T - algebraMap ℂ A 2) p = aeval T (aeval (X - C 2 : ℂ[X]) p) := by
      rw [← aeval_algHom_apply, map_sub, aeval_X, aeval_C]
    rw [e, c, ← map_smul, ← map_add, ← map_smul, ← map_add]
    refine congrArg R (norm_product_eq_combined term_inv g fun i l => ?_)
    rw [← comp_eq_aeval, eval_comp, eval_sub, eval_X, eval_C, ← st, eval_add, eval_smul, ev term_inv _ l]
    split_ifs with z
    · rw [z, smul_eq_mul, mul_one, add_sub_cancel]
    · rw [smul_zero, add_zero, h i (lt_of_le_of_ne l (Ne.symm z))]
  have z := k (nodal (range (n + 1)) v) 0 fun i l => (eval_nodal_at_node (mem_range_succ_iff.2 l)).trans eval_zero.symm
  rw [g, map_zero, map_zero, map_zero, zero_add, eval_zero, sub_zero] at z
  rw [k p q h, (smul_eq_zero.1 z.symm).resolve_left (eval_nodal_not_at_node fun i m e => by
    have := term_inv e
    have := mem_range.1 m
    omega), smul_zero, add_zero]

theorem main_comparison (st : ∀ i, v (i + 1) = v i - 2) (g : aeval T (nodal (range (n + 1)) v) = 0) (L R : A →ₗ[ℂ] A)
    (e : ∀ p : ℂ[X], L (aeval T p) = R (aeval (T - algebraMap ℂ A 2) p)) : L (aeval T (Lagrange.basis (range (n + 1)) v 0)) = 0 ∧
      (∀ k, L (aeval T (Lagrange.basis (range (n + 1)) v (k + 1))) = R (aeval T (Lagrange.basis (range (n + 1)) v k))) ∧
        L (aeval T (card_product_bound_T n v)) = -R (aeval T (card_product_bound_T n v)) := by
  refine ⟨(shift term_inv st g L R e (q := 0) fun i l => ?_).trans (by rw [map_zero, map_zero]), fun k => shift term_inv st g L R e fun i l => ?_,
    (shift term_inv st g L R e (q := -card_product_bound_T n v) fun i l => ?_).trans (by rw [map_neg, map_neg])⟩
  · simp [ev term_inv _ (Nat.succ_le_of_lt l)]
  · simp [ev term_inv _ (Nat.succ_le_of_lt l), ev term_inv _ l.le]
  · rw [eval_neg, alternating_sum_eval_at_node term_inv (Nat.succ_le_of_lt l), alternating_sum_eval_at_node term_inv l.le, pow_succ, mul_neg, mul_one]

theorem f_is_additive (st : ∀ i, v (i + 1) = v i - 2) (g : aeval T (nodal (range (n + 1)) v) = 0) (P : ℕ → A) (S : A)
    (hP : ∀ k, P k = aeval T (Lagrange.basis (range (n + 1)) v k)) (hS : S = aeval T (card_product_bound_T n v)) :
    (∀ j k, P j * P k = if j = k then P k else 0) ∧ (∀ k, n < k → P k = 0) ∧ ∑ j ∈ range (n + 1), P j = 1 ∧
    (∀ k, T * P k = v k • P k) ∧ S * S = 1 ∧ (∀ k, S * P k = (-1 : ℂ) ^ k • P k) ∧
    (∀ Y, T * Y - Y * T = (-2 : ℂ) • Y → P 0 * Y = 0 ∧ (∀ k, P (k + 1) * Y = Y * P k) ∧ S * Y = -(Y * S)) ∧
    (∀ Y, T * Y - Y * T = (2 : ℂ) • Y → Y * P 0 = 0 ∧ (∀ k, Y * P (k + 1) = P k * Y) ∧ S * Y = -(Y * S)) ∧
    (∀ l : List A, (∀ Y ∈ l, T * Y - Y * T = (-2 : ℂ) • Y) → n < l.length → l.prod = 0) := by
  have one : ∑ j ∈ range (n + 1), P j = 1 := by
    simp only [hP]
    rw [← map_sum, sum_basis term_inv.injOn nonempty_range_add_one, map_one]
  have mu : ∀ (p : ℂ[X]) k (c : ℂ), (k ≤ n → p.eval (v k) = c) → aeval T p * P k = c • P k := fun p k c h => by
    rw [hP, ← map_mul, ← map_smul]
    refine norm_product_eq_combined term_inv g fun i l => ?_
    rw [eval_mul, eval_smul, ev term_inv _ l]
    split_ifs with e
    · rw [← e, h (e ▸ l), smul_eq_mul]
    · rw [mul_zero, smul_zero]
  have eval_composed_with_w_nonzero : ∀ Y, T * Y - Y * T = (-2 : ℂ) • Y → P 0 * Y = 0 ∧ (∀ k, P (k + 1) * Y = Y * P k) ∧ S * Y = -(Y * S) := fun Y w => by
    simp only [hP, hS]
    exact main_comparison term_inv st g (LinearMap.mulRight ℂ Y) (LinearMap.mulLeft ℂ Y) (stab_inter (by
      rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def, sub_eq_iff_eq_add'.1 w, neg_smul, sub_eq_add_neg]))
  refine ⟨fun j k => ?_, fun k l => ?_, one, fun k => ?_, ?_, fun k => hS ▸ mu _ k _ (alternating_sum_eval_at_node term_inv), eval_composed_with_w_nonzero, fun Y w => ?_, fun l w m => ?_⟩
  · rw [hP j, mu _ k _ (ev term_inv j), ite_smul, one_smul, zero_smul]
  · rw [hP, norm_product_eq_combined term_inv g (q := 0) fun i m => by rw [ev term_inv _ m, if_neg (by omega), eval_zero], map_zero]
  · simpa using mu X k (v k) fun _ => eval_X
  · rw [hS, ← map_mul, norm_product_eq_combined term_inv g (q := 1) fun i m => by rw [eval_mul, alternating_sum_eval_at_node term_inv m, ← mul_pow, eval_one]; simp, map_one]
  · simp only [hP, hS]
    have := main_comparison term_inv st g (LinearMap.mulLeft ℂ Y) (LinearMap.mulRight ℂ Y) fun p => (stab_inter (by
      rw [sub_mul, ← Algebra.smul_def, ← w, sub_sub_cancel]) p).symm
    exact ⟨this.1, this.2.1, (neg_eq_iff_eq_neg.2 this.2.2).symm⟩
  · have k : ∀ l : List A, (∀ Y ∈ l, T * Y - Y * T = (-2 : ℂ) • Y) → ∀ k < l.length, P k * l.prod = 0 := fun l => by
      induction l with
      | nil => exact fun _ k h => absurd h (Nat.not_lt_zero k)
      | cons Y l ih =>
        intro w k h
        have d := eval_composed_with_w_nonzero Y (w Y List.mem_cons_self)
        rw [List.prod_cons, ← mul_assoc]
        rcases k with _ | k
        · rw [d.1, zero_mul]
        · rw [d.2.1, mul_assoc, ih (fun Z z => w Z (List.mem_cons_of_mem _ z)) k (Nat.lt_of_succ_lt_succ h), mul_zero]
    rw [← one_mul l.prod, ← one, sum_mul]
    exact sum_eq_zero fun j h => k l w j ((mem_range_succ_iff.1 h).trans_lt m)

omit term_inv in
theorem sl3_generators (n : ℕ) (v : ℕ → ℂ) (h : ∀ j, v j = (n : ℂ) - 2 * (j : ℂ)) :
    Function.Injective v ∧ (∀ i, v (i + 1) = v i - 2) ∧ ∀ j, ∃ r : ℝ, v j = r := by
  refine ⟨fun a b e => ?_, fun i => ?_, fun j => ⟨n - 2 * j, by rw [h]; push_cast; rfl⟩⟩
  · rw [h, h] at e
    exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀ two_ne_zero (sub_right_injective e))
  · rw [h, h]
    push_cast
    ring

end ideal_saturation_main_theorems.spectral_sl2_analytic.index_type_main
