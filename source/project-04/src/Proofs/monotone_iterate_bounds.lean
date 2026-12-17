import Proofs.empty_module_15
import Proofs.valuation_height_axioms
set_option autoImplicit false
open IntermediateField E291425 algebraic_height_dependence transcendental_extension_setup bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace bounded_ackermann_dependence_framework

theorem A_zero_equals_T99 (x : ℕ) : A 0 x = hilbert_function_degree_bounds.T 99 x := by with_unfolding_all exact congrFun (rfl : A 0 = fun x => hilbert_function_degree_bounds.T 99 x) x
theorem recursive_step_A_succ (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := by
  with_unfolding_all exact congrFun (rfl : A (j + 1) = fun x => (A j)^[x + 99] x) x
theorem monotone_iterate_le {G : ℕ → ℕ} (m : Monotone G) (l : ∀ x, x ≤ G x) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : G^[a] x ≤ G^[b] y :=
  (m.iterate a h').trans (Function.monotone_iterate_of_id_le (fun x => l x) h y)
theorem A_monotone_and_increasing (j : ℕ) : Monotone (A j) ∧ ∀ x, x ≤ A j x := by
  induction j with
  | zero => exact ⟨fun _ _ h => by rw [A_zero_equals_T99, A_zero_equals_T99]; exact hilbert_function_degree_bounds.shifted_iterate_monotone le_rfl h, fun x => by rw [A_zero_equals_T99]; exact hilbert_function_degree_bounds.shifted_iterate_le_self 99 x⟩
  | succ j ih => exact ⟨fun _ _ h => by rw [recursive_step_A_succ, recursive_step_A_succ]; exact monotone_iterate_le ih.1 ih.2 (Nat.add_le_add_right h _) h,
      fun x => by rw [recursive_step_A_succ]; exact monotone_iterate_le ih.1 ih.2 (Nat.zero_le _) le_rfl⟩
theorem A_monotone_effective_complexity_bounds (j : ℕ) : Monotone (A j) := (A_monotone_and_increasing j).1
theorem A_increasing (j x : ℕ) : x ≤ A j x := (A_monotone_and_increasing j).2 x
theorem A_iterate_monotone_effective_complexity_bounds (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := monotone_iterate_le (A_monotone_effective_complexity_bounds j) (A_increasing j) h h'
theorem A_iterate_increasing (j a x : ℕ) : x ≤ (A j)^[a] x := A_iterate_monotone_effective_complexity_bounds j (Nat.zero_le a) le_rfl
theorem A_iterate_bound (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y :=
  (A_iterate_monotone_effective_complexity_bounds j h h').trans_eq (recursive_step_A_succ j y).symm
theorem A_monotone_two_args {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' :=
  (A_monotone_effective_complexity_bounds j h').trans (monotone_nat_of_le_succ (f := fun j => A j x') (fun j => A_iterate_bound j (n := 1) (by omega) le_rfl) h)
theorem T_bound_by_A_effective_complexity_bounds {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : hilbert_function_degree_bounds.T k x ≤ A j y :=
  ((hilbert_function_degree_bounds.shifted_iterate_monotone h h').trans_eq (A_zero_equals_T99 y).symm).trans (A_monotone_two_args (Nat.zero_le j) le_rfl)
theorem iterate_A_monotone {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := by
  induction a with
  | zero => exact h'
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact A_monotone_two_args h ih
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := by
  rw [Function.iterate_succ_apply']; exact A_monotone_two_args e h
theorem localization_at_prime_derivation_existence_localization {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (A_iterate_bound j (by omega) le_rfl)
theorem triple_A_bound {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (A_iterate_bound j (by omega) le_rfl)
theorem A_lower_bound_shift (j x : ℕ) : x + 65536 ≤ A j x := T_bound_by_A_effective_complexity_bounds (k := 0) (x := x) j
theorem bounded_le_A {a x : ℕ} (j k : ℕ) (h : hilbert_function_degree_bounds.Le k (hilbert_function_degree_bounds.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x :=
  (hilbert_function_degree_bounds.T_inequality_via_sum_indices (n := k) k 0 h).trans (T_bound_by_A_effective_complexity_bounds j)

variable {g g' : ℕ}
theorem mv_poly_condition_monotone_bounded_ackermann_dependence_framework {σ : Type} {P : MvPolynomial σ ℤ} (e : g ≤ g') (h : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨h.1.trans e, h.2.trans (Nat.pow_le_pow_right two_pos e)⟩
theorem ex_pow_two_monotone {σ K : Type} [CommRing K] {t : σ → K} (e : g ≤ g') : bounded_algebraic_dependence g t → bounded_algebraic_dependence g' t :=
  fun ⟨H, a, b, c⟩ => ⟨H, a, mv_poly_condition_monotone_bounded_ackermann_dependence_framework e b, c⟩
theorem dimension_parameters.mono {a : algebraic_closure_Q_ideal_saturation_main_theorems} (h : dimension_parameters g a) (e : g ≤ g') : dimension_parameters g' a := ex_pow_two_monotone e h
theorem dimension_parameters.mem_2 {a : algebraic_closure_Q_ideal_saturation_main_theorems} (h : dimension_parameters g a) : a ∈ galois_stability_and_eigenvalue_rigidity g := subset_adjoin _ _ h
theorem monotone_bounded_ackermann_dependence_framework (e : g ≤ g') : galois_stability_and_eigenvalue_rigidity g ≤ galois_stability_and_eigenvalue_rigidity g' := adjoin.mono _ _ _ fun _ h => dimension_parameters.mono h e
theorem cardinality_bounded_dependence_with_constant.mono {Ω τ : Type} [Field Ω] [Fintype τ] {y : τ → Ω} {u : Ω} (h : cardinality_bounded_dependence_with_constant y g u) (e : g ≤ g') : cardinality_bounded_dependence_with_constant y g' u :=
  ⟨h.1.trans e, ex_pow_two_monotone e h.2⟩
theorem mem_adjoin_iff_is_algebraic {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] {s : Set Ω} {u : Ω} : u ∈ finite_vanishing_set_exists s ↔ IsAlgebraic (adjoin algebraic_closure_Q_ideal_saturation_main_theorems s) u :=
  mem_algebraicClosure_iff (F := adjoin algebraic_closure_Q_ideal_saturation_main_theorems s)
section
end
end bounded_ackermann_dependence_framework
