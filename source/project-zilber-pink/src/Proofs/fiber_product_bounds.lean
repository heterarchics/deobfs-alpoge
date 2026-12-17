import Proofs.ackermann_valuation_transfer
import Proofs.ackermann_growth_bound_2
import Proofs.monomial_eval_finsupp

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
namespace diophantine_approximation_bounds_7.trivial_iteration_bounds
open fast_growing_bounds_algebraic fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open theta_series_lie_algebra.C (frac_ring_poly_relation_is_symmetric)
variable {κ κ₂ ι : Type} {n n' m m' m₂ Z : ℕ}

theorem tower_additivity (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem filter_add_step {π₁ : κ₂ → κ} {π₂ : κ₂ → ι} {a a' : κ → ℂ} {b b' : ι → ℂ} {u : ι} (trace_zero_sl2_subalgebra : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
    (h : valid_params_probabilistic_independence_bounds (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : valid_params_probabilistic_independence_bounds a a' := by
  obtain ⟨s, -, e⟩ := frac_ring_poly_relation_is_symmetric h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := trace_zero_sl2_subalgebra k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact frac_ring_poly_relation_is_symmetric ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem predicate_transfer_tower_additivity_and_fiber_product_bounds {α : Type} [derivation_basis_structure ℂ α] {S S' : α → Prop} (h : complex_invariance Z S) (l : Z ≤ n) (e : ∀ w, S' w ↔ S w) : complex_invariance n S' :=
  P.approx_relation_monotone_approximation_and_algebraic_transfer (fun _ _ _ _ q k => (e _).2 (h _ _ _ _ q ((e _).1 k))) l
variable (z : growth_param_conditions Z)
include z
theorem dot_product (l : n ≤ Z) {a b : Fin n → ℂ} (u : ∀ i, vanishing_ideal_cone_geometry Z (a i)) (v : ∀ i, vanishing_ideal_cone_geometry Z (b i)) : vanishing_ideal_cone_geometry (A 1 Z) (∑ i, a i * b i) :=
  have : sc_reaches_class (iterated_ack_right_bound z) n 0 := ⟨l⟩
  have : algebraic_element ℂ (iterated_ack_right_bound z) a 0 := ⟨fun i => u i.1⟩
  have : algebraic_element ℂ (iterated_ack_right_bound z) b 0 := ⟨fun i => v i.1⟩
  have := K.cons_bit (K := ℂ) (iterated_ack_right_bound z) 99 (b := ∑ i, a i * b i)
  denominator_monotone (this ()) (iterated_ack_right_bound_bounded_by_A1 z 99)
theorem unique_solution_bound (l : n ≤ Z) {b : ι → Fin n → ℂ} {t : ι → ℂ} {s : Fin n → ℂ} (u : ∀ p i, vanishing_ideal_cone_geometry Z (b p i)) (v : ∀ p, vanishing_ideal_cone_geometry Z (t p))
    (h : ∀ x, (∀ p, ∑ i, x i * b p i = t p) ↔ x = s) (i) : vanishing_ideal_cone_geometry (A 4 Z) (s i) := by
  have : sc_reaches_class (iterated_ack_right_bound z) n 0 := ⟨l⟩
  have : ∀ p, algebraic_element ℂ (iterated_ack_right_bound z) (b p) 0 := fun p => ⟨fun i => u p i.1⟩
  have : ∀ p, algebraic_element ℂ (iterated_ack_right_bound z) (t p) 0 := fun p => ⟨fun _ => v p⟩
  have d : complex_invariance (A 1 Z) fun x : Unit × (Fin n → ℂ) => ∀ p, ∑ i, x.2 i * b p i = t p := valuation_bound_implies_coverage z
  have c : to_lex_ordering ℂ (Fin n → ℂ) ≤ A 1 Z := ackermann_bound_index_leq_A1 z _
  have r : triangular_group_structure ℂ (A 2 (A 1 Z)) () s := ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit _ _ ((sc_from_ack_two z).f_preserves_bound 1) (Nat.zero_le _) c _ d () () s ((h s).2 rfl)).2
    ((Set.countable_singleton s).mono fun x e => (h x).1 e)).1
  rw [tower_additivity] at r
  have q : coordinate_integrality ℂ (A 1 (A 3 Z)) s := holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit _ _ ((sc_from_ack_two z).f_preserves_bound 3) (Nat.zero_le _) (c.trans (diophantine_approximation_bounds_7.ackermann_level_ordering (by omega) Z)) _ _ (·.elim) r
  rw [tower_additivity] at q
  exact q (i, ())
theorem fiber_product_decomposition_tower_additivity_and_fiber_product_bounds [Fintype κ] [Fintype κ₂] (π₁ π₂ : κ₂ → κ) (α : Fin n → κ → ℕ) (α' : Fin n' → κ → ℕ) {S : (κ₂ × Fin m₂ → ℂ) → Prop}
    {G : (Fin m₂ → ℂ) × (Fin m → ℂ) → Prop} {G' : (Fin m₂ → ℂ) × (Fin m' → ℂ) → Prop}
    (l : Fintype.card κ ≤ Z ∧ Fintype.card κ₂ ≤ Z ∧ n ≤ Z ∧ n' ≤ Z ∧ m ≤ Z ∧ m' ≤ Z ∧ m₂ ≤ Z) (a : ∀ i k, α i k ≤ Z) (a' : ∀ i k, α' i k ≤ Z)
    (s : complex_invariance Z S) (g : complex_invariance Z G) (g' : complex_invariance Z G') : complex_invariance (A 1 Z) fun w : (Fin n × Fin m → ℂ) × (Fin n' × Fin m' → ℂ) =>
      ∃ (c c' : κ → ℂ) (η : Fin m₂ → ℂ) (t : Fin m → ℂ) (t' : Fin m' → ℂ), S (fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧ G (η, t) ∧ G' (η, t') ∧
        (∀ i, w.1 i = (∏ k, c k ^ α i.1 k) * t i.2) ∧ ∀ i, w.2 i = (∏ k, c' k ^ α' i.1 k) * t' i.2 := by
  obtain ⟨l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound, le_H_plus_one_times_pi, choice_H_plus_one_le_2_b, choice_b_le_T⟩ := l
  have : sc_reaches_class (iterated_ack_right_bound z) (Fintype.card κ) 0 := ⟨l1⟩
  have : sc_reaches_class (iterated_ack_right_bound z) (Fintype.card κ₂) 0 := ⟨choice_q_H_pi_bound⟩
  have : sc_reaches_class (iterated_ack_right_bound z) n 0 := ⟨m_divisible_by_three⟩
  have : sc_reaches_class (iterated_ack_right_bound z) n' 0 := ⟨choice_cp_log_q_bound⟩
  have : sc_reaches_class (iterated_ack_right_bound z) m 0 := ⟨le_H_plus_one_times_pi⟩
  have : sc_reaches_class (iterated_ack_right_bound z) m' 0 := ⟨choice_H_plus_one_le_2_b⟩
  have : sc_reaches_class (iterated_ack_right_bound z) m₂ 0 := ⟨choice_b_le_T⟩
  have : ∀ i k, sc_reaches_class (iterated_ack_right_bound z) (α i k) 0 := fun i k => ⟨a i k⟩
  have : ∀ i k, sc_reaches_class (iterated_ack_right_bound z) (α' i k) 0 := fun i k => ⟨a' i k⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound z) s).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound z) g).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound z) g').comp
  exact valuation_bound_implies_coverage z
theorem scalar_coefficient_map {g r M : ℕ} (a : g ≤ Z) (b : r ≤ Z) (c : M ≤ Z) : Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M) ≤ A 1 Z :=
  have : sc_reaches_class (iterated_ack_right_bound z) g 0 := ⟨a⟩
  have : sc_reaches_class (iterated_ack_right_bound z) r 0 := ⟨b⟩
  have : sc_reaches_class (iterated_ack_right_bound z) M 0 := ⟨c⟩
  (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul (Fintype.card_option.trans_le (Nat.succ_le_succ
    ((Fintype.card_subtype_le _).trans_eq (by simp)))) (by simp)).trans (ackermann_bound_index_leq_A1 z ((r * r + 1) * M ^ (g + g))))

end diophantine_approximation_bounds_7.trivial_iteration_bounds
