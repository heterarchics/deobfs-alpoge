import Proofs.monotone_in_bound
import Proofs.bounded_coefficient_property
import Proofs.shadowing_orbit_matrix
import Proofs.ominimal_definability

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.shadowing_orbit_matrix_bounds
open almost_complex_lattice_automorphic Filter Topology K Matrix
open scoped Polynomial
open Polynomial (aeval)

section
variable {s : Sc} {i j n : ℕ} {α : Type} [derivation_basis_structure ℝ α] {f : α → ℝ}
class rho_structure (s : Sc) (p : ℤ[X]) (j : outParam ℕ) : Prop where h : p.natDegree ≤ s.tower_10_pow_100 j ∧ ∀ i, |p.coeff i| ≤ s.tower_10_pow_100 j
instance mulVec_single_diag {p : ℤ[X]} [u : rho_structure s p i] [h : transcendental_witness ℝ s f j] : transcendental_witness ℝ s (fun a => aeval (f a) p) (max i j + 5) :=
  have : sc_reaches_class s (to_lex_ordering ℝ α) j := ⟨h.c⟩
  have : sc_reaches_class s p.natDegree i := ⟨u.h.1⟩
  have : ∀ k, sc_reaches_class s (p.coeff k).natAbs i := fun k => .implies_X (u.h.2 k)
  (inferInstance : transcendental_witness ℝ s (fun a => ∑ k : Fin (p.natDegree + 1), (p.coeff k : ℝ) * f a ^ k.1) _).up'.congr_pred fun a => by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range]; simp only [zsmul_eq_mul]
instance abs_bound {G : sq_matrix n ℤ[X]} [∀ x y, rho_structure s (G x y) i] [h : transcendental_witness ℝ s f j] : transcendental_witness ℝ s (fun a => G.map (aeval (f a))) (max i j + 5) :=
  .of_entries h.up.c fun x y => mulVec_single_diag (p := G x y)
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {R b : ℕ} {F : ℕ → ℕ}
theorem exists_integer_vector_sequence (s : bounded_integral_element_bounded_integrality D R) : ∃ a : Fin (D.n + 1) → vec_2 D.n ℤ, (∀ l, (∃ x ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D x (cast_vec_int_to_rat (a l))) ∧ ∀ i, |a l i| ≤ A 103 R) ∧
    ∀ i, a i.succ = a 0 + Pi.single i 1 := by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two s.1
  have : diophantine_approx_class (sc_from_ack_two s.1) D 0 := ⟨s⟩
  obtain ⟨p, q⟩ := asymptotic_relation_real_one_dim (gl_scaling_invariance.tower_one_lower_bound s.1) (predicate_approximation_truncation (sc_from_ack_two s.1) 100) (span_membership_set D) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence (j := 1) (k := 100)).le
  have t := gl_scaling_invariance.ad s.1 (gl_scaling_invariance.filter_mul_step s.1 (j := 101) le_rfl le_rfl) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements s.1 (a := 1) (by omega))
  generalize A (1 + 100) R = u at p q t
  refine ⟨fun l i => ⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0, fun l => ?_, fun i => funext fun k => ?_⟩
  · have e : ∀ i, |((⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0 : ℤ) : ℝ) - u * D.y₀ i| ≤ 1 := fun i => by
      have := Int.floor_le (u * D.y₀ i)
      have := Int.lt_floor_add_one (u * D.y₀ i)
      rw [abs_le]
      split_ifs <;> push_cast <;> constructor <;> linarith
    refine ⟨q _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => le_of_eq_of_le (congrArg (|· - u * D.y₀ i|) (Rat.cast_intCast _)) (e i)),
      fun i => le_trans ?_ (Nat.cast_le.2 t)⟩
    have k := (abs_sub_abs_le_abs_sub _ _).trans (e i)
    have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm D.y₀ i).trans p) u.cast_nonneg
    rw [abs_mul, Nat.abs_cast, ← Int.cast_abs, ← Real.norm_eq_abs] at k
    exact (Int.cast_le (R := ℝ)).1 (by rw [Int.cast_natCast, Nat.cast_succ, Nat.cast_mul]; linarith)
  · simp [Pi.single_apply, (Fin.succ_ne_zero k).symm, eq_comm]

variable {a : Fin (D.n + 1) → vec_2 D.n ℤ} {G : Fin (D.n + 1) → sq_matrix D.n ℤ[X]} {q : Fin (D.n + 1) → ℤ[X]} {μ : Fin (D.n + 1) → ℕ}
variable (c : ∀ l, lie_adjugation_intertwining.adjoin_element_structure D (a l) R (G l) (q l) (μ l))
include c
theorem theorem_relation (s : bounded_integral_element_bounded_integrality D R) : derivation_eval_structure (A 150 R) (good_tuple_structure_polynomial_representation_and_determinant_solvers R G q) := by
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two s.1
  have : diophantine_approx_class (sc_from_ack_two s.1) D 0 := ⟨s⟩
  have : ∀ l, rho_structure (sc_from_ack_two s.1) (q l) 0 := fun l => ⟨(c l).sz.2.2 _ (Set.mem_insert _ _)⟩
  have : ∀ l i j, rho_structure (sc_from_ack_two s.1) (G l i j) 0 := fun l i j => ⟨(c l).sz.2.2 _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩
  unfold good_tuple_structure_polynomial_representation_and_determinant_solvers
  exact predicate_approximation_truncation (sc_from_ack_two s.1) 150
omit c
theorem prime_power_vanishing (g : fast_growing_structure F) (e : main_claim_30 F) : matrix_step_filtration_foundations (iterate_99 F) := fun D R b s l => by
  obtain ⟨a, ha, sp⟩ := exists_integer_vector_sequence s
  choose x hx hd using fun l => (ha l).1
  choose G q μ c using fun l => uniform_property_wrapper.at e g s 12 13 (by omega) _ (hx l) (a l) (hd l) fun i =>
    ((ha l).2 i).trans (Nat.cast_le.2 (A_9i_le_iterated_F g R (i := 0)))
  have t := iterate_preserves_domain g s 13
  have : diophantine_approx_class (sc_from_ack_two t.1) D 0 := ⟨t⟩
  exact (bounded_height_from_chain c (u := (sc_from_ack_two t.1).tower_10_pow_100 151) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements t.1 (a := 1) (j := 151) (by omega))
    (asymptotic_relation_real_one_dim (gl_scaling_invariance.tower_one_lower_bound t.1) (theorem_relation c t) (chain_property_holds_eventually c sp) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence (j := 1) (k := 150)).le)
    ((count_in_set (sc_from_ack_two t.1) _ 170).trans ((A_9i_le_iterated_F g R (j := 170) (k := 40)).trans (iterate_bound_by_threshold g l)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun x m => h.2.2 x (set_monotone_in_bound (J.iterated_ack5_le_ack6 g (a := 0) (by omega) R) m)⟩

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.shadowing_orbit_matrix_bounds
