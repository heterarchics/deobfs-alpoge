import Proofs.degenerate_cone_sets
import Proofs.transcendence_degree_bind

set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.transcendence_degree_and_prime_ideals
open MvPolynomial Filter analytic_box_measure_dynamics.A

theorem prime_filter_conclusion (prime_ideal_axiom_properties_hold : axiom_prime_ideal_properties) (cut : fg_intersection_closed) (cm : analytic_box_measure_dynamics.finite_cover_structure.prime_filter_and_cone_decomposition_cone_separation_and_decomposition) : prime_filter_property_arithmetical_definability := fun ι _ b Z ⟨r, _, a, _, ⟨π, B, p1, e_base_sequence, _, hB⟩, lt, h⟩ => by
  let I : Ideal (place_type_measure_minkowski_constructions ι) := ⨅ y ∈ Z, RingHom.ker (eval y)
  have mem_span_singleton_iff_dvd : ∀ P, P ∈ I ↔ ∀ y ∈ Z, eval y P = 0 := fun P => by simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  obtain ⟨w, wp, le, hw⟩ := from_2 π I fun A m => (mul_eq_zero.1 (MvPolynomial.funext (p := A * B) (q := 0) fun t => by
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
    intro n
    obtain ⟨x, hx, rfl⟩ := hB t n
    exact (eval_bind1_sum_elim π x A).symm.trans ((mem_span_singleton_iff_dvd _).1 m x hx))).resolve_right e_base_sequence
  obtain ⟨q, h_perturbation, qp, hq, d⟩ := cm.1 ι Z w wp fun P m => le ((mem_span_singleton_iff_dvd P).2 m)
  have d' := (((prime_ideal_axiom_properties_hold ι q).1 qp).2.2 Z).2.1 d
  have rel : ∀ π' : Fin (r + 1) → place_type_measure_minkowski_constructions ι, (∀ i, (π' i).totalDegree ≤ 1) → ∃ A ≠ 0, A.totalDegree ≤ a ∧ bind₁ π' A ∈ q := fun π' l =>
    (lt π' l).imp fun A ⟨n, t, z⟩ => ⟨n, t, hq _ fun y m => (eval_bind1_sum_elim π' y A).trans (z y m)⟩
  have var : tree_node_tree_pullback_submodule q r := ⟨qp, sqrt_eight_lambda_eta π q (fun A m => hw A (h_perturbation m)) fun i => (rel _ fun j => by
    cases _root_.finSuccEquiv r j with
    | none => exact (totalDegree_X i).le
    | some k => exact p1 k).imp fun A t => ⟨t.1, t.2.2⟩⟩
  have sub : ∀ x ∈ Z, x ∈ zero_set_of_ideal q := fun x hx => by_contra fun n => by
    obtain ⟨π', A₀, l, n0, adjugate_times_eval⟩ := cut ι q r var x n
    obtain ⟨A, e_two_arg_function, t, m⟩ := rel π' l
    obtain ⟨A', n', -, z⟩ := (h (bind₁ π' A₀) ((bind1_total_degree_le π' l A₀).trans ((divisor_total_degree_le ((adjugate_times_eval A).1 m) e_two_arg_function).trans t))).resolve_left
      (fun z => n0 ((eval_bind1_sum_elim π' x A₀).symm.trans (z x hx))) π p1
    obtain ⟨y, hy, v, ne⟩ := d' (bind₁ π A') fun m => n' (hw _ (h_perturbation m))
    exact ne ((eval_bind1_sum_elim π y A').trans (z y ⟨hy, v ((adjugate_times_eval A₀).2 dvd_rfl)⟩))
  obtain ⟨y, hy, -⟩ := d' 1 ((Ideal.ne_top_iff_one q).1 qp.ne_top)
  exact ⟨⟨y, hy⟩, fun P Q z => (qp.mem_or_mem (hq _ z)).imp (fun m x hx => sub x hx m) fun m x hx => sub x hx m⟩
end arithmetical_definability.transcendence_degree_and_prime_ideals
