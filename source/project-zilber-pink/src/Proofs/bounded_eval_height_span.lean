import Proofs.root_set_equivalence
import Proofs.zero_set_degree_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.arithmetical_definability
open Set tower_exp_and_integral_bounds MvPolynomial
attribute [local irreducible] nat_poly_bound_growth_bound_predicates
variable {K : Type} [Field K] {R x : ℕ}
theorem mv_poly_height_bound_sub {σ : Type} {P Q : MvPolynomial σ K} (p : analytic_path_structure R P) (q : analytic_path_structure R Q) (o : 2 ≤ R) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[8] R) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le p.1 q.1).trans (R_le_iterated_F 8 R)), fun m => by
    have g := (iterated_root_set_structure_property (K := K) o).st
    rw [sub_eq_add_neg]
    exact ((g 1 _ (g 0 _ (p.2 m)).1).2.2 _ (g 0 _ (q.2 m)).2.1).1⟩
theorem derivative_coefficient_valuation_bound {σ : Type} [Fintype σ] {P : MvPolynomial σ K} (p : analytic_path_structure R P) (o : 2 ≤ R) (i : σ) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[4] R) (pderiv i P) :=
  ⟨(partial_derivative_degree_bound_valuation_eval_degree_root_set i P).trans (p.1.trans (R_le_iterated_F 4 R)), fun m => by
    rw [coeff_pderiv]
    by_cases h : m + Finsupp.single i 1 ∈ P.support
    · have := sup_subspace_bound p.1 h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      exact set_closed_under_mul_representation_galois_scaled_hom (p.2 _) (by simpa using alpha_k_is_integer (K := K) (c := m i + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega : 1 ≤ R)) o
    · rw [notMem_support_iff.1 h, zero_mul]; exact zero_bounded_tower_exp_and_integral_bounds ((by omega : 1 ≤ R).trans (R_le_iterated_F 4 R))⟩
theorem group_element_mul {a b : ℕ} (p : a ≤ x) (q : b ≤ x) : a * b ≤ nat_poly_bound_growth_bound_predicates x := (Nat.mul_le_mul (by omega) (by omega)).trans (sq_le_pow_three x)
variable {T : section_retraction_structure K} {α β : Type} [derivation_basis_structure K α] [derivation_basis_structure K β] {w : T.W} (a : α)
def valuation_structure_valuation_growth_bounds_2 (R : ℕ) (a : α) : Set (Polynomial K) := closure_transfer_across_spans (derivation_basis_structure.e a) '' {P | analytic_path_structure R P}
theorem mv_polynomial_eval_equals_subst_at_pair (P : MvPolynomial (derivation_basis_structure.ι K (α × K)) K) (t : K) : (closure_transfer_across_spans (derivation_basis_structure.e a) P).eval t = fast_growing_bounds_algebraic.ev (a, t) P :=
  (mv_to_univariate_eval_pointwise _ P t).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
variable {a} in
theorem bounded_eval_set_monotone {R' : ℕ} (l : R ≤ R') : exists_root_at_places (K := K) (valuation_structure_valuation_growth_bounds_2 R a) ⊆ exists_root_at_places (valuation_structure_valuation_growth_bounds_2 R' a) := fun _ ⟨f, ⟨P, p, e⟩, h⟩ => ⟨f, ⟨P, mv_poly_height_bound_mono p l, e⟩, h⟩
variable [CharZero K]
theorem bounded_polynomial_root_bound {b : β} (h : ∀ j, derivation_basis_structure.e (K := K) b j ∈ exists_root_at_places (valuation_structure_valuation_growth_bounds_2 R a)) : triangular_group_structure K R a b := fun j => by
  obtain ⟨_, ⟨P, p, rfl⟩, o, e⟩ := h j
  exact ⟨P, p, mv_polynomial_eval_equals_subst_at_pair a P _ ▸ e, (not_forall.1 (mt (Polynomial.zero_of_eval_zero _) o)).imp fun t n => mv_polynomial_eval_equals_subst_at_pair a P t ▸ n⟩
theorem cardinality_bound_cubically_iterated (R : ℕ) : {z : K | vanishing_ideal_cone_geometry R z}.ncard ≤ nat_poly_bound_growth_bound_predicates^[3] R := by
  have f := is_mvpolynomial_family.fin (d := R) (finite_Icc (-R : ℤ) R)
  have t := zero_set_finite_degree_bound (f.image (Polynomial.map (algebraMap ℤ K)))
  have := sq_le_pow_three R
  have s : {z : K | vanishing_ideal_cone_geometry R z} ⊆ exists_root_at_places (Polynomial.map (algebraMap ℤ K) '' is_mvpolynomial_family R (Icc (-R : ℤ) R)) := fun z ⟨P, o, d, c, e⟩ =>
    ⟨_, ⟨P, ⟨d, fun i => abs_le.1 (c i)⟩, rfl⟩, (Polynomial.map_ne_zero_iff (algebraMap ℤ K).injective_int).2 o,
      (Polynomial.eval_map_algebraMap P z).trans e⟩
  refine (ncard_le_ncard s t.1).trans ((t.2 R (by
      rintro _ ⟨P, p, rfl⟩; exact Polynomial.natDegree_map_le.trans p.1)).trans (group_element_mul ((ncard_image_le f).trans
        ((root_set_cardinality_bound_valuation_eval_degree_root_set (finite_Icc _ _) R).trans (two_pow_q_leq_C (x := nat_poly_bound_growth_bound_predicates R) ?_ (by nlinarith)))) (R_le_iterated_F 2 R)))
  rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
  have : 2 * R ≤ nat_poly_bound_growth_bound_predicates R := by nlinarith
  omega
theorem bounded_eval_set_finite_and_card (c : to_lex_ordering K α ≤ R) : (valuation_structure_valuation_growth_bounds_2 (K := K) R a).Finite ∧ (exists_root_at_places (K := K) (valuation_structure_valuation_growth_bounds_2 R a)).ncard ≤ nat_poly_bound_growth_bound_predicates^[5] R := by
  obtain ⟨f, n⟩ := product_type_countable (σ := derivation_basis_structure.ι K α ⊕ Unit) (root_set_finite_in_char_zero (K := K) R) R
  exact ⟨f.image _, ((zero_set_finite_degree_bound (f.image _)).2 R (by rintro _ ⟨P, p, rfl⟩; exact (mv_to_univariate_degree_bound _ P).trans p.1)).trans (group_element_mul
    ((ncard_image_le f).trans (n.trans (two_pow_q_leq_C ((cardinality_bound_cubically_iterated R).trans (Nat.le_add_right _ 2)) ((two_pow_q_leq_C (x := R) (by omega)
      (by rw [Fintype.card_sum]; exact add_le_add c (by simp))).trans ((R_le_iterated_F 2 _).trans (Nat.le_add_right _ 2)))))) (R_le_iterated_F 4 R))⟩
theorem one_2 (o : One (T.r w)) (l : 45 ≤ x) (c : to_lex_ordering K α < x) (z : K) :
    (z ∈ exists_root_at_places (valuation_structure_valuation_growth_bounds_2 (ack 4 (ack 4 x)) a) ∨ ¬ {z' | Eqv T x w (a, z) w (a, z')}.Countable) ∧
      ∃ z' ∈ exists_root_at_places (valuation_structure_valuation_growth_bounds_2 (ack 4 (ack 4 x)) a), Eqv T x w (a, z) w (a, z') := by
  have e : nat_poly_bound_growth_bound_predicates^[8] (nat_poly_bound_growth_bound_predicates^[8] (nat_poly_bound_growth_bound_predicates^[8] x)) ≤ ack 4 (ack 4 x) := (iterate_finrank_span_bound_by_ackermann 24 x).trans (ack_mono_right 4 (le_trans (by omega) (a_le_t_minus_invR_times_J le_rfl)))
  have y := R_le_iterated_F 8 x
  by_cases h : z ∈ exists_root_at_places (valuation_structure_valuation_growth_bounds_2 (nat_poly_bound_growth_bound_predicates^[8] x) a)
  · exact have := bounded_eval_set_monotone ((R_le_iterated_F 8 _).trans ((R_le_iterated_F 8 _).trans e)) h; ⟨.inl this, z, this, fun _ _ _ _ => .rfl⟩
  obtain ⟨f, n⟩ := bounded_eval_set_finite_and_card a (c.le.trans y)
  obtain ⟨Y, one_le_y_x, y2, z', h_zero_set_cover, def_delta_weighted_term⟩ := o.val_power_bound _ f z h
  have t : Y ⊆ {z' | Eqv T x w (a, z) w (a, z')} := fun z' m P Q p q => by
    have := one_le_y_x z' m _ ⟨_, mv_poly_height_bound_sub p q (by omega), rfl⟩
    rwa [mv_polynomial_eval_equals_subst_at_pair, mv_polynomial_eval_equals_subst_at_pair, fast_growing_bounds_algebraic.ev, fast_growing_bounds_algebraic.ev, map_sub, map_sub, ← o.sub, ← o.sub] at this
  refine ⟨.inr (mt (·.mono t) y2), z', bounded_eval_set_monotone e ?_, t h_zero_set_cover⟩
  generalize nat_poly_bound_growth_bound_predicates^[8] x = s at *
  have u := R_le_iterated_F 8 s
  obtain ⟨m, b, rfl⟩ | ⟨_, ⟨P, p, rfl⟩, _, ⟨Q, q, rfl⟩, _, b, d⟩ := def_delta_weighted_term
  · have := (b.trans n).trans (subring_monotonicity (show 5 ≤ 8 by omega) s)
    exact ⟨Polynomial.X - .C (m : K), ⟨_, mv_poly_height_bound_sub (R := nat_poly_bound_growth_bound_predicates^[8] s) (variable_satisfies (by omega) (.inr ())) (constant_polynomial_valuation (alpha_k_is_integer (c := m)
      (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp [closure_transfer_across_spans]⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩
  have r := mv_poly_height_bound_mul (σ := derivation_basis_structure.ι K α ⊕ Unit) (by rw [Fintype.card_sum, Fintype.card_unit]; exact c.trans_le y) p q (by omega)
  refine ⟨_, ?_, d⟩
  obtain rfl | rfl := b
  · exact ⟨_, mv_poly_height_bound_mono (derivative_coefficient_valuation_bound r (by omega) _) (subring_monotonicity (show 4 ≤ 8 by omega) (nat_poly_bound_growth_bound_predicates^[8] s)), by rw [mv_to_univariate_derivative_commutes, map_mul]⟩
  · exact ⟨_, mv_poly_height_bound_sub (R := nat_poly_bound_growth_bound_predicates^[8] s) r (constant_polynomial_valuation (alpha_k_is_integer (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp⟩
end fast_growing_bounds_algebraic.arithmetical_definability
