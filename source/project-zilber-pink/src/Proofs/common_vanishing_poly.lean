import Proofs.ackermann_tower_properties
import Proofs.valuation_subring_separation
import Proofs.bounded_growth_height
import Proofs.approximation_relation_properties_2
import Proofs.bounded_integral_element_algebra

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.polynomial_vanishing_conditions
open MvPolynomial almost_complex_lattice_automorphic.Z fast_growing_bounds_algebraic.bounded_growth_height_transcendence matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2
open approximation_growth_bounds (E E_geq_R_monotone_lower_bound E_add_cancel)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties eval_ring_hom_transcendence_valuation_bounds_3 poly_q lie_adjoint_and_bilinear_forms gaussian_sum_period_domain Indep)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
variable {σ ι τ : Type} {T : σ → ℂ} {a z : ℂ} {R Y : ℕ}

def period_domain_seminorm_axiom_bundle (T : σ → ℂ) (a : ℂ) (Y : ℕ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ theta_function_properties_trace_identities_and_valuation_bounds T c Y ∧ theta_function_properties_trace_identities_and_valuation_bounds T (c * a) Y
theorem apply_group_element_at_index (hY : approximation_growth_bounds.growth_param_conditions Y) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ Y) (h : ∀ k, integer_matrix_properties (q.coeff k) Y (2 ^ Y))
    (e : q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) a = 0) (n : q.map (eval_ring_hom_transcendence_valuation_bounds_3 T) ≠ 0) : period_domain_seminorm_axiom_bundle T a (E 1 Y) := by
  induction c : q.support.card using Nat.strong_induction_on generalizing q with | _ m ih =>
  by_cases l : eval_ring_hom_transcendence_valuation_bounds_3 T q.leadingCoeff = 0
  · have u : q.eraseLead.map (eval_ring_hom_transcendence_valuation_bounds_3 T) = q.map (eval_ring_hom_transcendence_valuation_bounds_3 T) := Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.eraseLead_coeff]
      split_ifs with o
      exacts [(map_zero _).trans (o ▸ l.symm), rfl]
    refine ih _ (c ▸ Polynomial.eraseLead_support_card_lt fun o => n (by simp [o]))
      (Polynomial.eraseLead_natDegree_le_aux.trans d) (fun k => ?_) (by rw [← Polynomial.eval_map, u, Polynomial.eval_map, e]) (u ▸ n) rfl
    rw [Polynomial.eraseLead_coeff]
    split_ifs
    exacts [mvpoly_zero_in_norm_set, h k]
  · exact ⟨_, l, (ideal_smul_adjoin_characterization hY (h _)).up 1, lead hY d h e⟩
theorem period_domain_seminorm_axiom_bundle.mono {Y' : ℕ} (h : period_domain_seminorm_axiom_bundle T a Y) (l : Y ≤ Y') : period_domain_seminorm_axiom_bundle T a Y' := h.imp fun _ h => ⟨h.1, h.2.1.mono l, h.2.2.mono l⟩
theorem algebraic_independent_implies_vanishing (hY : approximation_growth_bounds.growth_param_conditions Y) (h : vanishing_ideal_cone_geometry Y a) : period_domain_seminorm_axiom_bundle T a (E 1 Y) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  have u : (eval_ring_hom_transcendence_valuation_bounds_3 T).comp C = algebraMap ℤ ℂ := RingHom.ext_int _ _
  refine apply_group_element_at_index hY (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => ?_) (by rw [Polynomial.eval₂_map, u]; exact e) ?_
  · rw [Polynomial.coeff_map]
    exact low_degree_small_coeff (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k)))
  · rwa [Polynomial.map_map, u, Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int]
theorem graph_is_open (t : ℂ) (Q : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ Q).map (eval_ring_hom_transcendence_valuation_bounds_3 T)).eval t = aeval (fun o : Option σ => o.elim t T) Q := by
  rw [Polynomial.eval_map, (dependence_transfer.opt _ _ Q).1]
  simp [eval_ring_hom_transcendence_valuation_bounds_3]
theorem invariant_submodule_trivial (two_pow_le_ack_three : gaussian_sum_period_domain) (n : ℕ) {Q : MvPolynomial (Option σ) ℤ} {B : ℝ} (h : integer_matrix_properties Q Y B) (b : 0 ≤ B)
    (d : ((optionEquivLeft ℤ σ Q).map (eval_ring_hom_transcendence_valuation_bounds_3 T)).natDegree ≤ n) (u : (optionEquivLeft ℤ σ Q).map (eval_ring_hom_transcendence_valuation_bounds_3 T) ≠ 0)
    (e : aeval (fun o : Option σ => o.elim z T) Q = 0) : ∃ Q : MvPolynomial (Option σ) ℤ, integer_matrix_properties Q Y (2 ^ (n * Y) * B) ∧
      aeval (fun o : Option σ => o.elim z T) Q = 0 ∧ aeval (fun o : Option σ => o.elim z T) (pderiv none Q) ≠ 0 := by
  induction n generalizing Q B with
  | zero => exact absurd d (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((graph_is_open z Q).trans e))).not_ge
  | succ n ih =>
    have l := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((graph_is_open z Q).trans e))
    by_cases o : aeval (fun o : Option σ => o.elim z T) (pderiv none Q) = 0
    · have v : (optionEquivLeft ℤ σ (pderiv none Q)).map (eval_ring_hom_transcendence_valuation_bounds_3 T) = ((optionEquivLeft ℤ σ Q).map (eval_ring_hom_transcendence_valuation_bounds_3 T)).derivative := by
        rw [Polynomial.derivative_map, (dependence_transfer.opt (eval_ring_hom_transcendence_valuation_bounds_3 T) z Q).2]
      rw [add_one_mul, pow_add, mul_assoc]
      exact ih ((two_pow_le_ack_three _ Q Y B none).1 h) (by positivity) (v ▸ Nat.le_of_lt_succ ((Polynomial.natDegree_derivative_lt l.ne').trans_le d))
        (v ▸ mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero l.ne') o
    · exact ⟨Q, h.mono le_rfl (le_mul_of_one_le_left b (one_le_pow_two _)), e, o⟩
variable [Fintype σ] [Fintype ι] [Fintype τ]
theorem den (hY : approximation_growth_bounds.growth_param_conditions Y) (c : Fintype.card τ ≤ Y) {u : τ → ℂ} (h : ∀ i, period_domain_seminorm_axiom_bundle T (u i) Y) :
    ∃ Δ : ℂ, Δ ≠ 0 ∧ ∀ o : Option τ, theta_function_properties_trace_identities_and_valuation_bounds T (o.elim Δ fun i => Δ * u i) (E 2 Y) := by
  classical
  choose f f_i_nonzero f1 f2 using h
  have p (s : Finset τ) : theta_function_properties_trace_identities_and_valuation_bounds T (∏ i ∈ s, f i) (E 1 Y) := by
    simpa using (ideal_smul_adjoin_characterization (T := f) hY (mv_poly_height_bound_mono (product_card_bound_analytic_combinatorics s fun i _ => variable_satisfies i) ((mul_one _).trans_le (s.card_le_univ.trans c)))).transpose_2 hY c f1
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => f_i_nonzero i, fun o => ?_⟩
  rcases o with _ | i
  · exact (p _).up 1
  · rw [Option.elim_some, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact (p _).mul (hY.E 1) ((f2 i).up 1)
theorem factorization_exponent_stability_result (g : approximation_growth_bounds.growth_param_conditions R) (c : Fintype.card ι ≤ R) {x : ι → ℂ} (hx : ∀ i, period_domain_seminorm_axiom_bundle T (x i) (E 2 R)) {P : MvPolynomial (ι ⊕ Unit) ℂ}
    (p : fast_growing_bounds_algebraic.analytic_path_structure R P) (e : eval (Sum.elim x fun _ => z) P = 0) {t : ℂ} (n : eval (Sum.elim x fun _ => t) P ≠ 0) : period_domain_seminorm_axiom_bundle T z (E 5 R) := by
  classical
  have s : P.support.card ≤ (R + 1) ^ (R + 1) := (K.bounded_integral_element_bounds.support_function_set p.1).trans (Nat.pow_le_pow_right (by omega) (by simpa))
  have c' : Fintype.card (Option (ι ⊕ P.support)) ≤ E 1 R :=
    le_trans (b := R + (R + 1) ^ (R + 1) + 1) (by simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]; omega) (single_index g)
  obtain ⟨Δ, delta_ne_zero, h⟩ := den (T := T) (g.E 2) (((Fintype.card_option.ge.trans' (Nat.le_succ _)).trans c').trans (E_geq_R_monotone_lower_bound 1 _))
    (u := Sum.elim x fun m : P.support => P.coeff m) (Sum.forall.2 ⟨hx, fun m => (algebraic_independent_implies_vanishing g (p.2 m)).mono (E_geq_R_monotone_lower_bound 1 _)⟩)
  have d (m : P.support) : ∑ j, m.1 (.inl j) + m.1 (.inr ()) ≤ R := by
    have := (le_totalDegree m.2).trans p.1
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at this
  let q : Polynomial (MvPolynomial (Option (ι ⊕ P.support)) ℤ) := ∑ m : P.support, Polynomial.monomial (m.1 (.inr ()))
    (X (some (.inr m)) * X none ^ (R - ∑ j, m.1 (.inl j)) * ∏ j, X (some (.inl j)) ^ m.1 (.inl j))
  have v (t : ℂ) : q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 fun o => o.elim Δ fun i => Δ * Sum.elim x (fun m : P.support => P.coeff m) i) t =
      Δ ^ (R + 1) * eval (Sum.elim x fun _ => t) P := by
    rw [Polynomial.eval₂_finsetSum, eval_eq', ← Finset.sum_coe_sort P.support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans (d m))
    rw [Polynomial.eval₂_monomial, Nat.sub_eq_of_eq_add' hr, show Δ ^ (R + 1) = _ from congrArg (fun n => Δ ^ (n + 1)) hr]
    simp only [eval_ring_hom_transcendence_valuation_bounds_3, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_prod, aeval_X, Option.elim_some, Option.elim_none,
      Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_sum_type,
      Fintype.sum_unique]
    ring
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ := apply_group_element_at_index (g.E 1) (q := q) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    (Polynomial.natDegree_monomial_le _).trans (((Nat.le_add_left _ _).trans (d m)).trans (E_geq_R_monotone_lower_bound 1 R))) (fun k => by
      rw [Polynomial.finsetSum_coeff]
      refine mv_poly_height_bound_mono (valuation_finsum (X := (R + 1) ^ (R + 1)) (Y := 1 + R + R * R) (fun m _ => ?_)
        ((Fintype.card_coe _).trans_le (s.trans Nat.lt_two_pow_self.le))) (single_index g)
      rw [Polynomial.coeff_monomial]
      split_ifs
      · exact mv_poly_height_bound_mul (mv_poly_height_bound_mul (variable_satisfies _) (mv_poly_height_bound_mono (mv_poly_height_bound_pow (variable_satisfies _) _) (by omega))) (mv_poly_height_bound_mono (product_card_bound_analytic_combinatorics (Y := R) _ fun j _ =>
          mv_poly_height_bound_mono (mv_poly_height_bound_pow (variable_satisfies _) _) ((mul_one _).trans_le ((Finset.single_le_sum (f := fun j => m.1 (.inl j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_right _ _).trans (d m))))) (Nat.mul_le_mul_right _ c))
      · exact mvpoly_zero_in_norm_set) ((v z).trans (by rw [e, mul_zero])) fun o => mul_ne_zero (pow_ne_zero _ delta_ne_zero) n (by
        rw [← v, ← Polynomial.eval_map, o, Polynomial.eval_zero])
  exact ⟨b, index_three, (bound_iterated.up 2).transpose_2 (g.E 4) (c'.trans (E_geq_R_monotone_lower_bound 3 _)) h, (k_leq_R_bound.up 2).transpose_2 (g.E 4) (c'.trans (E_geq_R_monotone_lower_bound 3 _)) h⟩
theorem eq_integer_lift (p1 : poly_q) (p2 : lie_adjoint_and_bilinear_forms) (g : approximation_growth_bounds.growth_param_conditions R) {s : ℕ} (c : s ≤ R) {w : Fin s → ℂ} (h : matrix_system_scalar R w z) : period_domain_seminorm_axiom_bundle w z (E 2 R) := by
  obtain ⟨Q, a, b, d⟩ := h
  obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
  refine apply_group_element_at_index (g.E 1) (q := optionEquivLeft ℤ _ Q) (((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _)).trans
    (a1.trans (E_geq_R_monotone_lower_bound 1 R))) (fun k => (p2 _ _ R (2 ^ R) ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => by
      rw [optionEquivLeft_coeff_coeff]; exact a2 _).mono (E_geq_R_monotone_lower_bound 1 R) ?_) (by rw [← Polynomial.eval_map, graph_is_open, b]) fun o => d ?_
  · rw [Fintype.card_fin]
    exact_mod_cast (single_index g (a := (R + 1) ^ s * 2 ^ R)).trans Nat.lt_two_pow_self.le
  · rw [← graph_is_open, ← (dependence_transfer.opt (eval_ring_hom_transcendence_valuation_bounds_3 w) z Q).2, ← Polynomial.derivative_map, o, Polynomial.derivative_zero, Polynomial.eval_zero]
theorem eq_field_map_congruence (two_pow_le_ack_three : gaussian_sum_period_domain) (g : approximation_growth_bounds.growth_param_conditions Y) {s : ℕ} {w : Fin s → ℂ} (i : AlgebraicIndependent ℚ w) (h : period_domain_seminorm_axiom_bundle w z Y) : matrix_system_scalar (E 4 Y) w z := by
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ := h
  obtain ⟨F, ackermann_13, solve_linear_system, zmod_two⟩ := divisibility_lift_from_elements g {b} (by have := implies_nine_le g; simp only [Finset.card_singleton]; omega) (by simpa)
  obtain ⟨p, ⟨m, d, k⟩, e⟩ : theta_function_properties_trace_identities_and_valuation_bounds w _ (E 3 Y) := (zmod_two b (Finset.mem_singleton_self b)).mul (g.E 2) (k_leq_R_bound.up 2)
  rw [← mul_assoc, div_mul_cancel₀ _ index_three] at e
  replace solve_linear_system : integer_matrix_properties F (E 3 Y) (2 ^ E 3 Y) := mv_poly_height_bound_mono solve_linear_system (E_geq_R_monotone_lower_bound 2 _)
  have g' := g.E 3
  change matrix_system_scalar (E 1 (E 3 Y)) w z
  generalize E 3 Y = Z at d k solve_linear_system g' ⊢
  have f_i_nonzero : eval_ring_hom_transcendence_valuation_bounds_3 w F ≠ 0 := fun o => ackermann_13 (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ ℚ).injective_int) F o)
  let Q : MvPolynomial (Option (Fin s)) ℤ := ∑ j ∈ Finset.range (p.natDegree + 1), rename some (p.coeff j) * (rename some F * X none) ^ j
  have v : (optionEquivLeft ℤ _ Q).map (eval_ring_hom_transcendence_valuation_bounds_3 w) = (p.map (eval_ring_hom_transcendence_valuation_bounds_3 w)).comp (Polynomial.C (eval_ring_hom_transcendence_valuation_bounds_3 w F) * Polynomial.X) := Polynomial.funext fun t => by
    rw [graph_is_open, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    simp [Q, eval_ring_hom_transcendence_valuation_bounds_3, aeval_rename, Function.comp_def]
  obtain ⟨Q', h⟩ := invariant_submodule_trivial (T := w) (z := z) two_pow_le_ack_three Z (Q := Q) (valuation_finsum (X := Z) (Y := Z + Z * (Z + 1)) (fun j hj => mv_poly_height_bound_mul (rename_preserves_coeff_bound _ (k j))
    (mv_poly_height_bound_mono (mv_poly_height_bound_pow (mv_poly_height_bound_mul (rename_preserves_coeff_bound _ solve_linear_system) (variable_satisfies _)) j) (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 hj).trans d))))
    ((Finset.card_range _).trans_le (d.trans_lt Nat.lt_two_pow_self))) (by positivity)
    (by rw [v, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ f_i_nonzero, mul_one]; exact Polynomial.natDegree_map_le.trans d)
    (by rw [v, Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero f_i_nonzero)]; exact (m.map _).ne_zero)
    (by rw [← graph_is_open, v, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e])
  exact ⟨Q', h.1.mono (single_index g') ((pow_add _ _ _).ge.trans (prime_at_least_two (single_index g'))), h.2⟩
theorem main_vanishing_theorem_polynomial_vanishing_conditions (p1 : poly_q) (p2 : lie_adjoint_and_bilinear_forms) (two_pow_le_ack_three : gaussian_sum_period_domain) : property_holds_on_set fun η I R => ∀ z : ℂ, triangular_group_structure ℂ R η z → matrix_system_scalar (A 3 R) (η ∘ I) z := fun s κ _ η I R g n h z r => by
  obtain ⟨P, p, e, t, u⟩ := r ()
  have v (t : ℂ) : eval (Sum.elim (fun i : κ × Unit => η i.1) fun _ : Unit => t) P = ev (η, t) P :=
    congrArg (eval · P) (funext fun i => by cases i <;> rfl)
  have c : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective _ h.1.injective.of_comp).trans n)
  exact (eq_field_map_congruence two_pow_le_ack_three (approximation_growth_bounds.growth_param_conditions.E g 5) h.1 (factorization_exponent_stability_result g (by simpa) (fun i : κ × Unit => eq_integer_lift p1 p2 g c (h.2 i.1)) p ((v z).trans e)
    ((v t).trans_ne u))).mono ((E_add_cancel 4 5 R).trans_le (idempotent_commutes_with_a 9 R g (single_index g)))
theorem polynomial_factorization_with_bezout_opaque (p1 : poly_q) (p2 : lie_adjoint_and_bilinear_forms) (two_pow_le_ack_three : gaussian_sum_period_domain) : nonsingular_extension_property := fun s κ _ η I R g n h z r =>
  (main_vanishing_theorem_polynomial_vanishing_conditions p1 p2 two_pow_le_ack_three s κ η I R g n h z r).mono (ackermann_level_ordering (by omega) R)

omit [Fintype ι] in
theorem lift {P : MvPolynomial ι ℂ} (h : fast_growing_bounds_algebraic.analytic_path_structure R P) : ∃ P' : MvPolynomial ι algebraic_closure_Q_in_C, ∀ x, aeval x P' = eval x P := by
  obtain ⟨P, rfl⟩ : P ∈ (MvPolynomial.map (algebraMap algebraic_closure_Q_in_C ℂ)).range := mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    obtain ⟨p, p0, -, -, e⟩ := h.2 m
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨p, p0, e⟩)⟩, rfl⟩
  exact ⟨P, fun x => (aeval_map_algebraMap ℂ x P).symm⟩
theorem analytic_closure_add_mul {α : Type} [derivation_basis_structure ℂ α] (g : growth_param_conditions R) (n : to_lex_ordering ℂ α ≤ R) (k : ℕ) {f f' : α → ℂ} (h : hermitian_complex_structure ℂ (A k R) f) (h' : hermitian_complex_structure ℂ (A k R) f') :
    (hermitian_complex_structure ℂ (A (k + 1) R) fun a => f a + f' a) ∧ hermitian_complex_structure ℂ (A (k + 1) R) fun a => f a * f' a := by
  have l := Z.bound_A_monotone k R
  rw [tower_law_A]
  simpa using (K.P.to_mvpolynomial ℂ α α _ (delta_pow_lower_bound g l) (n.trans l) (n.trans l)).2.2.2.2.2.1 Bool Finset.univ (cond · f f')
    (K.P.iterate_R_ge_two (delta_pow_lower_bound g l) (k := 2)) fun i _ => by cases i; exacts [h', h]
theorem opaque_composition_claim (p1 : poly_q) (p2 : lie_adjoint_and_bilinear_forms) (two_pow_le_ack_three : gaussian_sum_period_domain) (sp : main_spec_uniqueness) : main_lie_classification_prop := fun s κ _ η I R g n h x hx ind P Q p q => by
  obtain ⟨P', e⟩ := lift p
  obtain ⟨Q', e'⟩ := lift q
  have v (y : κ → ℂ) : aeval y (rename Prod.fst (P' - Q')) = ev y P - ev y Q := by rw [aeval_rename, map_sub, e, e']; rfl
  refine ⟨fun a => by_contra fun b => ?_, fun a => sub_eq_zero.1 ((v x).symm.trans (zariski_closure_membership_iff.1 hx _ ((v η).trans (sub_eq_zero.2 a))))⟩
  have l : R < A 1 R := lt_ack_right 6 R
  have g' := delta_pow_lower_bound g l.le
  have n0 : to_lex_ordering ℂ (κ → ℂ) ≤ R := (show Fintype.card (κ × Unit) = _ by simp).trans_le n
  have n1 : to_lex_ordering ℂ ((κ → ℂ) × ℂ) ≤ A 1 R := (Fintype.card_sum (α := κ × Unit) (β := Unit)).trans_le (n0.trans_lt l)
  obtain ⟨-, f1, f2, -⟩ := K.P.to_mvpolynomial ℂ (κ → ℂ) ℂ _ g' (n0.trans l.le) (K.P.iterate_R_ge_two g' (k := 1))
  have l_fixes_vector_c (P) (p : fast_growing_bounds_algebraic.analytic_path_structure R P) : hermitian_complex_structure ℂ (A 1 (A 1 R)) fun a : (κ → ℂ) × ℂ => ev a.1 P :=
    (K.P.to_mvpolynomial ℂ _ _ _ g' n1 (n0.trans l.le)).2.2.2.2.1 ℂ _ (ev · P) f1 fun _ => ⟨P, mv_poly_pred_monotone p l.le, fun _ => rfl⟩
  have bracket_mul_vec_commute_phi : hermitian_complex_structure ℂ (A 1 R) fun _ : (κ → ℂ) × ℂ => (-1 : ℂ) := K.P.ring_hom_agreement_on_vanishing_elements fun _ => K.P.root_of_power_implies_root (z := (-1 : ℂ)) g' 1 (by omega) (by norm_num)
  obtain ⟨G, h_main_conjunction, G2⟩ := (analytic_closure_add_mul g' n1 3 (analytic_closure_add_mul g' n1 2 (analytic_closure_add_mul g' n1 1 (K.P.mono f2 (Z.bound_A_monotone 1 _)) (l_fixes_vector_c P p)).2 (K.P.mono bracket_mul_vec_commute_phi (Z.bound_A_monotone 2 _))).1
    (K.P.mono (analytic_closure_add_mul g' n1 1 (analytic_closure_add_mul g' n1 0 bracket_mul_vec_commute_phi f2).2 (l_fixes_vector_c Q q)).2 (ackermann_level_ordering (by omega) _))).1 ()
  have ad_cubed_eq_ad (t : ℂ) : ev (η, t) G = t * (ev η P - ev η Q) - 1 := (G2 _).symm.trans (by
    change t * ev η P + -1 + -1 * t * ev η Q = _
    ring)
  have i := inv_mul_cancel₀ (sub_ne_zero.2 b : ev η P - ev η Q ≠ 0)
  have le_H_plus_one_times_pi := Z.bound_A_monotone 5 R
  have not_dvd_eight := l.trans_le (ackermann_level_ordering (show 1 ≤ 8 by omega) R)
  obtain ⟨y, hy, rfl⟩ := sp s (Option κ) (·.elim (ev η P - ev η Q)⁻¹ η) (some ∘ I) (A 8 R) (delta_pow_lower_bound g not_dvd_eight.le)
    (Fintype.card_option.trans_le (n.trans_lt not_dvd_eight)) ⟨h.1, Option.forall.2 ⟨tower_additivity 3 5 R ▸ main_vanishing_theorem_polynomial_vanishing_conditions p1 p2 two_pow_le_ack_three s κ η I _ (delta_pow_lower_bound g le_H_plus_one_times_pi) (n.trans le_H_plus_one_times_pi)
      (h.mono le_H_plus_one_times_pi) _ fun _ => ⟨G, tower_additivity 4 1 R ▸ h_main_conjunction, (ad_cubed_eq_ad _).trans (sub_eq_zero.2 i), 0, (ad_cubed_eq_ad 0).trans_ne (by simp)⟩,
      fun j => (h.2 j).mono not_dvd_eight.le⟩⟩ κ some I rfl x hx (tower_law_A 8 R ▸ ind)
  have := zariski_closure_membership_iff.1 hy (X none * rename some (rename Prod.fst (P' - Q')) - 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_rename, v, map_one]; exact sub_eq_zero.2 i)
  rw [map_sub, map_mul, aeval_rename, v, sub_eq_zero.2 (show ev (y ∘ some) P = ev (y ∘ some) Q from a)] at this
  simp at this

end fast_growing_bounds_algebraic.Z.polynomial_vanishing_conditions
