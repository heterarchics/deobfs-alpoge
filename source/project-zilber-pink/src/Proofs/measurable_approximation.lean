import Proofs.inflating_function_iterate
import Proofs.root_count_determinants
import Proofs.bounded_complex_property

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.polynomial_aeval_transfer
open MvPolynomial tower_exp_and_integral_bounds
open scoped Classical

theorem proj : polynomial_root_invariance := fun s ζ F R o b r l Q q p p' h => by
  have u : 2 * R + 2 ≤ F^[0 + 1] R := o.infl_bound_via (j := 1) b (le_trans (by nlinarith) (sq_le_pow_three R))
  have z := q.implies_iterate3 o (k := 0) (R' := R) (by omega) (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have w : ∀ x ≤ nat_poly_bound_growth_bound_predicates^[3] (nat_poly_bound_growth_bound_predicates^[3] (F^[0 + 1] R)), x ≤ F^[2] R := fun x a =>
    o.infl_bound_via (j := 3 + 3) (k := 1) b (a.trans (Function.iterate_add_apply nat_poly_bound_growth_bound_predicates 3 3 _).ge)
  have v := u.trans (R_le_iterated_F 3 _)
  generalize nat_poly_bound_growth_bound_predicates^[3] (F^[0 + 1] R) = L at z w v
  replace w : ∀ x ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates L)), x ≤ F^[2] R := w
  have integer_matrix_one := fun i => (z.compose_single i).mono le_rfl (power_ge_self L)
  have total_scale := fun i => ((z.over_partial_derivative none).compose_single i).mono le_rfl (matrix_mul_span_mem le_rfl (show R ≤ L by omega))
  have d : (box_sum_over_finite_set Q p).degree = (box_sum_over_finite_set Q p').degree := congrArg Finset.max (Finset.ext fun i => by
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, univariate_coefficient_formula, univariate_coefficient_formula, Ne, Ne,
      h _ ((integer_matrix_one i).over_implies (o.le 2 R) (w _ ((power_ge_self _).trans (power_ge_self _))))])
  have n : box_sum_over_finite_set Q p = 0 ↔ box_sum_over_finite_set Q p' = 0 := by rw [← Polynomial.degree_eq_bot, d, Polynomial.degree_eq_bot]
  refine ⟨d, ?_⟩
  by_cases n0 : box_sum_over_finite_set Q p = 0
  · rw [n0, n.1 n0]
  have key : ∀ x y : V r, (∀ P, is_algebraic_relation ζ (F^[2] R) P → eval x P = 0 → eval y P = 0) → box_sum_over_finite_set Q x ≠ 0 → box_sum_over_finite_set Q y ≠ 0 →
      ∀ k ≤ R, (box_sum_over_finite_set Q x).roots.toFinset.card ≤ k → (box_sum_over_finite_set Q y).roots.toFinset.card ≤ k := fun x y h n n' k a => by
    have e := univariate_derivative_formula Q
    have c : Fintype.card (Fin (k + 1) ⊕ Fin (k + 1)) ≤ nat_poly_bound_growth_bound_predicates L := le_trans (by rw [Fintype.card_sum, Fintype.card_fin]; omega) (power_ge_self L)
    simp only [eq_matrix_block_congruence] at e n n' ⊢
    exact index_type_constructor (representable_by_polynomial ζ R (nat_poly_bound_growth_bound_predicates L)) .integrable_zero_2 integer_matrix_one total_scale (e x) (e y) (fun M m => h _ ((representable_by_polynomial.det m).over_implies
      (w _ ((matrix_mul_span_mem c (le_trans (by omega) (power_ge_self L))).trans (power_ge_self _)))
      (w _ (matrix_mul_span_mem ((Nat.factorial_le c).trans (factorial_le_tower_exp _)) (two_pow_q_leq_C (by omega) (by omega)))))) n n'
  have g : ∀ x : V r, (box_sum_over_finite_set Q x).roots.toFinset.card ≤ R := fun x =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((univariate_natDegree_bound Q x).trans q.degree_2))
  exact le_antisymm (key p' p (fun P a => (h P a).2) (mt n.2 n0) n0 _ (g _) le_rfl) (key p p' (fun P a => (h P a).1) n0 (mt n.2 n0) _ (g _) le_rfl)

theorem secondary_iteration_function_exists : existence_of_iteration_function := fun s ζ => by
  have : ∀ R : ℕ, ∃ c : ℕ, ∀ P : MvPolynomial (Fin s) ℤ, spectral_gap_data R P → ‖aeval ζ P‖⁻¹ ≤ c := fun R => by
    obtain ⟨S, -, h⟩ := finite_complex_polynomials_bounded_height (ζ := ζ) (κ := Empty) (R := R) (R' := R + s + 65536) le_add_self (by omega) (by rw [Fintype.card_empty]; omega)
    refine ⟨S.sup fun Q => ⌈‖Q.coeff 0‖⁻¹⌉₊, fun P p => Nat.ceil_le.1 ?_⟩
    simpa only [coeff_zero_C] using Finset.le_sup (f := fun Q : MvPolynomial Empty ℂ => ⌈‖Q.coeff 0‖⁻¹⌉₊) ((h (C (aeval ζ P))).2
      (is_algebraic_relation.height_from_integer_coefficients (d := 0) (totalDegree_C _).le fun w _ => ⟨P, p, by rw [Subsingleton.elim w 0, coeff_zero_C]⟩))
  choose c h using this
  refine ⟨fun t => A 9 t + (s + ⌈‖ζ‖⌉₊ + ∑ i ∈ Finset.range (t + 1), c i), ⟨fun x y l => add_le_add ((ack_mono_right 6).iterate 9 l)
    (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))), fun _ => le_self_add⟩,
    ⟨(le_self_add.trans le_self_add).trans le_add_self, fun i => (norm_le_pi_norm ζ i).trans
      (Nat.ceil_le.1 ((le_add_self.trans le_self_add).trans le_add_self))⟩, fun t P p z => ?_⟩
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z)).1 ((h t P p).trans (Nat.cast_le.2
    (((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ t)).trans le_add_self).trans le_add_self)))

theorem tertiary_specific_iteration_function_exists : specific_iteration_function_exists := fun s ζ R b l a => by
  have g : ∀ t x, x ≤ nat_poly_bound_growth_bound_predicates^[28] (t + R) → ((x : ℝ) + 1) ≤ (A 10 (t + R) : ℕ) := fun t x h => by
    have := iterated_map_bound_bounded_k (k := 28 + 1) (R := t + R) (le_trans b le_add_self)
    rw [Function.iterate_succ_apply'] at this
    exact_mod_cast gl_scaling_invariance.up (((show x + 1 ≤ (x + 2) * (x + 2) by nlinarith).trans ((sq_le_pow_three x).trans (strict_mono_iff h))).trans this) (by decide)
  refine ⟨⟨fun x y h => (ack_mono_right 6).iterate 10 (Nat.add_le_add_right h R),
    fun t => gl_scaling_invariance.up (j := 9) ((ack_mono_right 6).iterate 9 le_self_add) (by decide)⟩,
    ⟨gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (l.trans le_add_self), fun i => (K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality R _ (a i)).1.trans (g 0 R (le_add_self.trans (R_le_iterated_F _ _)))⟩, fun t P p z => ?_⟩
  have b' : 2 ≤ t + R := by unfold growth_param_conditions at b; omega
  have q := (valuation_bind (σ := Empty) (R := t + R) (f := fun i => C (ζ i)) (T := map (Int.castRingHom ℂ) P) (by simp)
    (by rw [Fintype.card_fin]; omega) b' (fun i => constant_polynomial_valuation (denominator_monotone (a i) le_add_self))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans (p.1.trans le_self_add), fun m => by
      rw [coeff_map]; exact alpha_k_is_integer ((p.2 m).trans (by push_cast; omega)) (by omega)⟩).2 0
  have e : bind₁ (fun i => C (ζ i)) (map (Int.castRingHom ℂ) P) = (C (aeval ζ P) : MvPolynomial Empty ℂ) := by
    clear p z q
    induction P using MvPolynomial.induction_on <;> simp [*]
  rw [e, coeff_zero_C] at q
  exact ((K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality _ _ q).2.1 z).trans (mul_le_mul_of_nonneg_right (g t _ le_rfl) (norm_nonneg _))

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.polynomial_aeval_transfer
