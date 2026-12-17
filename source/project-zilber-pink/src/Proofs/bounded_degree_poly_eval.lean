import Proofs.inductive_nonsingular_independence
import Proofs.bounded_degree_poly_eval_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.analytic_root_selection
open MvPolynomial fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open almost_complex_lattice_automorphic.Z (local_index_type)
open scoped Classical

theorem main_result_placeholder_bounded_degree_poly_eval (x_var_high : ideal_generation_property_independence_tower) (rel_index_multiplicative_formula : K.lie_ideal_nerette_bound) (he : K.matrix_kernel_degree_bound_bounded_complex_field_properties) (alternating_form : K.bounded_equivalence_instance_one) : degree_reduced_monic_polynomial := fun s κ _ η I R b n pr a₁ a₂ S Q d₁ d₂ ⟨m, h⟩ => by
  obtain ⟨c₁, rfl⟩ := total_degree_bounded_polynomial_in_image d₁
  obtain ⟨c₂, rfl⟩ := total_degree_bounded_polynomial_in_image d₂
  have y := x_var_high s κ η I R b n pr
  have f_preserves_bound : ∀ k, growth_param_conditions (A k R) := fun k => le_trans b (bound_A_monotone k R)
  have l : 2 ≤ A 11 R := le_trans (by omega) (show 65536 ≤ _ from f_preserves_bound 11)
  have l1 := one_le_two.trans l
  have r := bound_A_monotone 11 R
  let α := ((κ → Fin (R + 1)) → ℂ) × ((κ → Fin (R + 1)) → ℂ)
  have sc_J_pow_floor : Fintype.card S ≤ R := (Fintype.card_subtype_le _).trans n
  have e0 : to_lex_ordering ℂ α = (R + 1) ^ Fintype.card κ + (R + 1) ^ Fintype.card κ := (Fintype.card_congr
    (.refl ((κ → Fin (R + 1)) × Unit ⊕ (κ → Fin (R + 1)) × Unit))).trans (by simp)
  have e1 : to_lex_ordering ℂ (Option S → ℂ) = Fintype.card S + 1 := (Fintype.card_congr (.refl (Option S × Unit))).trans (by simp)
  have e2 : to_lex_ordering ℂ (κ → ℂ) = Fintype.card κ := Fintype.card_congr (Equiv.prodPUnit κ)
  have g_inverse_lipschitz : to_lex_ordering ℂ (α × (Option S → ℂ)) = to_lex_ordering ℂ α + to_lex_ordering ℂ (Option S → ℂ) := Fintype.card_sum
  have eventually_property_c_at_top : to_lex_ordering ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) = to_lex_ordering ℂ (α × (Option S → ℂ)) + to_lex_ordering ℂ (κ → ℂ) := Fintype.card_sum
  have n0 : to_lex_ordering ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) ≤ A 11 R := by
    have := two_pow_q_leq_C (a := R + 1) (b := Fintype.card κ) (x := R) (by omega) (by omega)
    have := power_ge_self R
    have := sq_le_pow_three (nat_poly_bound_growth_bound_predicates R)
    rw [eventually_property_c_at_top, g_inverse_lipschitz, e2, e1, e0]
    exact le_trans (show _ ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates R) by nlinarith) ((iterated_map_bound_bounded_k (k := 2) b).trans (tower_index_monotone (by omega) R))
  have co := is_bounded_degree_poly_eval.co (α := (α × (Option S → ℂ)) × (κ → ℂ)) l1
  have v : ∀ j, is_bounded_degree_poly_eval (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 j := fun j => (co (Sum.inr (j, ())) :)
  have x : ∀ j, is_bounded_degree_poly_eval (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.1.2 j := fun j => (co (Sum.inl (Sum.inr (j, ()))) :)
  have p1 := is_bounded_degree_poly_eval.to_mvpolynomial n0 l (n.trans r) v r (c := fun p => p.1.1.1) fun j => (co (Sum.inl (Sum.inl (Sum.inl (j, ())))) :)
  have p2 := is_bounded_degree_poly_eval.to_mvpolynomial n0 l (n.trans r) v r (c := fun p => p.1.1.2) fun j => (co (Sum.inl (Sum.inl (Sum.inr (j, ())))) :)
  have two_pow_le_ack_three := is_bounded_degree_poly_eval.mul (n0.trans (R_le_iterated_F 28 _)) (l.trans (R_le_iterated_F 28 _)) ((x none).mono (R_le_iterated_F 28 _)) p1
  have u : ∀ k ≤ 99, nat_poly_bound_growth_bound_predicates^[k] (A 11 R) ≤ A 12 R := fun k h => (iterated_map_bound_bounded_k (f_preserves_bound 11)).trans_eq (A_composition_law_bounded_growth_height_transcendence 1 11 R)
  have r1 : A 11 R ≤ A 12 R := tower_index_monotone (by omega) R
  have z := is_bounded_degree_poly_eval.integrable_zero_2 (α := (α × (Option S → ℂ)) × (κ → ℂ)) (l1.trans r1)
  have degree_triple := (Nat.le_add_right _ _).trans (eventually_property_c_at_top.ge.trans n0)
  have yz := Set.ext_iff.1 ((congrArg (zeroLocus ℂ) y).trans (zeroLocus_span _))
  have D := predicate_exists_snd alternating_form (f_preserves_bound 12) (degree_triple.trans r1) (e2.trans_le (n.trans (r.trans r1)))
    (S := fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 ∈ local_index_type η ∧ eval p.2 (to_mvpolynomial R p.1.1.2) ≠ 0 ∧
      p.1.2 none * eval p.2 (to_mvpolynomial R p.1.1.1) = eval p.2 (to_mvpolynomial R p.1.1.2) ∧ ∀ j : S, p.1.2 (some j) = p.2 j) fun _ p _ p' q k =>
    ⟨(yz _).2 fun f t => (((is_bounded_degree_poly_eval.ev n0 l (n.trans r) v t.2).mono (u 28 (by omega))).eq z q).1 ((yz _).1 k.1 f t),
    ((p2.mono (u 28 (by omega))).eq z q).not.1 k.2.1,
    ((two_pow_le_ack_three.mono ((Function.iterate_add_apply nat_poly_bound_growth_bound_predicates 8 28 _).ge.trans (u _ (by omega)))).eq (p2.mono (u 28 (by omega))) q).1 k.2.2.1,
    fun j => (((x (some j)).mono r1).eq ((v j).mono r1) q).1 (k.2.2.2 j)⟩
  rw [A_composition_law_bounded_growth_height_transcendence] at D
  have r2 : A 11 R ≤ A (1 + 12) R := tower_index_monotone (by omega) R
  have shift_two : Fintype.card (Option S) ≤ A (1 + 12) R := Fintype.card_option.trans_le (e1.ge.trans ((Nat.le_add_left _ _).trans (g_inverse_lipschitz.ge.trans (degree_triple.trans r2))))
  have G := ((rel_index_multiplicative_formula α (Option S) _ _ (c₁, c₂) (f_preserves_bound _) ((Nat.le_add_right _ _).trans (g_inverse_lipschitz.ge.trans (degree_triple.trans r2))) shift_two D).2 _ (Set.mem_insert _ _)).1
  rw [A_composition_law_bounded_growth_height_transcendence] at G
  obtain ⟨B, hB⟩ := monic_polynomial_vanishing_ideal_element m (T := {x | ∃ y, y ∈ local_index_type η ∧ eval y (to_mvpolynomial R c₂) ≠ 0 ∧ x none * eval y (to_mvpolynomial R c₁) = eval y (to_mvpolynomial R c₂) ∧
    ∀ j : S, x (some j) = y j}) fun x ⟨y, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ =>
      ⟨eval y (to_mvpolynomial R c₁) / eval y (to_mvpolynomial R c₂), by rw [← mul_div_assoc, unit_shift_lemma, div_self matrix_left_inverse], by rw [funext pair_four_eq_neg_2]; exact h y matrix_right_inverse matrix_left_inverse⟩
  obtain ⟨B, germ_valuation_axioms, etale_lifting⟩ := lift_mul_invariance (shift_two.trans (tower_index_monotone (by omega) R)) he (f_preserves_bound _) G none hB
  rw [A_composition_law_bounded_growth_height_transcendence] at germ_valuation_axioms
  obtain ⟨Q', q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := monic_poly_vanishing_on_variety germ_valuation_axioms etale_lifting
  refine ⟨Q', ⟨q_bracket_bound, fun y matrix_right_inverse matrix_left_inverse => four_arg_typed_product _ _ fun unit_shift_lemma => ⟨y, matrix_right_inverse, matrix_left_inverse, ?_, fun _ => rfl⟩⟩, pm_identity.trans ?_,
    fun i => (ev_negation_identity i).trans (tower_index_monotone (by omega) R)⟩
  · exact (congrArg (· * _) (inv_div _ _)).trans (div_mul_cancel₀ _ (div_ne_zero_iff.1 unit_shift_lemma).1)
  · exact ((Nat.le_mul_self _).trans ((sq_le_pow_three _).trans (iterated_map_bound_bounded_k (k := 1) (f_preserves_bound _)))).trans ((A_composition_law_bounded_growth_height_transcendence 1 _ R).trans_le (tower_index_monotone (by omega) R))

end fast_growing_bounds_algebraic.Z.analytic_root_selection
