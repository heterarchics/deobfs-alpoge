import Proofs.empty_module_15
import Proofs.ideal_valuation_degree_bounds
import Proofs.height_weight_bounds
import Proofs.valuation_congruence_properties
set_option autoImplicit false
open MvPolynomial IntermediateField reduction_valuation_roth E291425 bounded_ackermann_dependence_framework bounded_polynomial_systems.algebraic_independence_bounding
open Module (finrank)
open algebraic_height_dependence (ht_power_le_one)
open hilbert_function_degree_bounds (Le T_inequality_via_sum_indices T_lower_bound_via_x T_monotone_in_both_args tower_le_monotone)
open hilbert_function_degree_bounds.B.Z (height_of_coeff_via_option_equiv monotone_upper_algebraic_adjoin_dependence optionEquivLeft_eval2_aeval_algebraic_adjoin_dependence)
open Fintype (card)
open scoped Classical
noncomputable section
namespace effective_complexity_bounds.K

namespace minimal_polynomial_degree_bounds
theorem minpoly_degree_bound_via_intermediate (k F : Type) {L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree := by
  have i : IsIntegral F c := IsAlgebraic.isIntegral ⟨q, q0, h⟩
  have := adjoin.finiteDimensional i
  have : FiniteDimensional k F⟮c⟯ := Module.Finite.trans F _
  have : IsScalarTower k F⟮c⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have a : (minpoly k (AdjoinSimple.gen F c)).natDegree ≤ finrank k F⟮c⟯ := minpoly.natDegree_le _
  have b : minpoly k c = minpoly k (AdjoinSimple.gen F c) :=
    minpoly.algebraMap_eq (algebraMap F⟮c⟯ L).injective (AdjoinSimple.gen F c)
  rw [← Module.finrank_mul_finrank k F F⟮c⟯, adjoin.finrank i, ← b] at a
  exact a.trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c q0 h)))
theorem defect_le_self_pairing {k L : Type} [Field k] [Field L] [Algebra k L] (F : IntermediateField k L) [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree :=
  minpoly_degree_bound_via_intermediate k F c q q0 h

variable {τ : Type} {g : ℕ} {w : τ → dual_algebraic_closure_Q} {H : MvPolynomial (Option τ) ℤ}
theorem perm_on_tagged_product (hb : main_estimates_and_descent g H) : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ τ H) :=
  ⟨by rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree _ _).trans hb.1, height_of_coeff_via_option_equiv hb⟩
theorem nz (hw : ¬ bounded_algebraic_dependence g w) (h0 : H ≠ 0) (hb : main_estimates_and_descent g H) :
    (optionEquivLeft ℤ τ H).map (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] dual_algebraic_closure_Q).toRingHom ≠ 0 := fun h => by
  refine hw ⟨(optionEquivLeft ℤ τ H).coeff (optionEquivLeft ℤ τ H).natDegree,
    Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0), height_of_coeff_via_option_equiv hb _, ?_⟩
  have := Polynomial.coeff_map (p := optionEquivLeft ℤ τ H) (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] dual_algebraic_closure_Q).toRingHom
    (optionEquivLeft ℤ τ H).natDegree
  rw [h, Polynomial.coeff_zero] at this
  exact this.symm
theorem encard_cover_bound [Fintype τ] (hw : ¬ bounded_algebraic_dependence g w) (c : card τ ≤ g) :
    ∃ s : Finset dual_algebraic_closure_Q, s.card ≤ hilbert_function_degree_bounds.T 12 g ∧ ∀ a, a ∈ s ↔ bounded_dependence_with_constant g w a := by
  have c0 := hilbert_function_degree_bounds.B.eigenvalue_lattice_bounds.card_bound_trivial (Option τ) g
  have f := Set.finite_of_encard_le_coe c0
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_option] at c0
  have t0 : g + (card τ + 1) ≤ hilbert_function_degree_bounds.T 2 g := T_inequality_via_sum_indices 2 0 ((Le.le_of_le_R (T_lower_bound_via_x 0 le_rfl)).add ((Le.le_of_le_R (T_lower_bound_via_x 0 c)).add Le.le_of_le_default))
  have t : hilbert_function_degree_bounds.T 8 (g + (card τ + 1)) ≤ hilbert_function_degree_bounds.T 11 g := T_monotone_in_both_args (tower_le_monotone t0)
  refine ⟨(f.toFinset.biUnion fun H => ((optionEquivLeft ℤ τ H).map
    (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] dual_algebraic_closure_Q).toRingHom).roots.toFinset).filter (bounded_dependence_with_constant g w),
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (T_inequality_via_sum_indices 1 11 ((Le.le_of_le_R (c0.trans t)).mul (Le.le_of_le_R (T_lower_bound_via_x 11 le_rfl))))),
    fun a => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (perm_on_tagged_product (f.mem_toFinset.1 m)).1))
  · obtain ⟨H, h0, hb, he⟩ := h
    refine Finset.mem_biUnion.2 ⟨H, f.mem_toFinset.2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (nz hw h0 hb), Polynomial.IsRoot.def, Polynomial.eval_map]
    exact (optionEquivLeft_eval2_aeval_algebraic_adjoin_dependence a w H).trans he
theorem max_fiber_cardinality (F : IntermediateField ℚ dual_algebraic_closure_Q) [FiniteDimensional ℚ F] (hw : ¬ bounded_algebraic_dependence g w) (m : ∀ t, w t ∈ F) {a : dual_algebraic_closure_Q}
    (h : bounded_dependence_with_constant g w a) : (minpoly ℚ a).natDegree ≤ finrank ℚ F * g := by
  obtain ⟨H, h0, hb, he⟩ := h
  have e : (algebraMap F dual_algebraic_closure_Q).comp (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom =
      (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] dual_algebraic_closure_Q).toRingHom := ringHom_ext' (RingHom.ext_int _ _) fun i => by
    show algebraMap F dual_algebraic_closure_Q (aeval (fun t => (⟨w t, m t⟩ : F)) (X i : MvPolynomial τ ℤ)) = aeval w (X i : MvPolynomial τ ℤ)
    rw [aeval_X, aeval_X]; rfl
  refine (defect_le_self_pairing F a ((optionEquivLeft ℤ τ H).map (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom)
    (fun z => nz hw h0 hb ?_) ?_).trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_map_le.trans (perm_on_tagged_product hb).1))
  · rw [← e, ← Polynomial.map_map, z, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, e]
    exact (optionEquivLeft_eval2_aeval_algebraic_adjoin_dependence a w H).trans he
theorem height_bound_from_finite_field (F : IntermediateField ℚ dual_algebraic_closure_Q) (fd : FiniteDimensional ℚ F) (r : finrank ℚ F ≤ hilbert_function_degree_bounds.T 12 g) {a : dual_algebraic_closure_Q} (u : a ∈ F)
    (h : ht_power_le_one a ≤ g) : dimension_parameters (hilbert_function_degree_bounds.T 20 g) a := by
  haveI reduction_map_nonvanishing_coefficient : NumberField F := { to_finiteDimensional := fd }
  have hq : ∀ x : F, ht_power_le_one x.1 = Height.logHeight₁ x / finrank ℚ F := algebraic_height_dependence.monomial_decomposition.log_height_one_eq_normalized ⟨F, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have ev : ∀ (x : F) (p : Polynomial ℤ), Polynomial.aeval x.1 p = (Polynomial.aeval x p).1 :=
    Polynomial.aeval_algHom_apply (algebraMap F dual_algebraic_closure_Q).toIntAlgHom
  obtain ⟨p, a0, a1, a2, a3⟩ := polynomial_coefficient_height_bounds.lift_2 (K := F) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
  exact monotone_upper_algebraic_adjoin_dependence (polynomial_coefficient_height_bounds.algebraic_degree_monotone_polynomial_coefficient_height_bounds ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩)
    (T_inequality_via_sum_indices 1 19 ((Le.le_of_le_R le_rfl).add Le.le_of_le_default))
end minimal_polynomial_degree_bounds
open minimal_polynomial_degree_bounds
theorem effective_height_bound_number_field_main : effective_height_bound_number_field := by
  have i : ∀ a : dual_algebraic_closure_Q, IsIntegral ℚ a := fun a => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine ⟨fun g a d h => (height_bound_from_finite_field ℚ⟮a⟯ (adjoin.finiteDimensional (i a)) (T_lower_bound_via_x 12 ((adjoin.finrank (i a)).trans_le d))
    (mem_adjoin_simple_self ℚ a) h).mono (T_small_le_U_succ (U_lower_bound 0 g)), fun Ω τ _ _ _ _ G M g hG hy => ?_⟩
  obtain ⟨reduction_map_nonvanishing_coefficient, r, -⟩ := (bounded_ackermann_dependence_framework.le_of_le_default g).2.2.2.2.2.2
  have fd : FiniteDimensional ℚ (galois_stability_and_eigenvalue_rigidity g) := reduction_map_nonvanishing_coefficient.to_finiteDimensional
  by_cases c : card τ ≤ g
  swap
  · exact ⟨⟨galois_stability_and_eigenvalue_rigidity g, fd⟩, r.trans (T_small_le_U_succ (U_lower_bound 1 g)), fun a h => absurd h.1 c⟩
  have energy_function_graded_submodule_complex_bounds : g ≤ G := (U_lower_bound 1 g).trans hG
  have hw : ¬ bounded_algebraic_dependence g fun t => M.val (M.y t) := fun h => M.gen (monotone_upper_algebraic_adjoin_dependence h energy_function_graded_submodule_complex_bounds)
  obtain ⟨s, sc, hs⟩ := encard_cover_bound hw c
  have V := bounded_ackermann_dependence_framework.lie_algebra_integral_bounds.val Ω τ G M
  have key : ∀ a, cardinality_bounded_dependence_with_constant M.y g a → bounded_dependence_with_constant g (fun t => M.val (M.y t)) (M.val a) := fun a h => by
    obtain ⟨H, h0, hb, he⟩ := h.2
    have e := ((V.2.1 (Option τ) (fun o => o.elim a M.y) fun o => by cases o; exacts [(V.1 g a energy_function_graded_submodule_complex_bounds h).1, M.pt _]).2 H).2
    have e' : (fun o : Option τ => o.elim (M.val a) fun t => M.val (M.y t)) = fun l : Option τ => M.val (l.elim a M.y) := by
      funext o; cases o <;> rfl
    refine ⟨H, h0, hb, ?_⟩
    rw [e']
    exact e.symm.trans ((congrArg M.val he).trans (M.spec 0 0 (by simp)))
  have q : ∀ z ∈ s, ∃ q : Polynomial ℚ, q ≠ 0 ∧ q.natDegree ≤ hilbert_function_degree_bounds.T 15 g * g ∧ Polynomial.aeval z q = 0 := fun z m =>
    ⟨minpoly ℚ z, minpoly.ne_zero (i z), (max_fiber_cardinality (galois_stability_and_eigenvalue_rigidity g) hw hy ((hs z).1 m)).trans (Nat.mul_le_mul_right _ r), minpoly.aeval ℚ z⟩
  have t : (hilbert_function_degree_bounds.T 15 g * g) ^ s.card ≤ hilbert_function_degree_bounds.T 18 g :=
    T_inequality_via_sum_indices 3 15 (((Le.le_of_le_R le_rfl).mul (Le.le_of_le_R (T_lower_bound_via_x 15 le_rfl))).pow (Le.le_of_le_R (T_monotone_in_both_args sc)))
  have t2 : 2 * g + 2 ≤ hilbert_function_degree_bounds.T 2 g := T_inequality_via_sum_indices 2 0 ((Le.mul Le.le_of_le_default (Le.le_of_le_R (T_lower_bound_via_x 0 le_rfl))).add Le.le_of_le_default)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 2 * g + 2 ≤ U 1 g := t2.trans (T_small_le_U_succ (U_lower_bound 0 g))
  refine ⟨⟨adjoin ℚ (s : Set dual_algebraic_closure_Q), finiteDimensional_adjoin fun z _ => i z⟩,
    ((polynomial_coefficient_height_bounds.objective_function s q).trans t).trans (T_small_le_U_succ (U_lower_bound 1 g)), fun a h => ⟨subset_adjoin ℚ _ ((hs _).2 (key a h)), ?_⟩⟩
  obtain ⟨H, h0, hb, he⟩ := key a h
  refine ((bounded_ackermann_dependence_framework.valuation_height_axiom_holds.2 τ g fun t => M.val (M.y t)).2 _ _ (perm_on_tagged_product hb) (nz hw h0 hb) ((optionEquivLeft_eval2_aeval_algebraic_adjoin_dependence _ _ H).trans he)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast bound_on_bind_one_pow_lie_lattice_entry_bounds) ?_)
  exact add_nonneg (Finset.sum_nonneg fun l _ => (bounded_ackermann_dependence_framework.valuation_height_axiom_holds.1 _ 0).1) zero_le_one
end effective_complexity_bounds.K
