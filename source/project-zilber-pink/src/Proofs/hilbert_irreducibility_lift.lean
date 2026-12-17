import Proofs.theta_covering_conditions
import Proofs.polynomial_vanishing_approximation
import Proofs.ackermann_growth_bounds
import Proofs.invariant_set_trichotomy
import Proofs.bounded_predicate_tower

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.Q.hilbert_irreducibility_polynomial_lift
open MvPolynomial fast_growing_bounds_algebraic fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex
variable {κ : Type} [Fintype κ] {R : ℕ} {η : ℂ}
attribute [local irreducible] fast_growing_bounds_algebraic.A

theorem property_z_monotone_in_R (h : polynomial_data_structure R η) : vanishing_ideal_cone_geometry R η := by
  obtain ⟨P, p0, ⟨d, s⟩, e⟩ := h
  have u : ∀ m : Unit →₀ ℕ, Finsupp.single () (m ()) = m := fun m => Finsupp.ext fun _ => Finsupp.single_eq_same
  have c : ∀ i, (∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m)).coeff i = P.coeff (Finsupp.single () i) := fun i => by
    refine (map_sum (Polynomial.lcoeff ℤ i) _ _).trans ((Finset.sum_eq_single (Finsupp.single () i) (fun m _ n => ?_) fun n => ?_).trans ?_)
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, if_neg]
      rintro rfl
      exact n (u m).symm
    · rw [notMem_support_iff.1 n, map_zero, map_zero]
    · simp
  refine ⟨∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m), fun z => p0 (MvPolynomial.ext _ _ fun m => ?_),
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (c i).trans (by_contra fun n => ?_), fun i => (c i).symm ▸ s _, ?_⟩
  · have := c (m ())
    rw [z, u] at this
    simpa using this.symm
  · have := tower_exp_and_integral_bounds.monomial_eval_norm_bound d (mem_support_iff.2 n) ()
    rw [Finsupp.single_eq_same] at this
    omega
  · rw [aeval_def, eval₂_eq'] at e
    simpa using e
theorem injectivity_outside_I {x x' : κ → ℂ} {P : MvPolynomial κ ℂ} (l : 1 ≤ R) (e : Eqv base_scale_factor R () x () x') (h : analytic_path_structure R P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : κ → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (κ × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (rename_preserves_coeff_bound (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem modify_omega (b : growth_param_conditions R) (c : Fintype.card κ ≤ R) (a : vanishing_ideal_cone_geometry R η) {P : MvPolynomial (Option κ) ℤ} (h : spectral_gap_data R P) :
    ∃ Q, analytic_path_structure (A 2 R) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P := by
  refine ⟨bind₁ (fun o => o.elim (C η) X) (map (algebraMap ℤ ℂ) P), mv_poly_pred_monotone (tower_exp_and_integral_bounds.valuation_bind (R := A (0 + 1) R) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c)
    (Fintype.card_option.trans_le (gl_scaling_invariance.ad b (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide)))) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide)) (fun o => ?_)
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer h.1), fun m => ?_⟩) ((tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (gl_scaling_invariance.tower_one_lower_bound b)).trans gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le), fun x => ?_⟩
  · cases o
    exacts [tower_exp_and_integral_bounds.constant_polynomial_valuation (elem_pred_monotone a (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)), variable_satisfies (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide)) _]
  · rw [coeff_map]
    exact elem_pred_monotone (tower_exp_and_integral_bounds.alpha_k_is_integer (h.2 m) (le_trans (by decide) b)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)
  · exact (aeval_bind₁ x _ _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp)))
theorem snd {S : (κ → ℂ) → Prop} (l : 1 ≤ R) (d : complex_invariance R S) : complex_invariance R fun w : Unit × (κ → ℂ) => S w.2 :=
  fun _ w _ w' u => d () _ () _ fun P Q a b => by
    let e : κ × Unit → Empty ⊕ κ × Unit := .inr
    have v : ∀ (w : Unit × (κ → ℂ)) P, ev (K := ℂ) w (rename e P) = ev (K := ℂ) w.2 P := fun w P => eval_rename e _ P
    rw [← v, ← v, ← v, ← v]
    exact u _ _ (rename_preserves_coeff_bound l Sum.inr_injective a) (rename_preserves_coeff_bound l Sum.inr_injective b)

theorem cast_vec_int_to_rat : hilbert_irreducibility_condition := fun κ _ R b c => ⟨fun η 𝓔 a h _ x _ x' e u P p s s0 => by
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := modify_omega b c (property_z_monotone_in_R a) (h P p)
  have l : 1 ≤ A 9 R := gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide)
  replace q_bracket_bound : analytic_path_structure (A 9 R) Q := mv_poly_pred_monotone q_bracket_bound (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))
  refine (pm_identity _).symm.trans ((row_update_single Q x').2 (fun n k => (injectivity_outside_I l e ⟨(homogeneousComponent_isHomogeneous n Q).totalDegree_le.trans
    (k.trans q_bracket_bound.1), fun m => ?_⟩).1 ((row_update_single Q x).1 (fun s s0 => (pm_identity _).trans (u P p s s0)) n k)) s s0)
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [q_bracket_bound.2 m, tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds l], fun S d => by
  have id := ((K.holds_free_lattice_evaluation.witt_ideal Unit κ R _ () b (Nat.zero_le _) c (snd (le_trans (by decide) b) d)).2 _ (Or.inl rfl)).2 (·.elim)
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := K.holds_free_lattice_evaluation.pair_action_identity (A 9 R) {z | vanishing_ideal_cone_geometry (A 9 R) z} (gl_scaling_invariance.tower_one_lower_bound b) fun _ h => h
  have e : A 1 (A 9 R) ≤ A 10 R := gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le
  choose H h1 h2 using fun g : {f ∈ vanishingIdeal ℂ {x | S x} | analytic_path_structure (A 9 R) f} => fin_n_vector K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality a3 (R := A 20 R)
    (gl_scaling_invariance.up (gl_scaling_invariance.ad b e (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)))) (gl_scaling_invariance.up (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.A_factorial_bound b e) (gl_scaling_invariance.up e))) g.2.2
  refine ⟨ζ, frame_e_is_root_of_cubic (elem_pred_monotone a1 (gl_scaling_invariance.up e)), Set.range H, Set.forall_mem_range.2 h1, fun x => ?_⟩
  simp only [Set.forall_mem_range, h2]
  exact ⟨fun h f z => (id.le.trans (Ideal.span_le.2 fun g m => h ⟨g, m⟩) : _ ≤ RingHom.ker (eval x)) z, fun h g => h g g.2.1⟩⟩
end diophantine_approximation_bounds_7.Q.hilbert_irreducibility_polynomial_lift
