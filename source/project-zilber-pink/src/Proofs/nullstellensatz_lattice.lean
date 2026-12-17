import Proofs.cyclotomic_height_bounds
import Proofs.derivation_sum_polynomial
import Proofs.orthogonality_polynomial_existence
import Proofs.invariant_set_trichotomy

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.subspace_data_structure
open Matrix MvPolynomial almost_complex_lattice_automorphic gl_scaling_invariance fast_growing_bounds_algebraic.K
variable {ι : Type} [Fintype ι] {f : MvPolynomial ι ℂ} {Z : (ι → ℂ) → Prop}

theorem gen {R : ℕ} (f_preserves_bound : growth_param_conditions R) (n : Fintype.card ι ≤ R) (h : complex_invariance R Z) (J : Ideal (MvPolynomial ι ℂ))
    (k : ∀ f, analytic_path_structure (A 10 R) f → (∀ p, Z p → eval p f = 0) → f ∈ J) (z : ∀ p, Z p → eval p f = 0) : f ∈ J := by
  have : sc_reaches_class (iterated_ack_right_bound f_preserves_bound) (Fintype.card ι) 0 := ⟨n⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound f_preserves_bound) h).comp
  have := ((holds_free_lattice_evaluation.witt_ideal Unit ι (A 1 R) (fun p => Z p.2) () (tower_one_lower_bound f_preserves_bound) (ackermann_bound_index_leq_A1 f_preserves_bound _) (base_three_property_automorphism_valuation_transfer n) (valuation_bound_implies_coverage f_preserves_bound)).2 _ (Set.mem_insert _ _)).2 nofun
  rw [A_composition_law_bounded_growth_height_transcendence] at this
  exact (this.le.trans (Ideal.span_le.2 fun f m => k f m.2 m.1)) z

theorem rel : definable_lattice_transfer := fun κ τ _ _ Z u R f_preserves_bound n h c ⟨P, p0, p1⟩ => by
  have : sc_reaches_class (iterated_ack_right_bound f_preserves_bound) (Fintype.card κ) 0 := ⟨le_of_add_le_left n⟩
  have : sc_reaches_class (iterated_ack_right_bound f_preserves_bound) (Fintype.card τ) 0 := ⟨le_of_add_le_right n⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound f_preserves_bound) h).comp
  by_contra k
  refine p0 (gen (Z := fun q => ∃ p, Z p ∧ p ∘ u = q) (tower_one_lower_bound f_preserves_bound) (base_three_property_automorphism_valuation_transfer (by omega)) (valuation_bound_implies_coverage f_preserves_bound) ⊥ (fun f a b => ?_) fun _ ⟨p, z, e⟩ => e ▸ p1 p z)
  rw [Ideal.mem_bot, ← sum_homogeneousComponent f]
  refine Finset.sum_eq_zero fun e m => by_contra fun q => k ⟨e, up ((Nat.le_of_lt_succ (Finset.mem_range.1 m)).trans
    (a.1.trans_eq A_composition_law_bounded_growth_height_transcendence)), _, q, homogeneousComponent_isHomogeneous _ _, fun p z => ?_⟩
  exact swap_sum_components (fun s n => b _ ⟨_, c p z s n, rfl⟩) e

theorem l2_distance_squared : degree_reduction_with_derivation := fun Ω _ _ N normalized_valuation_ratio_diophantine_approximation_and_valuation _ ι _ G b Z R j P Q f_preserves_bound n h c hG d al a0 hP p => by
  classical
  have pj : ∀ {P Q}, derivation_multiplication_rule normalized_valuation_ratio_diophantine_approximation_and_valuation G b P Q ↔ eval (fun t => normalized_valuation_ratio_diophantine_approximation_and_valuation.ev (G t)) P = 1 ∧
      ∀ t a, aeval G P * cons_vector_def normalized_valuation_ratio_diophantine_approximation_and_valuation a (G t) = ∑ r, aeval G (Q t r) * cons_vector_def normalized_valuation_ratio_diophantine_approximation_and_valuation a (G (b r)) := fun {P Q} => and_congr
    (Eq.congr_left (DFunLike.congr_fun (comp_aeval G normalized_valuation_ratio_diophantine_approximation_and_valuation.ev) P)) (forall_congr' fun t =>
      ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun a => h a.succ⟩⟩)
  obtain ⟨p0, p1⟩ := pj.1 p
  have B := tower_one_lower_bound (j := 10) f_preserves_bound
  obtain ⟨P', Q', u, x0, x1⟩ := witt_trunc_lift (𝓕 := {f : MvPolynomial ι ℂ // analytic_path_structure (A 10 R) f ∧ ∀ p, Z p → eval p f = 0}) (φ := fun f t => pderiv t f.1)
    (b := b) (j := j) (tower_one_lower_bound (j := 1) B) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (by omega))) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (by omega))) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer (by omega))) (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer h (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer le_rfl)))
    (fun t => monotone_nat_index (a0 t) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer le_rfl))) (fun f t => tower_exp_and_integral_bounds.mv_poly_height_bound_mono (arithmetical_definability.derivative_coefficient_valuation_bound f.2.1 (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two B) t) (((iterated_ack_right_bound B).approx_star 0 4).trans (iterated_ack_right_bound_bounded_by_A1 B 1)))
    ⟨hP.1.totalDegree_le, fun t r => (hP.2 t r).totalDegree_le⟩ ⟨p0, fun p z => (encode_triple_forward normalized_valuation_ratio_diophantine_approximation_and_valuation c hG d hP p1 p z).imp_left fun k f => k _ f.2.2⟩
  rw [A_composition_law_bounded_growth_height_transcendence, A_composition_law_bounded_growth_height_transcendence] at u
  exact ⟨P', Q', ⟨tower_exp_and_integral_bounds.mv_poly_height_bound_mono u.1 (A_monotone_lie_algebra_determinant_bounds (by decide)), fun t r => tower_exp_and_integral_bounds.mv_poly_height_bound_mono (u.2 t r) (A_monotone_lie_algebra_determinant_bounds (by decide))⟩, pj.2 ⟨x0, fun t a =>
    decode_triple_to_pair normalized_valuation_ratio_diophantine_approximation_and_valuation c hG d (fun J k f => gen f_preserves_bound (by omega) h J k) (fun p z => (x1 p z).imp_left fun k f u w => k ⟨f, u, w⟩) t a (al t)⟩⟩
end fast_growing_bounds_algebraic.transcendence_flatness_framework.subspace_data_structure
