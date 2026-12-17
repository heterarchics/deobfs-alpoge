import Proofs.valuation_integrality_conditions
import Proofs.algebraic_eval_separation
import Proofs.invariant_set_trichotomy

set_option autoImplicit false
set_option linter.deprecated false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.M.aeval_integral_valuation
open MvPolynomial Matrix K K.P tower_exp_and_integral_bounds almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.existence_large_set
open scoped almost_complex_lattice_automorphic.arithmetic_galois_representation_data.e_base_sequence
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {ξ : T.X} {F : ℕ → ℕ}
theorem eigenvalue_int_matrix_iff_charpoly_aeval (x : T.X) (P : MvPolynomial m.κ algebraic_closure_Q_in_C) : aeval (variable_radius_two m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ _).symm
theorem spec (h : field_data ξ) (w) (u : w ∈ Set.range (variable_radius_two m)) (P : MvPolynomial m.κ algebraic_closure_Q_in_C) (z : aeval (variable_radius_two m ξ) P = 0) : aeval w P = 0 := by
  obtain ⟨x, rfl⟩ := u
  rw [eigenvalue_int_matrix_iff_charpoly_aeval, (map_eq_zero_iff _ h).1 ((eigenvalue_int_matrix_iff_charpoly_aeval ξ P).symm.trans z), map_zero]
theorem aeval_z_is_integral (m : T.main_structure_graded_algebra_evaluation_complex) : (aeval (R := algebraic_closure_Q_in_C) m.z).toRingHom.IsIntegral := fun a => by
  obtain ⟨P, p, q, r⟩ := m.exists_nonindep_polynomial a
  obtain ⟨Q, rfl, -, k⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts
    (f := (aeval (R := algebraic_closure_Q_in_C) m.z).toRingHom) P).2 fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
  exact ⟨Q, k, (Polynomial.eval_map _ _).symm.trans q⟩
variable (g : fast_growing_structure F)
include g
theorem val (id : lie_ideal_nerette_bound) : main_axiom_system (iterate_99 F) := fun T m R h ξ x f d gen fx n r => by
  let s := sc_from_growth g h.1
  have : sc_reaches_class s (Fintype.card m.κ) 1 := ⟨h.2.1.trans (s.up (i := 0))⟩
  have lc := unit_avoidance_subset (s := s) (τ := Unit) (c := fun _ => T.ev ξ f / T.ev ξ d) g id (count_in_set s _ _) (count_in_set s _ _) (approx_relation_monotone_approximation_and_algebraic_transfer h.2.2.2.2.2 (s.up (i := 0))) ⟨ξ, rfl⟩ (spec gen)
    fun _ => (r ()).imp fun _ q => ⟨mv_poly_height_bound_mono q.1 (s.up (i := 0)), q.2⟩
  have n' : T.ev ξ d ≠ 0 := fun z => n (by rw [(map_eq_zero_iff _ gen).1 z, map_zero])
  have := fun Q : {Q // analytic_path_structure (s.tower_10_pow_100 12) Q ∧ eval (Sum.elim (variable_radius_two m ξ) fun _ : Unit => T.ev ξ f / T.ev ξ d) Q = 0} => (transcendental_witness.of_exists_and_bound (s := s) (degree_bound_implies_algebraicity Q.2.1)).comp
  refine leaf_2 (s := s) g (fun w => ∀ Q : {Q // analytic_path_structure (s.tower_10_pow_100 12) Q ∧ eval (Sum.elim (variable_radius_two m ξ) fun _ : Unit => T.ev ξ f / T.ev ξ d) Q = 0},
    eval (Sum.elim w.1 fun _ => w.2) Q.1 = 0) 99 (fun ⟨_, a, z⟩ => ?_) (Set.Finite.countable ?_)
  · obtain ⟨Q, rfl⟩ := lift a
    obtain ⟨u, N, e⟩ := uniform_ratio_holds (L := ℂ) m.z f d Q
    refine (eval_map _ _ _).trans ((e _ n).trans ?_)
    rw [(map_eq_zero_iff _ gen).1 ((div_eq_zero_iff.1 ((e _ n').symm.trans ((eval_map _ _ _).symm.trans z))).resolve_right
      (pow_ne_zero _ n')), map_zero, zero_div]
  obtain ⟨p, p1, p2⟩ := aeval_z_is_integral m f
  obtain ⟨H, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 fx)
  have e : ∀ (x : T.X) (y : ℂ), aeval (Sum.elim (variable_radius_two m x) fun _ : Unit => y) (p.eval₂ (rename .inl).toRingHom (rename .inl H * X (.inr ()))) =
      p.eval₂ ((T.ev x).toRingHom.comp (aeval m.z).toRingHom) (T.ev x (aeval m.z H) * y) := fun x y =>
    (Polynomial.hom_eval₂ _ _ (aeval (R := algebraic_closure_Q_in_C) (Sum.elim (variable_radius_two m x) fun _ : Unit => y)).toRingHom _).trans (congrArg₂ (p.eval₂ · ·)
      (RingHom.ext fun P => (aeval_rename _ _ _).trans (eigenvalue_int_matrix_iff_charpoly_aeval x P))
      ((map_mul _ _ _).trans (congrArg₂ _ ((aeval_rename _ _ _).trans (eigenvalue_int_matrix_iff_charpoly_aeval x H)) (aeval_X _ _))))
  have z := lc _ ((e ξ _).trans ((congrArg (p.eval₂ _) (mul_div_cancel₀ (T.ev ξ f) n')).trans
    ((Polynomial.hom_eval₂ _ _ (T.ev ξ).toRingHom f).symm.trans (by rw [p2, map_zero]))))
  exact ((Polynomial.finite_setOf_isRoot (p1.map _).ne_zero).preimage (mul_right_injective₀ n).injOn).subset fun y u =>
    (Polynomial.eval_map _ _).trans ((e x y).symm.trans ((eval_map _ _ _).symm.trans ((Ideal.span_le (I := RingHom.ker
      (eval (Sum.elim (variable_radius_two m x) fun _ => y)))).2 (fun Q v => u ⟨Q, v⟩) z)))
omit g in
theorem is_algebraic_adjoin {x I τ} (n : T.ev x (m.z (I 0) * m.J I) ≠ 0) (t : tau_condition m x I τ) (f : T.R) :
    IsAlgebraic (Algebra.adjoin algebraic_closure_Q_in_C (Set.range (m.z ∘ I))) f := by
  obtain ⟨-, -, -, -, k⟩ := e_base_sequence.p_adic_lift_bound m I fun z => n (by rw [z, map_zero])
  refine secondary_result T.ι local_inclusion_map_is_injective_graded_algebra_evaluation_complex (algebraicIndependent_iff.2 fun P z => map_injective _ (algebraMap algebraic_closure_Q_in_C ℂ).injective
    (MvPolynomial.funext fun w => ?_)) fun D d z => ?_
  · have : ((coeToMvPowerSeries.algHom ℂ).restrictScalars algebraic_closure_Q_in_C).comp (aeval fun b => C (variable_radius_two m x (I b)) + X b) = τ.comp (aeval (m.z ∘ I)) :=
      MvPolynomial.algHom_ext fun b => by simp [t.2, variable_radius_two]
    have := congrArg ((aeval fun b => w b - variable_radius_two m x (I b)).restrictScalars algebraic_closure_Q_in_C) 
      (show aeval (fun b => C (variable_radius_two m x (I b)) + X b) P = 0 by simpa [z] using AlgHom.congr_fun this P)
    rw [comp_aeval_apply] at this
    simpa [aeval_def] using this
  · have d' : is_derivation_subring_filter_adjoin T.ι (D ∘ T.ι) := ⟨fun a b => (congrArg D (map_add _ a b)).trans (d.1 _ _), fun a b => (congrArg D (map_mul _ a b)).trans (d.2 _ _)⟩
    obtain ⟨ψ, e⟩ := d'.hom
    exact d'.integrality_transfer_through_injective_map (A := m.A ⊤ ⊤) local_inclusion_map_is_injective_graded_algebra_evaluation_complex (fun a => (e _).2.symm.trans (congrArg TrivSqZeroExt.snd (m.infl_bound_via_A
      (S := ψ.eqLocus ((TrivSqZeroExt.inlHom _ _).comp T.ι)) (fun c _ => TrivSqZeroExt.ext (e _).1 ((e _).2.trans (e_base_sequence.derivation_kills_algebra_map d c)))
      (fun i => TrivSqZeroExt.ext (e _).1 ((e _).2.trans (k D d z i))) a.2))) (m.all_elements_integral f).isAlgebraic
theorem epsilon_difference_divisibility (partial_in_weierstrass : h_prime_avoidance_finite_basis F) (matrix_eq_entrywise : main_conclusion_algebraic_characterization F) (property_from_element : evaluation_range_property F) : analytic_function_polynomial_vanishing (iterate_99 F) := fun T m R h x I τ f b xs n t sf => by
  classical
  let s := sc_from_growth g h.1
  have : sc_reaches_class s (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have : sc_reaches_class s T.n 0 := ⟨h.2.2.2.1⟩
  have := alternating_form (s := s) g
  obtain ⟨ξ, gen⟩ := (partial_in_weierstrass T m R h).2.1
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) (R := s.tower_10_pow_100 1) (property_from_element T m R h Unit (fun _ => f) (count_in_set s _ 0) fun _ => sf)).comp
  obtain ⟨P, p1, p2, y, two_pow_le_ack_three⟩ := leaf_2 (s := s) g (fun w : (Fin (T.n + 1) → ℂ) × ℂ => ∃ v : m.κ → ℂ,
    (v, fun _ : Unit => w.2) ∈ Set.range (fun x => (variable_radius_two m x, fun _ : Unit => T.ev x f)) ∧ v ∘ I = w.1) 20 ⟨_, ⟨ξ, rfl⟩, rfl⟩
    ((box_sum_over_finite_set (is_algebraic_adjoin n t f) gen).countable.mono (by
      rintro y ⟨v, ⟨x, e⟩, u⟩
      obtain rfl : variable_radius_two m x = v := congrArg Prod.fst e
      exact ⟨T.ev x, fun a v => AlgHom.eqOn_adjoin_iff.2 (by rintro _ ⟨i, rfl⟩; exact congrFun u i) v, congrFun (congrArg Prod.snd e) ()⟩)) (by decide) ()
  refine cons_vector (s := s) g (count_in_set s _ _) (y := variable_radius_two m x ∘ I) (fun i => denominator_monotone (xs (I i.1, ())) (s.up (i := 0))) (t.1 f ▸ algebraic_transitivity_step (s := s) (j := 1) g
    (fun i => denominator_monotone (xs i) (s.up (i := 0))) (((matrix_eq_entrywise T m R h f).2 sf).1 x)) p1 two_pow_le_ack_three ?_ (b, ())
  obtain ⟨P, rfl⟩ := lift p1
  have : aeval (Sum.elim (fun i => m.z (I i.1)) fun _ => f) P = 0 := (map_eq_zero_iff _ gen).1 ((comp_aeval_apply _ _ _).trans
    ((congrArg (aeval · P) (funext (by rintro (_ | _) <;> rfl))).trans ((eval_map _ _ _).symm.trans p2)))
  rw [aeval_map_algebraMap, ← map_zero τ, ← this, comp_aeval_apply]
  exact congrArg (aeval · P) (funext (Sum.rec (fun i => (t.2 _).symm) fun _ => rfl))
theorem shift_deriv (id : lie_ideal_nerette_bound) (scaling_factor_existence : closure_under_transitivity F) : ring_homomorphism_transfer (iterate_99 F) := fun T m R h ξ e t t' gen he r => by
  classical
  let s := sc_from_growth g h.1
  by_cases d0 : (of fun a b => T.d a (t b)).det = 0
  · unfold structure_equiv_lift.atom_2
    rw [d0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, div_zero, map_zero]
    exact fun _ => ⟨X (.inr ()), variable_satisfies (iterate_R_ge_two (s.f_preserves_bound 99)) _, eval_X _, 1, (eval_X _).trans_ne one_ne_zero⟩
  have : sc_reaches_class s (Fintype.card m.κ) 1 := ⟨h.2.1.trans (s.up (i := 0))⟩
  have : sc_reaches_class s T.n 0 := ⟨h.2.2.2.1⟩
  have : sc_reaches_class s T.k 0 := ⟨h.2.2.2.2.1⟩
  have := alternating_form (s := s) g
  let E : T.Ω →ₐ[algebraic_closure_Q_in_C] ℂ := ⟨e, fun c => (he _).trans ((T.ev ξ).commutes c)⟩
  let c : m.κ ⊕ Fin T.n ⊕ Fin T.n → T.Ω := Sum.elim (T.ι ∘ m.z) (T.φ ∘ Sum.elim t t')
  have r' : ∀ j, triangular_group_structure ℂ (s.tower_10_pow_100 j) (variable_radius_two m ξ) fun l => e (c (.inr l)) := fun j => by
    rintro ⟨b | b, -⟩
    exacts [(r (b, .inl ())).imp fun _ q => ⟨mv_poly_height_bound_mono q.1 (s.up (i := 0)), q.2⟩, (r (b, .inr ())).imp fun _ q => ⟨mv_poly_height_bound_mono q.1 (s.up (i := 0)), q.2⟩]
  have e_map_i_idempotent : ∀ P : MvPolynomial _ algebraic_closure_Q_in_C, eval (Sum.elim (variable_radius_two m ξ) fun l => e (c (.inr l))) (map (algebraMap algebraic_closure_Q_in_C ℂ) P) = E (aeval c P) := fun P =>
    (eval_map _ _ _).trans ((congrArg (aeval · P) (funext (Sum.rec (fun i => (he _).symm) fun _ => rfl))).trans
      (comp_aeval_apply _ E P).symm)
  have lc := unit_avoidance_subset (s := s) g id (count_in_set s _ _) (count_in_set s _ _) (approx_relation_monotone_approximation_and_algebraic_transfer h.2.2.2.2.2 (s.up (i := 0))) ⟨ξ, rfl⟩ (spec gen) (r' 1)
  generalize hN : (of fun a b => T.d a (t b)) = N at d0
  have ex : ∀ a, ∃ D, is_derivation_subring_filter_adjoin (RingHom.id _) D ∧ ∀ y, D (T.φ y) = T.φ (N⁻¹ a ⬝ᵥ fun l => T.d l y) := fun a => by
    obtain ⟨ψ, p⟩ := is_derivation_subring_filter_adjoin.hom (i := T.φ) (δ := fun y => T.φ (N⁻¹ a ⬝ᵥ fun l => T.d l y))
      ⟨fun u v => by simp [dotProduct, mul_add, Finset.sum_add_distrib], fun u v => by
        simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]⟩
    exact (ring_hom_extension_integral T.φ.injective ψ fun y => (p y).1).imp fun D q => ⟨q.1, fun y => (q.2 y).trans (p y).2⟩
  choose D d1 d2 using ex
  have := fun (Q : {Q // analytic_path_structure (s.tower_10_pow_100 12) Q ∧ eval (Sum.elim (variable_radius_two m ξ) fun l => e (c (.inr l))) Q = 0}) l =>
    (transcendental_witness.of_exists_and_bound (s := s) (degree_bound_implies_algebraicity (derivative_coefficient_valuation_bound Q.2.1 l))).comp
  have mk_indexed_function : ∀ a (Q : {Q // analytic_path_structure (s.tower_10_pow_100 12) Q ∧ eval (Sum.elim (variable_radius_two m ξ) fun l => e (c (.inr l))) Q = 0}),
      ∑ l, e (D a (c l)) * eval (Sum.elim (variable_radius_two m ξ) fun l => e (c (.inr l))) (pderiv l Q.1) = 0 := fun a ⟨_, u, z⟩ => by
    obtain ⟨Q, rfl⟩ := lift u
    have := congrArg e (error_bound_for_injective_evaluation (d1 a) (e_base_sequence.derivation_kills_algebra_map (d1 a)) c Q)
    rw [(map_eq_zero E).1 ((e_map_i_idempotent Q).symm.trans z), (d1 a).integrable_zero_2, map_zero, map_sum] at this
    exact (Finset.sum_congr rfl fun l _ => by rw [pderiv_map, e_map_i_idempotent, map_mul]; rfl).trans this.symm
  have t1 : ∀ a b, e (D a (c (.inr (.inl b)))) = (1 : Matrix _ _ ℂ) a b := fun a b => by
    have := congrFun₂ (nonsing_inv_mul N (Ne.isUnit d0)) a b
    rw [show c (.inr (.inl b)) = T.φ (t b) from rfl, d2, show (N⁻¹ a ⬝ᵥ fun l => T.d l (t b)) = (N⁻¹ * N) a b by rw [← hN]; rfl, this]
    simp [one_apply, apply_ite]
  refine scaling_factor_existence _ _ (s.tower_10_pow_100 98) (s.f_preserves_bound _) (count_in_set s _ _) (count_in_set s _ _) _ _ _ (r' 98) (leaf_2 (s := s) g
    (fun w : ((m.κ → ℂ) × (Fin T.n ⊕ Fin T.n → ℂ)) × ℂ => ∃ V : Fin T.n → m.κ ⊕ Fin T.n ⊕ Fin T.n → ℂ,
      (∀ a (Q : {Q // analytic_path_structure (s.tower_10_pow_100 12) Q ∧ eval (Sum.elim (variable_radius_two m ξ) fun l => e (c (.inr l))) Q = 0}),
        ∑ l, V a l * eval (Sum.elim w.1.1 w.1.2) (pderiv l Q.1) = 0) ∧ (∀ a b, V a (.inr (.inl b)) = (1 : Matrix _ _ ℂ) a b) ∧
      w.2 = (of fun a b => V a (.inr (.inr b))).det ^ T.k) 98 ⟨fun a l => e (D a (c l)), mk_indexed_function, t1, ?_⟩
    ((Set.countable_singleton ((of fun a b => e (D a (c (.inr (.inr b))))).det ^ T.k)).mono ?_))
  · rw [structure_equiv_lift.atom_2, structure_equiv_lift.atom_2, hN, mul_div_mul_left _ _ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 T.nu_nonzero_parabolic.1), ← map_div₀, mul_div_mul_left _ _ T.h.ne_zero,
      ← div_pow, div_eq_inv_mul, ← Ring.inverse_eq_inv, ← det_nonsing_inv, ← det_mul, map_pow, map_pow, RingHom.map_det, RingHom.map_det]
    exact congrArg (·.det ^ _) (Matrix.ext fun a b => congrArg e (d2 a (t' b)).symm)
  · rintro _ ⟨V, v1, v2, rfl⟩
    refine congrArg (·.det ^ _) (Matrix.ext fun a b => sub_eq_zero.1 (submodule_closed_under_A E c (fun l => V a l - e (D a (c l))) (fun P z => ?_) (.inr (.inr b))
      fun D' d k => e_base_sequence.map_complement (hN ▸ d0 :) d (fun b => k (.inr (.inl b)) (sub_eq_zero.2 ((v2 a b).trans (t1 a b).symm))) _))
    simp only [← e_map_i_idempotent, ← pderiv_map]
    have := lc P ((eval_map _ _ _).symm.trans ((e_map_i_idempotent P).trans (by rw [z, map_zero])))
    generalize map (algebraMap algebraic_closure_Q_in_C ℂ) P = Q at this
    refine And.right (a := eval (Sum.elim (variable_radius_two m ξ) fun l => e (c (.inr l))) Q = 0) ?_
    induction this using Submodule.span_induction with
    | mem Q u => exact ⟨u.2, by simp only [sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 ((v1 a ⟨Q, u⟩).trans (mk_indexed_function a ⟨Q, u⟩).symm)⟩
    | zero => simp
    | add _ _ _ _ p q => simp only [map_add, mul_add, Finset.sum_add_distrib, p.1, p.2, q.1, q.2, add_zero, and_self]
    | smul u _ _ p => simp only [smul_eq_mul, pderiv_mul, map_add, map_mul, p.1, mul_zero, zero_add, mul_left_comm _ (eval _ u),
        ← Finset.mul_sum, p.2, and_self]
theorem val_property_unconditional : main_axiom_system (iterate_99 F) := val g holds_free_lattice_evaluation.witt_ideal
theorem val_property_unconditional_extra (scaling_factor_existence : closure_under_transitivity F) : ring_homomorphism_transfer (iterate_99 F) := shift_deriv g holds_free_lattice_evaluation.witt_ideal scaling_factor_existence

end fast_growing_bounds_algebraic.M.aeval_integral_valuation
