import Proofs.valuation_integrality_conditions
import Proofs.lie_algebra_eval_bounded_degree
import Proofs.matrix_coefficient_flatness
import Proofs.complex_ball_norm_bounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.M.homogeneous_poly_membership
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.K.R fast_growing_bounds_algebraic.K.P tower_exp_and_integral_bounds MvPolynomial Function
open arithmetic_galois_representation_data (structure_equiv_lift)
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {R n j : ℕ} {f : T.R} {F : ℕ → ℕ}
theorem witt_ideal : lie_ideal_nerette_bound := is_ad_invariant.witt_ideal holds_free_lattice_evaluation.is_K holds_free_lattice_evaluation.pair_action_identity holds_free_lattice_evaluation.bounded_field_operations_property_holds holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance holds_free_lattice_evaluation.main_K_tensor_ranking_instance
theorem bound_leq_target (g : fast_growing_structure F) (R j : ℕ) (h : j ≤ 891 := by omega) : A j R ≤ iterate_99 F R := infl_bound_via_A g (n := 99) h R
theorem aeval_commutes_with_eval_homogeneous_poly_membership (x : T.X) (P : MvPolynomial m.κ algebraic_closure_Q_in_C) : aeval (variable_radius_two m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply ..).symm
theorem approximation_level_monotone (h : multiplicative_submultiplicative m n f) (l : n ≤ R) : multiplicative_submultiplicative m R f := h.imp fun _ q => ⟨mv_poly_height_bound_mono q.1 l, q.2⟩
theorem property_monotone_homogeneous_poly_membership_3 (h : bounded_moment_condition m n f) (l : n ≤ R) : bounded_moment_condition m R f := h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => approximation_level_monotone (q.2.2.1 i) l, q.2.2.2⟩
theorem property_monotone_homogeneous_poly_membership_4 (h : galois_analytic_division_framework m n) (l : n ≤ R) : galois_analytic_division_framework m R :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, approx_relation_monotone_approximation_and_algebraic_transfer h.2.2.2.2.2 l⟩
theorem property_at_A (h : galois_analytic_division_framework m R) (j : ℕ) : galois_analytic_division_framework m (A j R) := property_monotone_homogeneous_poly_membership_4 h (R_le_A_j_R j le_rfl)
theorem membership_iff_aeval : f ∈ T.span_implies m.Γ ↔ ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, aeval m.z P = f := by rw [m.full, Algebra.adjoin_range_eq_range_aeval]; rfl
theorem p_lifts_to_ring {Q : Polynomial T.R} {p : MvPolynomial m.κ algebraic_closure_Q_in_C → Prop} (h : ∀ i, ∃ P, p P ∧ Q.coeff i = aeval m.z P) (z : p 0) :
    ∃ q : Polynomial (MvPolynomial m.κ algebraic_closure_Q_in_C), q.natDegree ≤ Q.natDegree ∧ (∀ i, p (q.coeff i)) ∧ q.map (aeval m.z : _ →ₐ[algebraic_closure_Q_in_C] T.R).toRingHom = Q := by
  choose P a e using h
  have : ∀ i, (∑ i ∈ Q.support, Polynomial.monomial i (P i)).coeff i = if i ∈ Q.support then P i else 0 := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨_, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (this i).trans (if_neg fun o => (Polynomial.le_natDegree_of_mem_supp i o).not_gt l),
    fun i => ?_, Polynomial.ext fun i => ?_⟩
  · rw [this]; split_ifs; exacts [a i, z]
  · rw [Polynomial.coeff_map, this]; split_ifs with o; exacts [(e i).symm, (map_zero _).trans (Polynomial.notMem_support_iff.1 o).symm]
theorem frame_at_zero_iff {σ : Type} (h : 1 ≤ n) : analytic_path_structure n (0 : MvPolynomial σ algebraic_closure_Q_in_C) := C_0 (σ := σ) (R := algebraic_closure_Q_in_C) ▸ constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds h)
theorem algebra_map_preserves_degree_homogeneous_poly_membership {L : Type} [CommRing L] [Nontrivial L] [Algebra algebraic_closure_Q_in_C L] (h : bounded_moment_condition m n f) (ψ : T.R →ₐ[algebraic_closure_Q_in_C] L) : lie_algebra_data n (ψ ∘ m.z) (ψ f) := by
  obtain ⟨Q, a, d, c, e⟩ := h
  obtain ⟨q, d', c', rfl⟩ := p_lifts_to_ring c (frame_at_zero_iff ((c 0).elim fun _ u => predicate_implies_R_at_least_one (u.1.2 0)))
  exact ⟨q, d'.trans d, c', ((eval_map_commute_homomorphism ..).1 f).trans ((congrArg ψ ((Polynomial.eval₂_eq_eval_map _).trans e)).trans (map_zero ψ)),
    (eval_map_commute_homomorphism ..).2.trans_ne (a.map _).ne_zero⟩
theorem existence_of_k_zero (m : T.main_structure_graded_algebra_evaluation_complex) : ∃ ξ : T.X, field_data ξ := by
  have : Algebra.FiniteType algebraic_closure_Q_in_C (aeval m.z : _ →ₐ[algebraic_closure_Q_in_C] T.R).range := .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  obtain ⟨φ, i⟩ := finite_type_embedding_into_complex (k := algebraic_closure_Q_in_C) (B := (aeval m.z : _ →ₐ[algebraic_closure_Q_in_C] T.R).range)
  obtain ⟨w, e⟩ : ∃ w : m.κ → ℂ, ∀ P : MvPolynomial m.κ algebraic_closure_Q_in_C, aeval w P = 0 ↔ aeval m.z P = 0 := ⟨_, fun P => by
    rw [← aeval_unique (φ.comp (aeval m.z).rangeRestrict)]; exact (map_eq_zero_iff φ i).trans Subtype.ext_iff⟩
  obtain ⟨x, -⟩ := not_forall.1 (mt injective_eventually T.nu_nonzero_parabolic.1)
  obtain ⟨c, u, v⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1
  obtain ⟨ξ, rfl⟩ := (m.special_mu_set w).2 ⟨⟨c, u, fun l y o => v l y (by
    have := (e (X l)).1 (by rwa [aeval_X]); rw [aeval_X] at this; rw [this, map_zero])⟩, fun P => (e P).2⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => ?_⟩
  obtain ⟨Q, a, b, c⟩ := m.exists_nonindep_polynomial f
  obtain ⟨q, -, -, rfl⟩ := p_lifts_to_ring (p := fun _ => True) (fun i => (membership_iff_aeval.1 (c i).1).imp fun _ y => ⟨trivial, y.symm⟩) trivial
  simpa using brumerkraemer_bound (T.ev ξ) (θ := fun _ : Unit => f) (fun P => (e P).1) (fun _ => ⟨q, (Polynomial.eval₂_eq_eval_map _).trans b,
    (eval_map_commute_homomorphism ..).2.trans_ne (a.map _).ne_zero⟩) (X (.inr ())) (by simpa using z)
theorem homogeneous_aeval_degree {P : MvPolynomial m.κ algebraic_closure_Q_in_C} (h : P.IsHomogeneous j) : T.cyclic_vector_property_cartan_subalgebra_spectral j (aeval m.z P) := fun s x => by
  simp only [← aeval_commutes_with_eval_homogeneous_poly_membership, show variable_radius_two m (s • x) = s.1 • variable_radius_two m x from funext fun i => (m.integer_matrix_one i s x).trans (by rw [pow_one]; rfl)]
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d y => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 y), Finsupp.weight_eq_sum,
    Pi.one_apply, mul_one, mul_left_comm]
theorem coeff_of_homogeneous_component (P : MvPolynomial m.κ algebraic_closure_Q_in_C) (j : ℕ) : (T.indicator_nnreal_module_map_teichmuller (aeval m.z P)).coeff j = aeval m.z (homogeneousComponent j P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, graded_map_of_graded_component (homogeneous_aeval_degree (homogeneousComponent_isHomogeneous _ P)), Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with o
  exacts [rfl, by rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]]
theorem cone_measure_le_p (h : lie_algebra_data n m.z f) : (T.indicator_nnreal_module_map_teichmuller f).natDegree ≤ n := by
  obtain ⟨p, -, c, e, o⟩ := (injective_hom_iff (ψ := T.indicator_nnreal_module_map_teichmuller) (LeftInverse.injective graded_map_eval_one)).2 h
  refine polynomial_composition_degree_bound o (fun i => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun l y => ?_) ((Polynomial.eval₂_eq_eval_map _).symm.trans e)
  rw [Polynomial.coeff_map, show (aeval (T.indicator_nnreal_module_map_teichmuller ∘ m.z) : _ →ₐ[algebraic_closure_Q_in_C] _).toRingHom (p.coeff i) = _ from (comp_aeval_apply ..).symm, coeff_of_homogeneous_component,
    homogeneousComponent_eq_zero _ _ ((c i).1.trans_lt y), map_zero]
theorem implies_membership_homogeneous_poly_membership (h : multiplicative_submultiplicative m R f) : Ab R fun _ V => f ∈ m.A V ⊤ := fun p a b V v => by
  obtain ⟨P, s, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (m.coeq_mem_span ((holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality R _ (algebraic_element_preserved_forward (algebraMap algebraic_closure_Q_in_C ℂ) (s.2 d))).2.2.2.2.2.1 p a b V v))
    (prod_mem fun i _ => pow_mem (m.z_in_A_V_K V i) _)
theorem algebraic_element_in_kernel (h : bounded_moment_condition m R f) : Ab R fun _ V => f ∈ m.B V ⊥ := fun p a b V v => let ⟨_, q, _, c, e⟩ := h
  m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g y => by rw [Subgroup.mem_bot.1 y, map_one]; rfl, cell_lifting_data.T.monic_root_in_subring_is_integral _ q (fun i => implies_membership_homogeneous_poly_membership (c i) p a b V v) e⟩
theorem exists_root_at_places (h : lie_algebra_data n m.z f) : ∃ s : Finset T.R, f ∈ s ∧ s.card ≤ n ∧ (∀ r ∈ s, lie_algebra_data n m.z r) ∧ ∀ g ∈ m.Γ, ∀ r, T.ρ g r ∈ s ↔ r ∈ s := by
  classical
  obtain ⟨p, d, c, e, o⟩ := h
  have u : ∀ r, r ∈ (p.map (aeval m.z : _ →ₐ[algebraic_closure_Q_in_C] T.R).toRingHom).roots.toFinset ↔ p.eval₂ (aeval m.z : _ →ₐ[algebraic_closure_Q_in_C] T.R) r = 0 := fun r => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots o, Polynomial.eval₂_eq_eval_map]; rfl
  refine ⟨_, (u f).2 e, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans d)),
    fun r y => ⟨p, d, c, (u r).1 y, o⟩, fun g y r => ?_⟩
  have := (eval_map_commute_homomorphism (T.ρ g).toAlgHom m.z p).1 r
  rw [show (T.ρ g).toAlgHom ∘ m.z = m.z from funext fun i => m.z_in_gamma_invariant i g y] at this
  rw [u, u]
  exact (Eq.congr_left this).trans (map_eq_zero_iff _ (T.ρ g).injective)
theorem compatible_structure_canonical_family (h : lie_algebra_data n m.z f) : ∃ A, valuation_frobenius_approximation.OpSubgroupStructure m A ∧ f ∈ T.span_implies A ∧ A.relIndex m.Γ ∣ n.factorial := by
  classical
  obtain ⟨s, a, d, -, e⟩ := exists_root_at_places h
  let φ : m.Γ →* Equiv.Perm s := MonoidHom.toHomPerm ⟨⟨fun g r => ⟨T.ρ g r, (e g g.2 r).2 r.2⟩, funext fun r => Subtype.ext (by simp; rfl)⟩,
    fun g g' => funext fun r => Subtype.ext (rho_mul_graded_algebra_evaluation_complex ..)⟩
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective _
  obtain ⟨B, l, fx⟩ := m.congruence_subset fun r : s => r.1
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up B l.op).1 _ fun g y => ⟨⟨g, l.le y⟩, Equiv.ext fun r => Subtype.ext (fx r g y), rfl⟩,
    Subgroup.map_subtype_le _, k.symm ▸ φ.normal_ker⟩, ?_, ?_⟩
  · rintro _ ⟨g, y, rfl⟩
    exact congrArg Subtype.val (Equiv.congr_fun y ⟨f, a⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker]
    exact (Subgroup.card_subgroup_dvd_card _).trans (by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]; exact Nat.factorial_dvd_factorial d)
theorem elementary_symmetric_polynomial_bound {σ τ : Type} [Fintype σ] [Fintype τ] (b : growth_param_conditions R) (s : Fintype.card σ ≤ R) (t : Fintype.card τ ≤ R) {a : σ → ℂ} {c : τ → ℂ}
    (h : ∀ x, triangular_group_structure ℂ R a (c x)) (k : ℕ) : lie_algebra_data (A 18 R) a (∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -c x) := by
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨s⟩
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨t⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card (Finset τ)) 1 := ⟨Fintype.card_finset.trans_le (count_in_set (sc_from_ack_two b) _ 1)⟩
  exact eval_preserves (sc_step_preservation b (function_finite_dimensional_bound s) (function_finite_dimensional_bound t) (count_in_set (sc_from_ack_two b) _ 0) (f := fun w => ∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -w.2 x) (filter_add_step (sc_from_ack_two b) 8)
    fun x => h x.1 ()) ()
variable (h : galois_analytic_division_framework m R)
include h
section
variable {ι : Type} [Fintype ι] {u : ι → T.R} (c : Fintype.card ι ≤ R) (r : ∀ i, lie_algebra_data R m.z (u i))
include c r
theorem rel (P : MvPolynomial (m.κ ⊕ ι) algebraic_closure_Q_in_C) (z : aeval (Sum.elim m.z u) P = 0) :
    P ∈ Ideal.span {Q | analytic_path_structure (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} := by
  obtain ⟨ξ, g⟩ := existence_of_k_zero m
  have e : ∀ P : MvPolynomial _ algebraic_closure_Q_in_C, aeval (Sum.elim (variable_radius_two m ξ) (T.ev ξ ∘ u)) P = 0 ↔ aeval (Sum.elim m.z u) P = 0 := fun P => by
    rw [← map_eq_zero_iff _ g, comp_aeval_apply]; exact Eq.congr_left (congrArg (aeval · P) (Sum.comp_elim ..).symm)
  have := unit_avoidance_subset h.1 h.2.1 witt_ideal c h.2.2.2.2.2 (a := variable_radius_two m ξ) (c := T.ev ξ ∘ u) ⟨ξ, rfl⟩ (by
    rintro _ ⟨x, rfl⟩ P y; rw [aeval_commutes_with_eval_homogeneous_poly_membership, map_eq_zero_iff _ g] at y; rw [aeval_commutes_with_eval_homogeneous_poly_membership, y, map_zero]) (fun i => (injective_hom_iff g).2 (r i)) P ((e P).2 z)
  exact Ideal.span_mono (fun Q q => And.intro q.1 ((e Q).1 q.2)) this
theorem range_property : complex_invariance (A 25 R) (· ∈ Set.range fun x => (variable_radius_two m x, fun i => T.ev x (u i))) := by
  have b := h.1
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨h.2.1⟩
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨c⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) h.2.2.2.2.2).comp
  have := fun Q : {Q : MvPolynomial _ algebraic_closure_Q_in_C // analytic_path_structure (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} => (transcendental_witness.of_exists_and_bound (s := sc_from_ack_two b) (aeval_coeff_bounded_is_algebraic Q.2.1)).comp
  have : complex_invariance (A 25 R) fun w : (m.κ → ℂ) × (ι → ℂ) => w.1 ∈ Set.range (variable_radius_two m) ∧
    ∀ Q : {Q : MvPolynomial _ algebraic_closure_Q_in_C // analytic_path_structure (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0}, aeval (Sum.elim w.1 w.2) Q.1 = 0 := bounded_equivalence_monotone (sc_from_ack_two b) 25
  refine (congrArg _ (funext fun w => propext ⟨?_, fun ⟨⟨x, y⟩, v⟩ => ?_⟩)).mpr this
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, fun Q => (congrArg (aeval · Q.1) (Sum.comp_elim (T.ev x) ..).symm).trans ((comp_aeval_apply ..).symm.trans
      ((congrArg _ Q.2.2).trans (map_zero _)))⟩
  obtain ⟨B, l, fx⟩ := m.congruence_subset u
  obtain ⟨x', e⟩ := m.exists_shift_adjusting (aeval (Sum.elim m.z u)) (aeval (Sum.elim w.1 w.2)) l.op (fun P => (Algebra.adjoin_le (S := symplectic_structure B) (by
    rintro _ ⟨i | i, rfl⟩; exacts [fun g a => m.z_in_gamma_invariant i g (l.le a), fx i])) ((Algebra.adjoin_range_eq_range_aeval algebraic_closure_Q_in_C (Sum.elim m.z u)).ge ⟨P, rfl⟩))
      (fun P z => (Ideal.span_le (I := RingHom.ker (aeval (Sum.elim w.1 w.2) : _ →ₐ[algebraic_closure_Q_in_C] ℂ))).2 (fun Q q => v ⟨Q, q⟩) (rel h c r P z)) (X ∘ .inl)
      (fun k => aeval_X _ _) (by simpa using ((m.special_mu_set _).1 ⟨x, y.symm⟩).1)
  exact ⟨x', Prod.ext (funext fun i => by simpa [variable_radius_two] using (e (X (.inl i))).symm) (funext fun i => by simpa using (e (X (.inr i))).symm)⟩
end
theorem homogeneous_polynomial_representation_homogeneous_poly_membership (r : lie_algebra_data R m.z f) (a : f ∈ T.span_implies m.Γ) :
    ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, analytic_path_structure (A 46 R) P ∧ f = aeval m.z P ∧ ∀ j, T.cyclic_vector_property_cartan_subalgebra_spectral j f → P.IsHomogeneous j := by
  have b := h.1
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨h.2.1⟩
  obtain ⟨P, e⟩ := membership_iff_aeval.1 a
  have e1 : f = aeval m.z (∑ j ∈ (T.indicator_nnreal_module_map_teichmuller f).support, homogeneousComponent j P) := by
    refine (graded_map_eval_one f).symm.trans ?_
    rw [map_sum, Polynomial.eval_eq_sum]; simp only [one_pow, mul_one, ← coeff_of_homogeneous_component, e]; rfl
  have D := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) (range_property h (u := fun _ : Unit => f) (count_in_set (sc_from_ack_two b) _ 0) fun _ => r)).comp _
    (fun w : (m.κ → ℂ) × ℂ => (w.1, fun _ => w.2)) _ (h' := .mk' (h' := .iInf_mem_x))
  obtain ⟨Q, s, t, v⟩ := rep (A_j_is_valid_bound b 27) (R_le_A_j_R _ h.2.1) (bounded_equivalence_monotone (sc_from_ack_two b) 27 (h := D)) (P := map (algebraMap algebraic_closure_Q_in_C ℂ) _) (R_le_A_j_R _ ((Finset.sup_mono (support_map_subset ..)).trans
    ((totalDegree_finset_sum ..).trans (Finset.sup_le fun j y => (homogeneousComponent_isHomogeneous j P).totalDegree_le.trans
      ((Polynomial.le_natDegree_of_mem_supp j y).trans (cone_measure_le_p r)))))) fun w ⟨x, y⟩ => by
        rw [← (Prod.ext_iff.1 y).1, eval_map, ← aeval_def, aeval_commutes_with_eval_homogeneous_poly_membership, ← e1]; exact (congrFun (Prod.ext_iff.1 y).2 ()).symm
  refine ⟨Q, mv_poly_height_bound_mono s (localization_at_prime_derivation_existence_localization 19 27 R).le, ev_eq_implies_f_eq_f fun x => (v (_, _) ⟨x, rfl⟩).trans (aeval_commutes_with_eval_homogeneous_poly_membership ..), fun j d l y => IsHomogeneous.sum _ _ j (fun i o => ?_)
    (mem_support_iff.1 (support_map_subset _ _ (t (mem_support_iff.2 y))))⟩
  rw [graded_map_of_graded_component d] at o
  exact Finset.mem_singleton.1 (Polynomial.support_monomial' _ _ o) ▸ homogeneousComponent_isHomogeneous _ P
theorem algebraic_implies (r : lie_algebra_data R m.z f) : bounded_moment_condition m (A 75 R) f := by
  classical
  obtain ⟨s, a, d, q, e⟩ := exists_root_at_places r
  obtain ⟨ξ, g⟩ := existence_of_k_zero m
  replace d := (Fintype.card_coe s).trans_le d
  obtain ⟨Q, c⟩ : ∃ Q : Polynomial T.R, Q = ∏ x : s, (.X + .C (-x.1)) := ⟨_, rfl⟩
  have dg : Q.natDegree = Fintype.card s := by
    simp only [c, map_neg, ← sub_eq_add_neg]; exact Polynomial.natDegree_finset_prod_X_sub_C_eq_card ..
  have fx : ∀ γ ∈ m.Γ, Q.map (T.ρ γ : T.R →+* T.R) = Q := fun γ y => by
    rw [c, Polynomial.map_prod]
    exact Fintype.prod_equiv ((T.ρ γ).toEquiv.subtypeEquiv fun x => (e γ y x).symm) _ _ fun x => by simp
  refine ⟨Q, c ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _, dg.trans_le (R_le_A_j_R _ d),
    fun i => ?_, by rw [c, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨f, a⟩) (by simp)⟩
  obtain l | l := lt_or_ge (Fintype.card s) i
  · exact ⟨0, frame_at_zero_iff (iterate_R_ge_two (A_j_is_valid_bound h.1 75)), (Polynomial.coeff_eq_zero_of_natDegree_lt (dg.trans_lt l)).trans (map_zero _).symm⟩
  have k : lie_algebra_data (A 18 (A 11 R)) (T.ev ξ ∘ m.z) (T.ev ξ (Q.coeff i)) := by
    rw [c, Finset.prod_X_add_C_coeff _ _ l]
    simp only [map_sum, map_prod, map_neg]
    exact elementary_symmetric_polynomial_bound (A_j_is_valid_bound h.1 11) (R_le_A_j_R 11 h.2.1) (R_le_A_j_R 11 d) (c := fun x : s => T.ev ξ x) (fun x => bounded_algebraic_implies_algebraic h.1 h.2.1 ((injective_hom_iff g).2 (q _ x.2))) _
  rw [injective_hom_iff g, localization_at_prime_derivation_existence_localization] at k
  obtain ⟨P, u, v, -⟩ := homogeneous_polynomial_representation_homogeneous_poly_membership (property_at_A h _) k fun γ y => (Polynomial.coeff_map (T.ρ γ : T.R →+* T.R) i).symm.trans (by rw [fx γ y])
  rw [localization_at_prime_derivation_existence_localization] at u
  exact ⟨P, u, v⟩
omit h
variable (g : fast_growing_structure F)
include g
theorem compose_algebraic_relations : closure_under_transitivity (iterate_99 F) := fun _ _ _ _ R b p q _ _ _ u v => algebraic_degree_monotone_algebraic_closure_and_lie_algebra (K.R.compose_algebraic_relations b p q (count_in_set (sc_from_ack_two b) _ 0) u v) (bound_leq_target g R 18)
theorem filter_characterization_via_valuation : matrix_vector_solution_existence F := fun _ _ _ _ _ R _ b s t h p a l V v L k => K.R.filter_characterization_via_valuation b s holds_free_lattice_evaluation.flat t h p a (((ack_monotone_in_first_arg (j := 9)).trans (g.le R)).trans_lt l) V v L
  fun _ z => k (IntermediateField.subset_adjoin _ _ z)
theorem property_from_element : evaluation_range_property (iterate_99 F) := fun _ _ R h _ _ _ c r => approx_relation_monotone_approximation_and_algebraic_transfer (range_property h c fun i => algebra_map_preserves_degree_homogeneous_poly_membership (r i) (.id _ _)) (bound_leq_target g R 25)
theorem matrix_eq_entrywise : main_conclusion_algebraic_characterization (iterate_99 F) := fun _ _ R h _ => ⟨fun _ a r => property_monotone_homogeneous_poly_membership_3 (algebraic_implies h ((injective_hom_iff a).1 (eval_preserves r ()))) (bound_leq_target g R 75), fun s =>
  ⟨fun _ => algebraic_degree_monotone_algebraic_closure_and_lie_algebra (bounded_algebraic_implies_algebraic h.1 h.2.1 (algebra_map_preserves_degree_homogeneous_poly_membership s _)) (bound_leq_target g R 11), algebraic_element_in_kernel s, fun _ _ _ a => (homogeneous_polynomial_representation_homogeneous_poly_membership h (algebra_map_preserves_degree_homogeneous_poly_membership s (.id _ _)) a).imp fun _ u =>
    ⟨mv_poly_height_bound_mono u.1 (bound_leq_target g R 46), u.2.1⟩, compatible_structure_canonical_family (algebra_map_preserves_degree_homogeneous_poly_membership s (.id _ _))⟩⟩

end fast_growing_bounds_algebraic.M.homogeneous_poly_membership
