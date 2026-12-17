import Proofs.approximation_data_algebra
import Proofs.monotone_in_bound
import Proofs.polynomial_vanishing_approximation
import Proofs.integral_dependence_zero_locus
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic analytic_diophantine_approximation Filter Topology K

open Finsupp in
theorem main_result_91 {σ : Type} {b c R : ℕ} {ζ : ℂ}
    (q : ∀ z : ℂ, vanishing_ideal_cone_geometry b z → ∃ q : Polynomial ℚ, q.natDegree ≤ c ∧ (∀ i, vanishing_ideal_cone_geometry c (q.coeff i)) ∧ Polynomial.aeval ζ q = z)
    (l : c + b ≤ R) (l' : c.factorial * c ≤ R) {G : MvPolynomial σ ℂ} (h : analytic_path_structure b G) : is_algebraic_relation ![ζ] R ((c.factorial : ℂ) • G) := by
  choose Q q_bracket_bound pm_identity ev_negation_identity using fun m => q _ (h.2 m)
  choose w w_of_EE_identity w_of_WEx_identity using fun t : (σ →₀ ℕ) × ℕ => main_structure_graded_algebra_evaluation_complex.span_element_scaling holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality (pm_identity t.1 t.2)
  refine ⟨∑ t ∈ G.support ×ˢ Finset.range (c + 1), monomial (Finsupp.single (.inl 0) t.2 + mapDomain .inr t.1) (w t),
    main_structure_graded_algebra_evaluation_complex.sum_monomials_polynomial_vanishing_integer_approximation (fun t t' e => ?_) (fun t u => ?_) fun t => (w_of_EE_identity t).trans (Nat.cast_le.2 l'), ?_⟩
  · have n : ∀ m : σ →₀ ℕ, mapDomain Sum.inr m (.inl (0 : Fin 1)) = 0 := fun m => mapDomain_notin_range _ _ (by simp)
    have e2 : t.2 = t'.2 := by simpa [n] using DFunLike.congr_fun e (.inl 0)
    simp only [e2, add_right_inj] at e
    exact Prod.ext (mapDomain_injective Sum.inr_injective e) e2
  · rw [sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl, sum_mapDomain_index_inj Sum.inr_injective]
    exact (add_le_add (Finset.mem_range_succ_iff.1 (Finset.mem_product.1 u).2)
      ((le_totalDegree (Finset.mem_product.1 u).1).trans h.1)).trans l
  rw [map_sum, Finset.sum_product]
  refine ((congrArg _ G.as_sum).trans Finset.smul_sum).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [smul_monomial, ← ev_negation_identity m, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (q_bracket_bound m)), Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), prod_single_index (by exact pow_zero _),
    prod_mapDomain_index_inj Sum.inr_injective, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial σ ℂ), w_of_WEx_identity, monomial_eq,
    smul_eq_mul, Rat.smul_def, ← mul_assoc, C_mul, C_pow, mul_assoc]
  rfl
theorem bounded_complex_existence_statement : main_existence_statement_approximation_data_main := fun R B => by
  obtain ⟨-, -, ζ, z, -, -, q, -⟩ := holds_free_lattice_evaluation.pair_action_identity R {z | vanishing_ideal_cone_geometry R z} B fun _ h => h
  have k := fun r (P : MvPolynomial (Fin r) ℂ) => main_result_91 (G := P) q (gl_scaling_invariance.ad B le_rfl (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (R := A 2 R) (by
    obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (j := 1) B (by decide : 2 ≤ 65536))
    refine le_trans ?_ (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B le_rfl le_rfl)
    rw [e, pow_succ]
    refine Nat.mul_le_mul_right _ ?_
    clear e
    induction c with
    | zero => decide
    | succ c h => rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_left (by omega) _)))
  refine ⟨ζ, _, z, Nat.factorial_pos _, gl_scaling_invariance.A_factorial_bound B le_rfl, k, fun r S d p m p' e => d () p () p' (fun P Q u v => ?_) m⟩
  have f := fun {P} => main_structure_graded_algebra_evaluation_complex.rename_preserves_coeff_bound (K := ℂ) (P := P) (f := (Prod.fst : Fin r × Unit → _)) (le_trans (by decide) B) Prod.fst_injective
  have := e _ (approx_le_mono_zeta (approx_add_approximation_data_main (k r _ (f u)) (k r _ (f v))) (gl_scaling_invariance.ad B le_rfl le_rfl))
  simp only [map_sub, smul_eval, eval_rename, sub_eq_zero, mul_right_inj' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _) : (_ : ℂ) ≠ 0)] at this
  exact this

theorem for_all_F_S (F S) : valuation_implication F S := fun g nm D M R sd l b lb y ⟨cm, ay⟩ => by
  replace sd := diophantine_approximation_and_covering.monotone_in_rank_bound sd lb
  replace l : OpSubgroupStructure M b := ⟨l.1, l.2.1, l.2.2.trans lb⟩
  have z : map_to_real_x (0 : sq_matrix D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.to_onnf_abbrev D D 0 y M M b sd sd l l (fun _ _ => main_structure_graded_algebra_evaluation_complex.integer_is (n := 0) (l.1.trans_le l.2.2) zero_le_one Int.cast_zero.symm) ay
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], cm.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact cm.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M b sd l).r
  have B : growth_param_conditions (F b) := sd.1.trans (J.infl_le_one_step g b)
  have n := ((S.C D).base M l.1 l.2.1).1.model.ne y cm.1
  obtain ⟨i, i0⟩ := Function.ne_iff.1 n
  generalize (S.C D).θ M = θ at *
  have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_ack_two B
  have : sc_reaches_class (sc_from_ack_two B) ((S.C D).r M) 0 := ⟨r⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two B) d).comp
  have e : complex_invariance (A 9 (F b)) fun x : V _ => x i = 1 ∧ ∃ a, pair_in_scaled_fiber_product D.X θ (fun _ => θ y) (a, x) := bounded_equivalence_monotone (sc_from_ack_two B) 9
  refine ⟨n, _, inv_ne_zero i0, fun j => tower_exp_and_integral_bounds.denominator_monotone (((diophantine_approximation_and_covering.cardinality_bound_complex (gl_scaling_invariance.tower_one_lower_bound B) (count_in_set (sc_from_ack_two B) _ 9) e (x := (θ y i)⁻¹ • θ y)
    ⟨inv_mul_cancel₀ i0, _, y, cm.1, 1, _, one_ne_zero, inv_ne_zero i0, rfl⟩).2 ((Set.countable_singleton ((θ y i)⁻¹ • θ y)).mono ?_)).1 (j, ()))
    (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.trans_le (gl_scaling_invariance.A_compose_function_bound g (by decide)))⟩
  rintro _ ⟨u, _, _, -, _, t, -, -, ⟨⟩⟩
  exact congrArg (· • θ y) (eq_inv_of_mul_eq_one_left u)

variable {D : data_bundle_almost_complex_lattice_automorphic} {M k r : ℕ} {θ : vec_2 D.n ℝ → V r}
theorem dirichlet_domain_bound (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (h : galois_descent_framework.cartan_matrix_condition M k θ) : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, p, e⟩ =>
  ⟨((h.1.choose_spec.1.full.choose_spec.2 j f).2 ⟨P, p, e⟩).1, fun γ a y u => by
    rw [e _ ((((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩), e y u, pow_mul, ← theta_series_lie_algebra.hom_preserves_smul p]
    exact congrArg (eval · P) (_root_.funext fun i => (h.2.2.1 i).2 γ a y u)⟩⟩⟩
theorem pderiv_equals (c : group_action_analytic_solution.chart_data_structure D) {f y} (m : D.smooth_decay_condition f) (u : y ∈ D.X) (p) :
    W.prime_span_is_prime D (c.B.col p) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) (Pi.single p 1) := by
  obtain ⟨a, -, e⟩ := c.bij.2 y u
  have i : Set.InjOn (D.co D.y₀) D.X := fun x v x' v' q => (c.bij.2 x v).2.1.symm.trans ((congrArg c.pt (c.op.2.2.2.1
    ((c.bij.2 x v).2.2.trans (q.trans (c.bij.2 x' v').2.2.symm)))).trans (c.bij.2 x' v').2.1)
  rw [← (((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c).1 m).differentiableAt (c.op.1.mem_nhds a)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((show Tendsto (fun s : ℂ => c.cd y + s • (Pi.single p 1 : Fin c.N → ℂ)) (𝓝 0) (𝓝 (c.cd y)) from
    Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (c.op.1.mem_nhds a)).mono fun s v => congrArg f ?_)
  obtain ⟨x, w⟩ := c.bij.1 _ v
  rw [← i.leftInvOn_invFunOn x, ← (c.bij.2 _ x).2.2, w, mulVec_add, mulVec_smul, mulVec_single_one, e]
theorem auxiliary_property_transfer (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (wz : transfer_structure_congruence.nonvanishing_jacobian_condition) (F S) : coefficient_bound_implication F S := fun g nm wo to_rat_alg_hom va D M R sd l c k matrix_right_inverse bs => by
  have b := ((S.C D).base M l.1 l.2.1).1
  have e : c.N = W.derivation_as_end D := (wz D M _ _ _ l.1 l.2.1 b c _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).1.trans almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation.top_degree_y0_identity
  have r := J.infl_le_one_step g
  have h := fun β => wo D R (to_rat_alg_hom D R sd).1 (to_rat_alg_hom D R sd).2 (F (F R)) ((r _).trans (r _)) M k _ _ β ⟨l.1, l.2.1, l.2.2.trans ((r _).trans (r _))⟩
    ((gl_scaling_invariance.ad (j := 8) (sd.1.trans (r R)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (matrix_right_inverse.trans (r R))) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (nm.nm D M R sd l).r)).trans (g.le _)) ⟨bs.2.2.2.1, dirichlet_domain_bound lv bs⟩
    fun x u => va D M R sd l x (((r _).trans (r _)).trans u)
  have p := fun i y u => pderiv_equals c (y := y) (b.jet_implies i).1 u
  obtain ⟨N, B, Ω, pt, cd, op, h1, h2, h3, h4⟩ := c
  obtain rfl : N = W.derivation_as_end D := e
  obtain ⟨t, P, t0, q⟩ := h B.col ⟨mulVec_injective_iff.1 op.2.2.2.1, fun i => congrArg (·.col i) op.2.2.2.2⟩
  refine ⟨t, P, t0, fun I => ⟨(q I).1, fun m => tower_exp_and_integral_bounds.denominator_monotone ((q I).2.1 m) ?_, fun y u => Eq.trans (congrArg (fun A => det A ^ k)
    (congrArg of (_root_.funext fun j => congrArg _ (_root_.funext fun i => (p (I j) y u i).symm)))) ((q I).2.2 y u)⟩⟩
  exact ((J.g_implies_g_iterated g).mono (J.iterated_ack5_le_ack6 g (a := 2) (b := 99) (by decide) R)).trans (J.iterated_ack5_le_ack6 (J.g_implies_g_iterated g) (a := 2) (b := 99) (by decide) R)

end fast_growing_bounds_algebraic.approximation_data_main
