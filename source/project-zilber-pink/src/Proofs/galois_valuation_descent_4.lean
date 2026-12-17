import Proofs.generic_point_filter
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.cell_lifting_data.T almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift

theorem algebraic_element_fixed_by_valuation {c : ℂ} (h : IsAlgebraic ℚ c) : holds_for_all_large_primes_def fun _ V => c ∈ V ∧ ∀ σ : ℂ ≃+* ℂ, V.valuation (σ c - c) < 1 → σ c = c := by
  obtain ⟨P, n, e⟩ := id h
  refine generic_point_transfer (conjunction_generic (den h) (finite_intersection_generic fun d : P.rootSet ℂ => den (((isAlgebraic_of_mem_rootSet d.2).sub h).inv))) fun _ V k => ⟨k.1, fun σ l =>
    sub_eq_zero.1 (((normed_field_ideal_divisibility V).1 l).resolve_right fun z => z (k.2 ⟨σ c, (Polynomial.mem_rootSet_of_ne n).2 ?_⟩))⟩
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom c P).trans (by rw [e, map_zero])
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {x : T.X} {k : IntermediateField ℚ ℂ}
theorem eval_transfer_via_ring_homomorphism (h : m.rational_point_def k x) (f : T.R) : IsAlgebraic k (T.ev x f) := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ integralClosure k ℂ := m.infl_bound_via_A (S := (integralClosure k ℂ).toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show IsIntegral k (T.ev x _) from (T.ev x).commutes c ▸ (mem_algebraicClosure_iff'.1 c.2).tower_top)
    fun i => isIntegral_algebraMap (x := (⟨_, h i⟩ : k))
  exact (isIntegral_trans (A := integralClosure k ℂ) _ ((m.all_elements_integral f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict _ fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl)).isAlgebraic
theorem action_inverse_id {f : T.R} (h : f ∈ T.span_implies m.Γ) : holds_for_all_large_primes_def fun _ V => ∀ x (σ : ℂ ≃+* ℂ), (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a) < 1) →
    (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) → σ (T.ev x f) = T.ev x f := by
  refine generic_point_transfer (truncated_a_prime m (fun V => ⨅ s : {s : T.X × (ℂ ≃+* ℂ) // (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (s.2 a - a) < 1) ∧
    ∀ i, s.2 (T.ev s.1 (m.z i)) = T.ev s.1 (m.z i)}, (s.1.2.toRingHom.comp (T.ev s.1.1 : T.R →+* ℂ)).eqLocus (T.ev s.1.1))
    (fun c => generic_point_transfer (algebraic_element_fixed_by_valuation (mem_algebraicClosure_iff.1 c.2)) fun _ V k => Subring.mem_iInf.2 fun s => ?_)
    (fun V i => Subring.mem_iInf.2 fun s => s.2.2 i) h) fun _ V k x σ a b => Subring.mem_iInf.1 k ⟨(x, σ), a, b⟩
  change s.1.2 (T.ev _ _) = T.ev _ _
  rw [AlgHom.commutes]
  exact k.2 _ (s.2.1 _ k.1 (mem_algebraicClosure_iff.1 c.2))

theorem separable_order_and_nullspace_property (H_satisfies_conditions : group_ring_decomposition) : galois_fixing_property := by
  classical
  intro T m E
  obtain ⟨A, l, fx⟩ := m.congruence_subset fun f : E => f.1
  obtain ⟨G, _, _, _, q, q_bracket_bound, pm_identity, -, ev_negation_identity⟩ := l.diophantine_union ⊤
  have up : ∀ {f}, f ∈ T.span_implies A → f ∈ m.B ⊤ A := fun h => m.mem_B_iff_mem_Galois_and_integral.2 ⟨h, m.all_elements_integral _⟩
  refine generic_point_transfer (finite_intersection_generic (P := fun (i : E × m.χ) _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.triplet_structure V x → m.rational_point_def k x →
    (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    V.valuation (T.ev x (m.monomial_two_var i.2)) = 1 → σ (T.ev x i.1) = T.ev x i.1) fun i => ?_) fun _ V h x k σ a b c d f u =>
      a.2.elim fun e v => h (⟨f, u⟩, ⟨e, v.1⟩) x k σ a b c d v.2
  obtain ⟨N, n, d, a, b, h1, h2⟩ := H_satisfies_conditions T m A ⟨l.op, l.le, l.p_adic_norm_formula⟩ _ i.2.2
  have mu := pow_mem (m.aeval_monomial_in_V (K := ⊤) ⊤ i.2) N
  obtain ⟨t, t1, t2⟩ := galois_descent_criterion_galois_descent_valuation (G := G) (a := fun j => ⟨_, up (h1 j).1⟩) (b := fun j => ⟨_, up (h1 j).2.1⟩) (μ := ⟨_, m.integral_closure_top_le_B l.le mu⟩)
    (q_bracket_bound.forall.2 fun g => Subtype.ext (by
      simp only [ev_negation_identity, pm_identity, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, h2 _ g.2, apply_ite Subtype.val, ZeroMemClass.coe_zero]))
    ⟨_, up (fx i.1)⟩
  refine generic_point_transfer (conjunction_generic (conjunction_generic (finite_intersection_generic fun j => action_inverse_id (f := (t j).1) fun g u => congrArg Subtype.val ((ev_negation_identity ⟨g, u⟩ _).symm.trans (t1 ..)))
    (action_inverse_id (m.integral_closure_K_mem_Galois mu))) (finite_intersection_generic fun j => conjunction_generic (mem_bot_filter m (a j)) (mem_bot_filter m (b j)))) fun _ V ⟨⟨e1, e2⟩, g_inverse_lipschitz⟩ x k σ h r s z v => ?_
  have s' := fun a u (w : IsAlgebraic ℚ a) => s a u (w.tower_top k)
  have v' : V.valuation (T.ev x (m.monomial_two_var i.2 ^ N)) = 1 := by rw [map_pow, map_pow, v, one_pow]
  refine sub_eq_zero.1 ((mul_eq_zero.1 (t2 ℂ ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) (σ.toRingHom.comp ((T.ev x : T.R →+* ℂ).comp
    (Subring.subtype _))) (fun j => e1 j x σ s' z) (e2 x σ s' z))).resolve_left (mul_ne_zero (fun e => ?_) fun e => ?_))
  · exact zero_ne_one ((map_zero _).symm.trans ((congrArg V.valuation e).symm.trans v'))
  have := V.valuation.map_sum_lt one_ne_zero fun j (_ : j ∈ Finset.univ) => valuation_mul_lt_one_polynomial_eval_valuation_reduction V (s _ (ev_maps_into_valuation h (g_inverse_lipschitz j).1) (eval_transfer_via_ring_homomorphism r _)) (ev_maps_into_valuation h (g_inverse_lipschitz j).2)
  have e' : ∑ j, T.ev x (a j) * T.ev x (b j) = T.ev x (m.monomial_two_var i.2 ^ N) := by simpa using congrArg (T.ev x) (h2 1 (one_mem _))
  simp only [sub_mul, Finset.sum_sub_distrib] at this
  rw [show ∑ j, σ (T.ev x (a j)) * T.ev x (b j) = 0 from e, e', zero_sub, Valuation.map_neg, v'] at this
  exact this.false

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation
