import Proofs.abelian_variety_heights_2
import Proofs.theta_nonzero_density
import Proofs.posdef_galois_scalar
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry theta_abelian_variety_heights theta_abelian_variety_heights.P.galois_scalar_proportionality
theorem theta_abelian_variety_heights.P.galois_scalar_proportionality.projection_fixes_span {K : intermediate_field_Q_abelian_variety_classification} (A : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme K) {k : irreducible_bounded_degree} (l : K ≤ k) (γ : Q ≃ₐ[k] Q) (P : theta_abelian_variety_heights.ratio_in_submodule A) : implies_4 l γ • up A P = up A P := by
  have e : Spec.map (CommRingCat.ofHom ((implies_4 l γ).1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) = Spec.map (CommRingCat.ofHom (algebraMap K Q)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, axiom_bundle.galois_aut_compatible]
  exact axiom_bundle.valuation_ring_structure.ext ((reassoc_of% e) (axiom_bundle.valuation_ring_structure.additive_spec_hom_left_component (A := to_algebra_object A) (i := RingHom.id K) P))
theorem theta_abelian_variety_heights.P.ratio_in_field (main_result_3_2 : theta_abelian_variety_heights.good_height_property) (independence_preservation_under_ring_equivalence : theta_abelian_variety_heights.independence_preservation_under_equiv) (injective_spanning_property_holds : theta_abelian_variety_heights.injective_spanning_property) (jet_galois_equivariance_local : theta_abelian_variety_heights.derivative_integral_vanishing) (ind : theta_abelian_variety_heights.class_induction_statement) (mon : theta_abelian_variety_heights.height_bound_period) (can : theta_abelian_variety_heights.height_function_property) : theta_abelian_variety_heights.homomorphism_height_bound := by
  intro K _ A m c s T _ x τ ρ p ψ h f C i l P
  refine ⟨?_, (mon K A m c s T x τ ρ p ψ h f C i l _).trans_eq (by rw [(can K A m c s).2])⟩
  obtain ⟨F, q⟩ := ind K A m c s T x τ ρ p
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, -⟩ := q ψ h
  obtain ⟨N, n, -⟩ := l
  obtain rfl : F ψ = f := AddMonoidHom.ext fun P => p.inj (by
    obtain ⟨z, u⟩ := s.emb.base.mvpoly_eq_sum_monomials_from_support P
    obtain ⟨b, v⟩ := posdef_matrix_surjectivity s.ex_mem_degree_sum.sg.2 (N.mulVec z)
    exact (field_extension_valuation_closure N n z P b u v).trans (i N n z P b u v).symm)
  obtain ⟨parameter_y_at_least_one, y2, h_zero_set_cover, -⟩ := (main_result_3_2 K A m c).2.2 s.y s.emb.main_result_3_2
  have x0 : ∀ t, x t ≠ 0 := fun t z => by
    obtain ⟨v, u⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨a, e⟩ := p.val t v u.symm
    exact s.ex_mem_degree_sum.sg.vector_x_one_ne_zero (by decide) (by decide) v (e.trans (funext fun j => by simp [z]))
  have d := (injective_spanning_property_holds _ _ _ _ _ _ s.ex_mem_degree_sum T x τ ρ p).2.1
  refine holds_operator_norm_indicator_properties (x0 _) fun γ => ?_
  have := (independence_preservation_under_ring_equivalence _ _ _ s.y (x ∘ F ψ) γ.toRingEquiv (DistribMulAction.toAddEquiv _ (implies_4 s.le γ)) (fun a => ⟨parameter_y_at_least_one a, x0 _⟩) y2 existence_of_t_and_pi (h_zero_set_cover (implies_4 s.le γ))).2 (fun a o => by
    obtain ⟨a', e⟩ := s.un.sc_iterate_predicate.mvpoly_eq_sum_monomials_from_support _ (AddMonoidHom.isOfFinAddOrder (DistribMulAction.toAddEquiv _ (implies_4 s.le γ)).toAddMonoidHom o)
    obtain ⟨a, rfl⟩ := s.un.sc_iterate_predicate.mvpoly_eq_sum_monomials_from_support a o
    have e' : implies_4 s.le γ • s.π a = s.π a' := e.symm
    show sieve_parameter_conditions (x (F ψ (implies_4 s.le γ • s.π a))) (γ.toRingEquiv ∘ x (F ψ (s.π a)))
    rw [e', ev_negation_identity, ev_negation_identity]
    exact parametrized_family_existence γ.toRingEquiv (d _) (jet_galois_equivariance_local K A m c s ψ h γ a a' e') (d _)) (up A P)
  change sieve_parameter_conditions (x (F ψ (implies_4 s.le γ • up A P))) _ at this
  rw [projection_fixes_span] at this
  exact this
