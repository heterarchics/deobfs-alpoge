import Proofs.theta_abelian_heights
import Proofs.characteristic_transfer
import Proofs.gaussian_class_analytic
import Proofs.gaussian_class_analytic
import Proofs.teichmuller_polarization
import Proofs.torsion_character_kernel
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.injective_spanning_property_holds : theta_abelian_variety_heights.injective_spanning_property := by
  intro h e W c ε θ ex_mem_degree_sum T _ x τ ρ P
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := theta_abelian_variety_heights.P.exponential_proportionality_density.index_type_constructor e (F := ring_automorphism_lifting.K.to_int_finsupp 4 W)
    (continuous_pi fun b => (ring_automorphism_lifting.K.structure_differentiable_at_zero.continuous_2 (ring_automorphism_lifting.K.structure_differentiable_at_zero.sqrt_eight_lambda_eta ex_mem_degree_sum.sg (ring_automorphism_lifting.K.symmetric_positive_definite_imaginary.c_prime_is_valid ex_mem_degree_sum.sg) (ring_automorphism_lifting.K.scaled_y0 b))).comp (continuous_const_smul _)) (group_action_lifting.T.teichmuller_lift_degree_bound ex_mem_degree_sum.sg).ne (r := vanishing_ideal_cone_geometry.replace_form)
    (theta_abelian_variety_heights.P.exponential_proportionality_density.den (Fin h)) (fun a b => ⟨Prod.ext (funext fun i => Rat.cast_add _ _) (funext fun i => Rat.cast_add _ _),
      Prod.ext (funext fun i => Rat.cast_sub _ _) (funext fun i => Rat.cast_sub _ _)⟩) (fun t v => ρ t = v)
    (fun t => (QuotientAddGroup.mk_surjective (ρ t)).imp fun _ k => k.symm)
    (fun a b v v' p q => ⟨(map_add ρ a b).trans (congrArg₂ (· + ·) p q), (map_sub ρ a b).trans (congrArg₂ (· - ·) p q)⟩) P.val
    (fun a b v v' s p q k => P.inj (by
      obtain ⟨l, rfl⟩ := group_action_lifting.T.polarization_lattice_membership.inj ex_mem_degree_sum.sg k
      exact (p.trans (QuotientAddGroup.mk_add_of_mem _ (AddSubgroup.subset_closure ⟨l, rfl⟩))).trans q.symm)) P.tor
    (ξ := vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 ε θ) (c := c) fun a => funext (lattice_reindexing_linear_maps.torsion_character_quotient_representation.kernel_evaluation_formula_torsion_character_quotient_representation ex_mem_degree_sum a)
  have k : ∀ (L : theta_abelian_variety_heights.arithmetic_geometry_heights (ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4)) y y', theta_abelian_variety_heights.ad_equiv_t_scalar_action L y y' = fun q => ∑ w, L q w * ((∏ i, y (w.1 i)) * ∏ i, y' (w.2 i)) := fun L y y' => funext fun q => by
    simp only [theta_abelian_variety_heights.ad_equiv_t_scalar_action, Matrix.mulVec, dotProduct, theta_abelian_variety_heights.to_function, theta_abelian_variety_heights.product_powers]
  refine ⟨a1, a2, fun b n p t => a3 b n p fun a => t _ ⟨a, rfl⟩, fun L t => ⟨a_le_t_minus_invR_times_J_with_Q, fun a b => ?_⟩⟩
  rw [k]
  exact iterated_double_bound_ackermann_five L (fun a b => congrFun ((k L _ _).symm.trans (t a b))) a b
