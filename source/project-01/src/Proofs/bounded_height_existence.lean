import Proofs.abelian_variety_heights_2
import Proofs.factorial_ideal_height
import Proofs.proper_group_scheme_pullback
set_option autoImplicit false

open CategoryTheory NumberField Module Additive in
theorem theta_abelian_variety_heights.P.iterate_unpair_fst (wd : abelian_variety_computability.evaluation_continuity_factorization) (bound_card_product_function_space : ∃ B, abelian_variety_computability.noetherian_fiberwise_analysis B) : theta_abelian_variety_heights.finite_bounded_height_elements_alias := by
  intro K _ g H
  obtain ⟨B, c⟩ := bound_card_product_function_space
  obtain ⟨l, -, hl⟩ := c (g + _) (_ + _ + ⌈Real.exp H⌉₊) K (le_min (Nat.le_add_left _ g) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  refine ⟨l.map fun A : abelian_variety_computability.proper_integral_group_scheme K => bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme.mk A.toGrp.X A.toGrp.grp A.proper A.integral, fun A d ⟨_, ⟨S, s1, s2⟩, _⟩ => ?_⟩
  obtain ⟨A', m, ⟨e⟩⟩ := hl ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨d.le.trans (Nat.le_add_right _ _), fun w u => (((wd.1 K).2 _).2.1 w).2 (by
    intro p _ e s n P h1 h2 h3 h4
    exact congrArg (fun Q : A.morphism_group_algebraic_closure => (toMul Q).left) (s1 w (fun a => u (group_iso_height_factorial.factorization_into_roots s2 (Nat.le_add_left _ _) a)) 
      (AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun q => by rw [eq_ratCast (algebraMap ℚ _) q, map_ratCast]) (fun x => s.commutes x)
      ⟨p, inferInstance, e, h1, h2⟩ n (ofMul P) h3 h4))⟩
  exact ⟨_, List.mem_map_of_mem m, group_iso_height_factorial.main_assembly e⟩
