import Proofs.theta_abelian_heights_2
import Proofs.theta_lattice_proportionality
set_option autoImplicit false

open Matrix theta_abelian_variety_heights.P.structure_sigma_decomposition_and_lattice in
theorem theta_abelian_variety_heights.P.main_assembly (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (ex_mem_degree_sum : theta_abelian_variety_heights.exists_reduction_family) (cn : theta_abelian_variety_heights.existence_of_theta_decomposition) (subring_of_pairs : theta_abelian_variety_heights.ring_equiv_preservation_property) (cross_term_matrix : theta_abelian_variety_heights.functoriality_and_additivity_property) (jacobian_det_quotient_formula_quotient_eval_jacobian_determinant : theta_abelian_variety_heights.height_uniqueness_property) (natural_transform_pullback_morphism : theta_abelian_variety_heights.finite_zero_height_set) : theta_abelian_variety_heights.lattice_pair_bound := by
  intro ι T D _ _ _ k R β x ξ τ m e g Λ u H ϑ W ρ J Γ s F bounded_function_finset cp aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay fiber_over_set de st quadratic_form_bound_diagonal_condition
  obtain ⟨L, G, eq, -⟩ := ex_mem_degree_sum ι T D k R β x ξ τ m
  obtain ⟨g', Λ', u', H', threshold_val, F₀⟩ := cn ι T D k R β x ξ τ m (e.comp s.toRingHom)
  have F' : theta_structure_theta_abelian_variety_heights e Λ' u' H' threshold_val fun a => s ∘ x a := ⟨F₀.base, F₀.fin_measurable, F₀.ne, F₀.val, F₀.inj, fun z c η o => F₀.all z c (s.symm ∘ η)
    (o.trans (congrArg (c • ·) (funext fun i => congrArg e (s.apply_symm_apply (η i)).symm)))⟩
  obtain ⟨N, n1, real_combined_power_bound⟩ := subring_of_pairs g ι T e Λ u H ϑ x F L s g' Λ' u' H' threshold_val Γ eq.box_set F' de quadratic_form_bound_diagonal_condition
  obtain ⟨f, f1, f2⟩ := cross_term_matrix.1 g ι T e Λ u H ϑ x F g' ι T e Λ' u' H' threshold_val _ F' rfl N n1
  have pair_three_eq_not : ∀ a ∈ Γ, f a = a := fun a o => (F.base.mvpoly_eq_sum_monomials_from_support a).elim fun z p => equiv_centers F'.base (f1 z a p) (real_combined_power_bound z a o p)
  have e1 : Nᴴ * H' * N = H := jacobian_det_quotient_formula_quotient_eval_jacobian_determinant g ι T e Λ u H ϑ x F W ρ ι _ _ Γ bounded_function_finset f2 de st
    ((natural_transform_pullback_morphism ι T D k R β x ξ τ m).subset fun a o => ⟨fiber_over_set a o.1, o.2⟩)
    (function_agrees_on_subgroup_implies_invariant_equal Γ fun a o => ((hk ι ι (x (f a)) (x a)).2.2.1 s.toRingHom).trans (congrArg (fun b => ht (x b)) (pair_three_eq_not a o)))
  have c1 := chi_extended F₀.base F₀.fin_measurable F₀.ne F₀.val J aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay
  have d1 := triple_span_set N F₀.fin_measurable.diff
  choose M hM using fun i => cp (fun z => threshold_val (N *ᵥ z) i) (differentiable_pi.1 d1 i) fun l o z => by
    rw [← e1, main_result_6_2, main_result_6_2]
    exact (congrArg (fun w => threshold_val w i) (mulVec_add N z l)).trans (congrFun (c1 _ (n1 l o) _) i)
  obtain ⟨P, hP⟩ := linear_map_preserves_reduction F.base F.fin_measurable F.ne F.val (y := fun a => s ∘ x (f a)) d1 (fun z => F₀.ne _) (fun z a p => F'.val _ _ (f1 z a p)) (Matrix.of M)
    fun z => funext fun i => hM i z
  refine ⟨P, fun a o => ?_⟩
  have := hP a
  rwa [pair_three_eq_not a o] at this
