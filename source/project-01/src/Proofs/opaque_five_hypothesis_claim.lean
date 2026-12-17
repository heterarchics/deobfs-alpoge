import Proofs.theta_abelian_heights_2
import Proofs.lattice_basis_torsion
import Proofs.lattice_submodule_projection_2
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.opaque_five_hypothesis_claim (prod_card_bound : theta_abelian_variety_heights.direct_sum_decomposition_property) (hul : theta_abelian_variety_heights.submodule_lattice_property) (sub : theta_abelian_variety_heights.subgroup_from_local_data) (orbit_set_is_closed : theta_abelian_variety_heights.transcendence_conditions) (matrix_power : theta_abelian_variety_heights.main_height_theorem_statement) : theta_abelian_variety_heights.ring_equiv_preservation_property := by
  intro g I G _ _ e Λ u H ϑ x f L s g' Λ' u' H' threshold_val Γ curry_pair f' den quadratic_form_bound_diagonal_condition
  obtain ⟨Λ₂, sum_problem_instance_parameters, H₂, bs, cross_term_matrix, hp⟩ := prod_card_bound g I G e Λ u H ϑ x f g' I G e Λ' u' H' threshold_val _ f' rfl
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (G × G), (Δ : Set (G × G)) = theta_abelian_variety_heights.bound_sum_involving_T6 Γ 0 := ⟨Γ.map ((AddMonoidHom.id G).prod (AddMonoidHom.id G)),
    congrArg (· '' (Γ : Set G)) (funext fun a => congrArg (Prod.mk a) (add_zero a).symm)⟩
  have m : ∀ a ∈ Γ, (a, a) ∈ Δ := fun a q => hΔ.ge ⟨a, q, congrArg (Prod.mk a) (add_zero a)⟩
  obtain ⟨U, n, n0, root_of_mapped_polynomial, hU⟩ := hul _ _ e Λ₂ sum_problem_instance_parameters bs _ H₂ _ Δ cross_term_matrix
  obtain ⟨L', h_indexed_function⟩ := (matrix_power I G x L s curry_pair).1
  obtain ⟨Y, hY⟩ := (orbit_set_is_closed _ _ _ L' h_indexed_function).1 Δ
  obtain ⟨b, hb⟩ := theta_abelian_variety_heights.P.expressible_with_equality_constraint.basis_repr_decomposition Λ f.base.lattice_span.1 f.base.lattice_span.2
  obtain ⟨b', hb'⟩ := theta_abelian_variety_heights.P.expressible_with_equality_constraint.basis_repr_decomposition Λ' f'.base.lattice_span.1 f'.base.lattice_span.2
  exact theta_abelian_variety_heights.P.rational_lattice_integrality.unit_graph_submodule b hb b' hb' f.base.mvpoly_eq_sum_monomials_from_support f'.base.mvpoly_eq_sum_monomials_from_support f.base.ker.1 f'.base.ker f'.base.tor hp Γ Y (fun a q => hY.ge fun _ _ h => h _ (m a q))
    (fun c q => quadratic_form_bound_diagonal_condition c ((congrArg (theta_abelian_variety_heights.epsilon_closure (theta_abelian_variety_heights.off_diag_param x s)) hΔ).le (hY.le q))) U n0 root_of_mapped_polynomial (fun z p q v => hY.ge ((hU z p q).1 v)) (fun z a q v => (hU z _ v).2 (m a q))
    fun V r d => sub g G e Λ u f.base I H ϑ x V n f.fin_measurable f.ne f.val f.inj n0 r fun c j p h => den c j p fun a q => h a (d a q)
