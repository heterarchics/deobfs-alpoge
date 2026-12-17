import Proofs.theta_abelian_heights_2
import Proofs.hermitian_form_lattice
set_option autoImplicit false

open theta_abelian_variety_heights galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure in
theorem theta_abelian_variety_heights.P.implication_2 (functoriality_additivity_from_height_axioms : theta_abelian_variety_heights.functoriality_and_additivity_property) (height_bounded_symmetric_assembly : theta_abelian_variety_heights.height_bounded_symmetric) (sub : theta_abelian_variety_heights.subgroup_from_local_data) : theta_abelian_variety_heights.height_uniqueness_property := by
  intro g I G _ _ e Λ u H ϑ x f W ρ I' _ H' z Γ b s d st proper_subgroup_existence q
  have sum_x_coords : graded_system e Λ u H x := ⟨ϑ, f.fin_measurable, f.ne, f.val⟩
  obtain ⟨threshold_val, t, n, -⟩ := s.ex
  exact hermitian_form_lattice_uniqueness.from_avg (R := fun K a => ∃ (J : Type) (_ : Fintype J) (y : G → J → Q), graded_system e Λ u K y ∧ a = quadratic_limit_function (ht ∘ y)) f.base f.fin_measurable.star_self_adjoint_expression t.star_self_adjoint_expression
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => v.trans (((functoriality_additivity_from_height_axioms.2 g G e Λ u f.base J J' _ _ y y' p p').2.1 rfl).trans v'.symm))
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => ⟨_, inferInstance, _, (functoriality_additivity_from_height_axioms.2 g G e Λ u f.base J J' _ _ y y' p p').1,
      (congrArg₂ _ v v').trans (funext fun a => ((functoriality_additivity_from_height_axioms.2 g G e Λ u f.base J J' _ _ y y' p p').2.2 a).symm)⟩)
    ⟨I, inferInstance, x, sum_x_coords, rfl⟩ ⟨I', inferInstance, z, s, rfl⟩ (height_bounded_symmetric_assembly g G e Λ u f.base I H x sum_x_coords).1.2
    (fun N m => (functoriality_additivity_from_height_axioms.1 g I G e Λ u H ϑ x f g I G e Λ u H ϑ x f rfl N m).imp fun k w => ⟨w.1, I, inferInstance, x ∘ k, w.2, hermitian_form_lattice_uniqueness.compose_homomorphism_commutes _ k⟩)
    (hermitian_form_lattice_uniqueness.endomorphism_subring b.lattice_span b.form fun _ a _ c => hermitian_form_lattice_uniqueness.int t (n 0) a c) st proper_subgroup_existence q
    fun U m m0 r w => sub g G e Λ u f.base I H ϑ x U m f.fin_measurable f.ne f.val f.inj m0 r fun c k p v => d c k p fun a o => v a (w a o)
