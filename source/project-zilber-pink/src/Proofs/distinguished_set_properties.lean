import Proofs.coproduct_map_properties
import Proofs.galois_orbit_membership_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds.F (theta_specialization algebraic_closure_Q_in_C)
open almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging (membership_iff_algebraic_bounds_and_galois_orbit_estimates normalize_proportional)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {y : vec_2 D.n ℝ} {y' : vec_2 D'.n ℝ}

theorem membership_characterization_via_linear_maps : D.matrix_entrywise_bounded_analytic y ↔ y ∈ D.X ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, spectral_sl2_analytic D y (φ ∘ y) := and_congr_right fun h => by
  refine ⟨fun c φ => (membership_iff_algebraic_bounds_and_galois_orbit_estimates h).1 (mem_iff_ad_zero.2 fun x a => Submodule.span_eq_bot.1 c _ ⟨x, a, _, toR_mem_span_toR.1 (projection_satisfies_relation h).2.2 φ, rfl⟩),
    fun c => Submodule.span_eq_bot.2 ?_⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  have : D.minimal_sub_object y ≤ D.exists_commute (D.minimal_sub_object y) := sInf_le ⟨fun z b w c => mem_iff_ad_zero.2 fun x a => by
    rw [twisted_discriminant, mem_iff_ad_zero.1 b x a, mem_iff_ad_zero.1 c x a, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero], toR_mem_span_toR.2 fun φ => (membership_iff_algebraic_bounds_and_galois_orbit_estimates h).2 (c φ)⟩
  exact mem_iff_ad_zero.1 (this b) x a
theorem product_distinguished_set_iff (h : is_product_embedding e) : E.matrix_entrywise_bounded_analytic (probability_x e y y') ↔ D.matrix_entrywise_bounded_analytic y ∧ D'.matrix_entrywise_bounded_analytic y' := by
  simp only [membership_characterization_via_linear_maps, h.2.1, coprod_map_comp, pair_relation_iff_equivalence_block_matrix_properties h, forall_and]
  exact and_and_and_comm
theorem ratio_of_theta_values_in_field (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (C : D.galois_descent_data_approximation_admissibility) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) (h : D.matrix_entrywise_bounded_analytic y) (i j) :
    C.θ M y i / C.θ M y j ∈ algebraic_closure_Q_in_C := by
  have c : Countable algebraic_closure_Q_in_C := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ algebraic_closure_Q_in_C) => mem_algebraicClosure_iff.1 a).to_subtype
  have a : _ ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 ((property_N algebraic_closure_Q_in_C c).2.1 (C.θ M y i / C.θ M y j)
    (((field_special_element_in_closure D).1.image fun z => C.θ M z i / C.θ M z j).mono (by
      rintro _ ⟨σ, s, rfl⟩
      obtain ⟨a, b⟩ := C.ex M σ p d (s _ (mem_algebraicClosure_iff.2 (C.base M p d).2))
      obtain ⟨z, u, m, k⟩ := a y h.1
      exact ⟨z, (combined_symplectic_specialization_result D C σ y z u m h).1, (normalize_proportional (b _ _ _ m k).2.2 i j).trans (map_div₀ σ _ _).symm⟩)))
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at a
  obtain ⟨z, a⟩ := a
  exact a ▸ z.2
theorem distinguished_points_dense_in_subvariety (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (lie_algebra_decomp : F.axiom_dimension_formula) (field_special_element_in_closure : F.special_element_in_closure) {U : nat_le_mul_class D.n} (o : D.compatible_tau_lie U y) (c : D.matrix_entrywise_bounded_analytic y) :
    D.shifted_set U y ⊆ closure {x ∈ D.shifted_set U y | D.matrix_entrywise_bounded_analytic x} := by
  obtain ⟨a, b⟩ := (lie_algebra_decomp D U y).2 o
  rw [((field_special_element_in_closure D).2.1 y c.1).1 c] at b
  rw [((galois_gl_finite_fiber_3 D U y o).2.1 _ (strong_implies_weak_condition a) fun x s => ⟨s.1, bounded_lattice_approximation.integral_form_monotone le_sup_left s.2⟩).2 (by omega)]
  intro x s
  rw [← bounded_lattice_approximation.equivalence_of_members s.2]
  exact (field_special_element_in_closure D).2.2 _ x (((lie_algebra_decomp D _ y).1 a).1 x s)

theorem orbit_set_def (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (lie_algebra_decomp : F.axiom_dimension_formula) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (base : divisibility_base_property)
    (weight_ker_subgroup : approximate_eigenvector_condition) (alg : master_axioms) (main_result_function_class_preservation_and_block_diagonal_maps : direct_sum_preserves_base_change) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) : all_decomposable := by
  intro D D' E e h C C' M U α G y y₁ p d r g
  have t := (((direct_sum_submodule_correspondence_instance D D' E e h).2.2 U α G g).2.2 y y₁).2 r
  have k := main_result_function_class_preservation_and_block_diagonal_maps D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨s, θ, 𝒯, b⟩ := base E M p d
  have z := fun W => (weight_ker_subgroup E M _ θ 𝒯 p d b W).trans (k W)
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := alg E M _ θ 𝒯 p d b G _ t.1
  refine ⟨⟨(z _).1 a1, a2, fun Y Z i j => a3 Y Z ((z _).2 i) ((z _).2 j)⟩, fun c c' => (unit_shift_lemma _ _ E.X _).2 _ _
    {x ∈ E.shifted_set G (probability_x e y y₁) | E.matrix_entrywise_bounded_analytic x} (fun x a => bounded_lattice_approximation.subset_of_saturation _ _ a.1) (fun x a => ?_) fun f hf f_i_nonzero => ?_⟩
  · obtain ⟨x, x', rfl⟩ := coprod_map_surjective e x
    obtain ⟨m, m'⟩ := (product_distinguished_set_iff h).1 a.2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne x m.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ((C'.base M p d).1.model.ne x' m'.1)
    simp only [matrix_quadratic_form_bounds.F.proportional_entries_from, pair_bilinear_form, mul_div_mul_comm]
    exact ⟨fun q => mul_ne_zero hi hj (congrFun q (i, j)), fun _ _ =>
      mul_mem (ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result C p d m _ _) (ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result C' p d m' _ _)⟩
  · obtain ⟨⟨S, s1, s2⟩, o⟩ := (k {x ∈ E.X | f x = 0}).2 ⟨{f}, Set.singleton_subset_iff.2 hf, by simp⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact (o.subset ⟨γ, a, x, s2.symm.subset ⟨b.1, fun q hq => Set.EqOn.of_subset_closure (g := fun _ => 0)
      (fun w m => (s2.subset ⟨m.1.1, f_i_nonzero w m⟩).2 q hq) (((ho E).2.1 q (s1 hq).1).1.mono fun _ => And.left) continuousOn_const
      (fun _ => And.left) (distinguished_points_dense_in_subvariety galois_gl_finite_fiber_3 lie_algebra_decomp field_special_element_in_closure t.1 ((product_distinguished_set_iff h).2 ⟨c, c'⟩)) b⟩, rfl⟩).2

end almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
