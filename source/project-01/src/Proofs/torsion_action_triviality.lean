import Proofs.eight_fold_decomposition_transfer
import Proofs.ramification_finiteness_2
import Proofs.torsion_moduli_existence

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main CategoryTheory AlgebraicGeometry
open scoped Polynomial AlgebraicGeometry

namespace torsion_action_triviality

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {m g k : ℕ} {c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)}
  {u : (Fin g → ℂ) →+ valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} {Z : abelian_cover_data c u k}

theorem torsion_action_trivial {X : shimura_data_matrix_quadratic_forms g k (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))} (hX : Z.quotient_structure_theta_galois_modular_2 X) {σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)}
    {s : stabilizer_of_intermediate_field K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : main_structure_unitary_approximation_setup A, n • P = 0 → s • P = P)
    (y : pair_of_rational_vectors (Fin g) ⧸ X.lattice) (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have tor : n • Z.cover (replace_form b) = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← eval_smul_nat, ← (hX.periods _)]
    exact shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.2 ⟨_, (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy), rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, valuation_ring_structure.map A e rfl P = Z.cover (replace_form b) :=
    axiom_bundle.torsion_element_lifts_kz_exponential_property (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (axiom_bundle.conclusion_implies_final vanishing_ideal_cone_geometry.summand_weight) rfl n₀ tor
  have fixed : s • P = P := h P (axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) e rfl
    ((map_nsmul (valuation_ring_structure.map A e rfl) n P).trans ((congrArg (n • ·) hP).trans (tor.trans (map_zero (valuation_ring_structure.map A e rfl)).symm))))
  refine (hX.action σ b b).2 ?_
  change (Z.cover (replace_form b)).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ (Z.cover (replace_form b)).additive_spec_hom_left_component
  rw [← hP]
  conv_lhs => rw [← fixed]
  change spec_map_of_ring_hom_abelian_variety_classification e ≫ spec_map_of_ring_hom_abelian_variety_classification (s.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_abelian_variety_classification e ≫ P.additive_spec_hom_left_component
  symm
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (spec_map_of_ring_hom_abelian_variety_classification · ≫ P.additive_spec_hom_left_component) (RingHom.ext hs)

end torsion_action_triviality

theorem holds_eight_fold_decomposition_main : torsion_action_triviality := by
  intro K _ A e m c U t u hu k Z X hX
  refine ⟨fun n n₀ => (axiom_bundle.lie_adjugation_intertwining.finite_set_fixed_point_via_finset (axiom_bundle.lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E γ σ good frob hs n y hn hy => ?_⟩
  · obtain ⟨s, hs⟩ := group_action_lifting.T.ring_aut_extends_to_group_action e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact torsion_action_triviality.torsion_action_trivial hX hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · have n₀ : n ≠ 0 := by
      rintro rfl
      exact hn (dvd_zero _)
    exact torsion_action_triviality.torsion_action_trivial hX hs n₀ (fun P hP => good γ ⟨E, frob⟩ n P (fun d => hn ((divisibility_iff_dvd E n).1 d)) hP) y hy

end matrix_quadratic_forms_2.field_jacobian_criterion_main
