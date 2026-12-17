import Proofs.cocycle_symmetric_algebra
import Proofs.coprod_block_matrix

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.teichmuller_lifting_and_ramification
open almost_complex_lattice_automorphic augmented_filter_structure Filter Topology Matrix automorphic_transfer_framework.L
open matrix_quadratic_form_bounds (triplet_structure)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem convexity_preservation_under_map {D E : data_bundle_almost_complex_lattice_automorphic} {f : Fin D.n → Fin E.n} (h : automorphic_transfer_framework.L.separating_model_data E D f) {u : vec_2 E.n ℝ} (hy : u ∘ f ∈ D.X) (m : E.good_sequence_properties (E.minimal_sub_object u) u)
    (cm : E.matrix_entrywise_bounded_analytic u) : D.matrix_entrywise_bounded_analytic (u ∘ f) := by
  have ad_orthogonality : ∀ a ∈ (E.minimal_sub_object u).map (LinearMap.funLeft ℚ ℚ f), ∀ b ∈ (E.minimal_sub_object u).map (LinearMap.funLeft ℚ ℚ f), ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    have : ad E.L ℚ a *ᵥ b = 0 := (Submodule.mem_bot ℚ).1 (cm.2.le (Submodule.subset_span ⟨a, p, b, q, rfl⟩))
    exact (h ℚ a b).symm.trans (by rw [this]; rfl)
  have le : D.minimal_sub_object (u ∘ f) ≤ (E.minimal_sub_object u).map (LinearMap.funLeft ℚ ℚ f) := sInf_le ⟨fun a p b q => by rw [ad_orthogonality a p b q]; exact zero_mem _,
    mem_comap_iff_comp.1 (almost_complex_lattice_automorphic.L.real_span_mono.2 (Submodule.le_comap_map _ _) m.2.2)⟩
  exact ⟨hy, le_bot_iff.1 (Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact ad_orthogonality a (le p) b (le q)))⟩
theorem local_section_existence_subfield_degree_bounds (B : augmented_filter_structure g) : ∃ ψ : vec_2 B.transfer_structure_transfer_structure_and_integral_closure.n ℝ → triplet_structure g, ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, ψ (B.π τ) = τ ∧ ContinuousAt ψ (B.π τ) := by
  obtain ⟨C, c, e⟩ : ∃ C : vec_2 B.transfer_structure_transfer_structure_and_integral_closure.n ℝ → matrix_quadratic_form_bounds.matrix_over g ℝ, Continuous C ∧ ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, C (B.π τ) = matrix_quadratic_form_bounds.cast_to_complex τ :=
    ⟨fun y => (2 : ℝ) • ∑ i, y i • matrix_quadratic_form_bounds.toR (B.ρ (Pi.single i 1)), by fun_prop, fun τ h => (B.pi_single_one_degree_bound.2.2.2.2.2 τ h).symm⟩
  refine ⟨fun y => ((C y).toBlocks₁₁ * (C y).toBlocks₂₁⁻¹).map Complex.ofReal + Complex.I • ((C y).toBlocks₂₁⁻¹).map Complex.ofReal,
    fun τ h => ?_⟩
  have d : IsUnit (τ.map Complex.im).det := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  constructor
  · simp only [e τ h, matrix_quadratic_form_bounds.cast_to_complex, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ d,
      nonsing_inv_mul_cancel_right _ _ d]
    ext i j
    exact (congrArg (_ + ·) (mul_comm _ _)).trans (Complex.re_add_im (τ i j))
  have c1 : Continuous fun y => (C y).toBlocks₁₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have c2 : Continuous fun y => (C y).toBlocks₂₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have abs_le_one_cases : ContinuousAt (fun y => (C y).toBlocks₂₁⁻¹) (B.π τ) := (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv', e τ h, matrix_quadratic_form_bounds.cast_to_complex, toBlocks_fromBlocks₂₁]
    exact continuousAt_inv₀ (isUnit_nonsing_inv_det _ d).ne_zero)).comp (f := fun y => (C y).toBlocks₂₁) c2.continuousAt
  have k : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map Complex.ofReal := continuous_id.matrix_map Complex.continuous_ofReal
  have := (k.continuousAt.comp (c1.continuousAt.mul abs_le_one_cases)).add ((k.continuousAt.comp abs_le_one_cases).const_smul Complex.I)
  exact this
section
open matrix_quadratic_form_bounds theta_series_lie_algebra theta_series_lie_algebra.C
theorem decomposition_of_element_subfield_degree_bounds (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) :
    ∃ V S, T = scaled_y0 (delta_i T) V S ∧ ∀ τ, matrix_quadratic_form_bounds.good_sequence_properties (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) τ → theta_series_lie_algebra.good_sequence_properties (theta_series_lie_algebra.minimal_sub_object T) (scaled_y0 τ V S) := by
  obtain ⟨v₀, s₀, witt_trunc_lift, hw⟩ := (l.stabilizer_axioms_2 g r T h).1
  obtain ⟨m₁, -, mul⟩ := (l.complex_conjugation_axioms_2 g r T h).2.2.2 _ (block_matrix_property l v₀ witt_trunc_lift)
  have pβ := block_matrix_property l (-v₀) witt_trunc_lift.neg
  have e := mul _ pβ
  rw [(((l.symplectic_embedding_axioms_2 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show six_zero_instance (1 * 1) _ _ = six_zero_instance 1 (0 : is_product_function g r ℚ) 0 by simp [theta_series_lie_algebra.make_tuple],
    ((l.symplectic_embedding_axioms_2 g r).1 ℚ).2.1, ((G.f.gram_det_bounds _).2.2.1 T).1] at e
  generalize mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.orbit_stabilizer_axioms_2 g r).2.2 T₁ m₁).1
  obtain ⟨three_way_shifted_sum, -, eq, -⟩ := (l.stabilizer_axioms_2 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, a1, a2⟩ := ((l.stabilizer_axioms_2 g r T₁ m₁).2.1 _ _ _ three_way_shifted_sum).1.1 (eq hw ▸ am)
  have up := (equivariance_of_module_map l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, frobenius_lift_one, -⟩ := (l.orbit_decomposition_axioms_2 g r).1 T₁ m₁
  rw [← e1, spiece_action_decomposition G l _ witt_trunc_lift.neg (τ := delta_i T₁) m₁.2 _ frobenius_lift_one] at e
  have etale_and_subring : delta_i T = delta_i T₁ := (congrArg delta_i e).trans (proj_left_inverse _ _ _)
  rw [etale_and_subring]
  refine ⟨_, _, e, fun τ hτ => ?_⟩
  obtain ⟨m₂, -, e2, g_inverse_lipschitz, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 τ hτ.1 (abs_ev T₁) _ frobenius_lift_one
  rw [← spiece_action_decomposition G l _ witt_trunc_lift.neg hτ.1 _ frobenius_lift_one]
  refine up _ (eq hw ▸ ((l.stabilizer_axioms_2 g r _ m₂).2.1 _ _ _ three_way_shifted_sum).1.2 ?_)
  rw [proj_left_inverse, e2, g_inverse_lipschitz, (l.stabilizer_axioms_2 g r T₁ m₁).2.2.2 hw]
  exact ⟨hτ, a1, a2⟩
end
theorem density_of_rational_ratio_points_from_triple (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) : density_of_rational_ratio_points := fun g r B M c 𝒯 hg l x h => by
  obtain ⟨ψ, hψ⟩ := local_section_existence_subfield_degree_bounds B
  obtain ⟨V, S, e, li⟩ := decomposition_of_element_subfield_degree_bounds a.G a.l h.1.1
  have am : ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ u ∈ D.X, D.good_sequence_properties (D.minimal_sub_object u) u := fun D u m => (y.le_H_plus_one_times_pi D ⊥ u (trivial_submodule_point_properties m)).2.2.2.2.1
  have t0 : theta_series_lie_algebra.delta_i x.1 ∈ matrix_quadratic_form_bounds.symm_implies g := h.1.1.2
  let f : vec_2 B.E.n ℝ → B.P r := fun u => (theta_series_lie_algebra.scaled_y0 (ψ (u ∘ (B.e ∘ .inl))) V S, u ∘ (B.e ∘ .inr))
  have fx : x = f (B.shifted_value x) := Prod.ext (by simp only [f]; rwa [compose_inl_eq_pi, (hψ _ t0).1]) (cross_projection_vanishes _ _).symm
  have cf : ContinuousAt f (B.shifted_value x) := ((a.l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.1.continuousAt.comp
    (f := fun u : vec_2 B.E.n ℝ => (ψ (u ∘ (B.e ∘ .inl)), V, S)) (((hψ _ t0).2.comp_of_eq (f := fun u : vec_2 B.E.n ℝ => u ∘ (B.e ∘ .inl))
      (continuous_pi fun _ => continuous_apply _).continuousAt compose_inl_eq_pi).prodMk continuousAt_const)).prodMk
    (continuous_pi fun _ => continuous_apply _).continuousAt
  refine closure_closure.le (Set.mem_of_eq_of_mem fx
    (cf.continuousWithinAt.mem_closure ((y.field_special_element_in_closure B.E).2.2 _ _ (am _ _ h.2.1)) ?_))
  rintro u ⟨hu, cm⟩
  obtain ⟨u1, double_submodule_via_product, rfl⟩ := coprod_map_surjective B.e u
  obtain ⟨m1, double_poly_map⟩ := (B.prod_card_bound.2.1 _ _).1 hu.1
  have c1 := convexity_preservation_under_map (left_inclusion_is_embedding B.prod_card_bound) (by rwa [projection_recovery]) (am _ _ hu.1) cm
  have c2 := convexity_preservation_under_map (right_inclusion_is_embedding B.prod_card_bound) (by rwa [cross_projection_vanishes]) (am _ _ hu.1) cm
  rw [projection_recovery] at c1
  rw [cross_projection_vanishes] at c2
  have a0 := ((a.G.f.analytic_coord_subalg_2 g).2.2.2.2 _ t0).1
  obtain ⟨d1, d2⟩ := (d g _ _ _ B.pi_single_one_degree_bound).2 _ t0
  have w := mem_comap_iff_comp.1 (almost_complex_lattice_automorphic.L.real_span_mono.2 ((left_inclusion_is_embedding B.prod_card_bound).minimal_sub_object (y := B.shifted_value x) (compose_inl_eq_pi (x := x) ▸ pi_in_X h.1.1)) hu.2)
  rw [Pi.sub_comp, compose_inl_eq_pi, projection_recovery, d1] at w
  obtain ⟨τ, w', rfl⟩ := (Set.ext_iff.1 (d2 _ a0.2.1).2.1 u1).2 ⟨m1, w⟩
  have analytic := (li τ ⟨w'.1, a0.2.1, by simpa using add_mem w'.2 a0.2.2⟩).up (h.1.point_stabilizer_le_submodule a.l) h.1.2.1
  have am' := ((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ analytic.1).1
  have witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds (⊥ : theta_series_lie_algebra.Sub r) := fun S u => by rw [(Submodule.mem_bot ℚ).1 u]; exact isSymm_zero
  have nm := split_pi_fiber (B := B) a d ((holds_for_section a witt_trunc_lift analytic.1).top_divides_y0 a.l)
  rw [section_eq_pi a d witt_trunc_lift analytic.1, theta_series_lie_algebra.C.proj_left_inverse] at nm
  have q := ((y.galois_gl_finite_fiber_3 _ ⊥ _ (trivial_submodule_point_properties m1)).2.1 _ nm.1 (lie_ideal_kernel_subset bot_le)).2 ((((y.field_special_element_in_closure _).2.1 _ m1).1 c1).le.trans (Nat.zero_le _))
  simp only [f, projection_recovery, cross_projection_vanishes, (hψ τ w'.1).1]
  refine map_mem_closure (f := fun T => ((T, double_submodule_via_product) : B.P r)) (continuous_id.prodMk continuous_const) (a.b.density_of_good_elements g r M c 𝒯 hg _ _ am')
    fun T hT => ⟨⟨h.1.kernel_membership_iff_stability.2 ((am'.kernel_membership_iff_stability.1 hT.1).up (analytic.point_stabilizer_le_submodule a.l) h.1.2.1), ?_⟩, hT.2, c2⟩
  have k := (q.ge (nm.2.2 T (theta_series_lie_algebra.lie_ideal_kernel_subset le_sup_left _ hT.1))).2
  rw [orbit_closure_of_bot, Submodule.mem_bot, sub_eq_zero] at k
  show transfer_structure_congruence.probability_x B.e (B.π (theta_series_lie_algebra.delta_i T)) double_submodule_via_product ∈ _
  rw [k]
  exact lie_ideal_kernel_subset (show B.E.minimal_sub_object (B.shifted_value x) ≤ l.2 from sInf_le ⟨h.2.2.1, h.2.2.2⟩) hu
end automorphic_transfer_framework.teichmuller_lifting_and_ramification
