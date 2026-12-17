module
public import Proofs.trdeg_valuation_lift
public import Proofs.coordinate_scaling_equiv
public import Proofs.finrank_linear_independence

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.ring_localization_derivation bounded_height_framework.graded_localization_algebra TensorProduct

variable {g M : ℕ}

theorem mvpoly_weighted_decomposition {σ R : Type} [CommSemiring R] (w : σ → ℕ)
    (φ : MvPolynomial σ R) :
    ∃ D : ℕ, φ = ∑ d ∈ Finset.range D, weightedHomogeneousComponent w d φ := by
  refine ⟨weightedTotalDegree w φ + 1, ?_⟩
  conv_lhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra h
  exact hd (weightedHomogeneousComponent_eq_zero _ φ (not_le.1 h))

def Derivation.derivation_restricts_to_subalgebra_gaussian_theta_transformations {A R K : Type} [CommRing A] [CommRing R] [CommRing K] [Algebra A K] [Algebra R K]
    (D : Derivation A K K) (h : ∀ r, D (algebraMap R K r) = 0) : Derivation R K K where
  toFun := D
  map_add' := D.map_add
  map_smul' r f := by
    show D (r • f) = r • D f
    rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem singleton_scale_divisibility (M : ℕ) (e : derivation_rank_kernel_structure g M) (j : Fin g) :
    is_polynomial_of_degree 1 (scalar_at_none g * matrix_function_in_ring {j} M e) :=
  ⟨fun τ => rational_point_lattice_term {j} M τ 0 e, fun _ => by
    simp only [pow_one]
    rfl⟩

theorem square_scale_divisibility : is_polynomial_of_degree 2 (scalar_at_none g ^ 2) :=
  ⟨fun _ => 1, fun _ => by
    simp only [mul_one]
    rfl⟩

theorem lifting_data_structure_gaussian_theta_transformations.nonvanishing_mod_proper_ideal {c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) (a₀ : derivation_rank_kernel_structure g M) {𝔪 : Ideal B} (h_ne_top_2 : 𝔪 ≠ ⊤) : ∃ t, T.null t ∉ 𝔪 := by
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  refine h_ne_top_2 (eq_top_iff.2 (T.null_span_top a₀ ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨a, -, rfl⟩
  exact cubic_diophantine_bound_for_helper_fn a

theorem lifting_data_structure_gaussian_theta_transformations.adjoin_nonvanishing_algebra_map {c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (hM : 0 < M)
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) (a₀ : derivation_rank_kernel_structure g M) {𝔪 : Ideal B} (h_ne_top_2 : 𝔪 ≠ ⊤) :
    ∃ s : Algebra.adjoin B (Set.range (algebra_map_coefficient (g := g) M)) →ₐ[B] B,
      s ⟨algebra_map_coefficient M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ ∉ 𝔪 := by
  obtain ⟨t, ht⟩ := T.nonvanishing_mod_proper_ideal a₀ h_ne_top_2
  obtain ⟨s, u, hs⟩ := T.null_stellate_factorization hM a₀ t
  refine ⟨s, fun hmem => ht ?_⟩
  rw [hs] at hmem
  simpa using 𝔪.mul_mem_left (↑u⁻¹) hmem

theorem lifting_data_structure_gaussian_theta_transformations.ring_hom_extension_to_field {c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (hM : 0 < M)
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) (a₀ : derivation_rank_kernel_structure g M) {A : Type} [Field A] (x : B →+* A) :
    ∃ e : adjoin_subalgebra B (algebra_map_coefficient (g := g) M) a₀ →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  obtain ⟨s, hs⟩ := T.adjoin_nonvanishing_algebra_map hM a₀ (RingHom.ker_ne_top x)
  exact bounded_height_framework.gaussian_theta_transformations.ring_hom_extension_to_field (algebra_map_coefficient_nonzero M) x s a₀ hs
theorem structure_data_graded_localization_algebra.smoothness_transfer_property {B K ι ν : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (hinj : Function.Injective (algebraMap B K)) {y : ι → K} (P : structure_data_graded_localization_algebra B ν g y)
    (P' : structure_data_graded_localization_algebra (fraction_subalgebra_graded_localization_algebra B K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f) (c : ι)
    (hs : Algebra.Smooth B (adjoin_subalgebra B y c)) (h : P'.kaehler_condition c) : P.kaehler_condition c :=
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 hinj
  P.deriv_preserves_vanishing (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) P' hd c hs h

namespace ConeData

variable (T : ConeData g M)

structure cone_fibration_structure (N : ℕ) (F : geometric_data_bundle T.cone.quotient_ring_2 (complex_extension_type g) g) where
  cone_fibration_equiv : F.Open ≃ Fin T.r
  den_eq : ∀ i, F.den i = T.mk_n_pair N (cone_fibration_equiv i)
  cone_equiv : F.base_type_2 ≃ derivation_rank_kernel_structure g M
  as_determinant : ∀ E, F.minor E = T.cone.quotient_mk (T.D (cone_equiv ∘ E))
  shift_reindex_equiv : F.Frame ≃ {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
  jacobian_of_up_G_h : ∀ f, F.jacobian f = T.cone.quotient_mk (T.cone.W (shift_reindex_equiv f))
  good_pair_to_element : F.Frame → F.Member → T.cone.θ
  frame_eq : ∀ f i, F.frame f i = T.cone.quotient_mk (X (.inl (good_pair_to_element f i)))
  scale_degree_bound : ∀ (d : ℕ) (G : mv_polynomial_over_mv g), is_polynomial_of_degree d G → F.scale (alg_hom_to_extension g G) = 2 ^ d * alg_hom_to_extension g G
  option_condition_2 : 0 < F.option_condition
  weight_one_2 : F.natural_number_field = 1
  fiber_dim_eq_two : F.degree_field = 2
  h_dim_eq : F.dim_nat = dimension_formula_g g

theorem algebra_map_vanishes_at_j (j : Fin g) (r : T.cone.quotient_ring_2) :
    derivation_for_index j (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) r) = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact numerator_vanishes_on_fraction_ring j _

theorem existence_of_cone_fibration (hS : hahn_series_homogeneous.nakayama_uniform_bound_statement) (hM : 0 < M) (h2 : 2 ∣ M) (ht : transcendence_degree_bound_gaussian_theta_transformations_4 g M) :
    ∃ (N : ℕ) (F : geometric_data_bundle T.cone.quotient_ring_2 (complex_extension_type g) g),
      0 < N ∧ T.N₀ ∣ N ∧ Nonempty (T.cone_fibration_structure N F) := by
  classical
  obtain ⟨N, hN, hN2, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := T.exists_tower_level_with_approximation hM h2 ht
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  obtain ⟨σ, h_y_exists, sigma_threshold, h_threshold_2⟩ := unique_threshold_index g
  choose B h_bilinear_form_2 h_bilinear_form using fun k => T.exists_bilinear_form_with_prescribed_minors hN hN2 k
  have B' := fun k => (T.nonempty_quadratic_module hN hN2 k).some
  choose P h_divides_2 hPc h_matrix_identity p_eq_maximal_ideal using fun k => (B k).exists_polynomial_with_preserved_data hM h2
  choose P' coeff_d_eq_one h_coeff_inv h_poly_preserved_data h_preserved_data using fun k => (B' k).exists_polynomial_with_preserved_data hM h2
  have h_smooth_frac := fun k => T.tower_deriv_implies_approximation hM h2 ht hN hN2 k (P' k) (coeff_d_eq_one k)
  let c₀ : derivation_rank_kernel_structure g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (derivation_rank_kernel_structure g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.quotient_ring_2, ∃ (D : ℕ) (c : ℕ → T.cone.quotient_ring_2),
      (∀ d, σ (algebraMap _ (complex_extension_type g) (c d)) = 2 ^ d * algebraMap _ (complex_extension_type g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := mvpoly_weighted_decomposition T.cone.action_2 G
    refine ⟨D, fun d => T.cone.quotient_mk (weightedHomogeneousComponent T.cone.action_2 d G),
      fun d => T.ring_hom_eigenvalue_on_weighted_homogeneous h_threshold_2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have h_deformation : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.quotient_ring_2 (T.localization_away_type N k) (T.cone.quotient_mk (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).null_span_top c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.theta_equiv.symm a, (h_bilinear_form k a).symm⟩
  obtain ⟨n, rk, L, d, N', v, l, hN', h_homogeneous_in_set, h_vf_bound, hrank, boolean_component_weight, hlm, hsplit, hind⟩ :=
    linear_independence_family_with_sigma (R := T.cone.quotient_ring_2) (K := complex_extension_type g) (ι := derivation_rank_kernel_structure g M)
      (κ := Fin T.r) (θ := T.cone.θ) hS T.algebraMap_gen_injective σ hsum (algebra_map_coefficient M)
      (algebra_map_coefficient_nonzero M) (h_y_exists M) c₀ (T.mk_n_pair N) (T.scaled_generator_nonzero hN)
      (fun a => T.cone.quotient_mk (X (.inl a)))
      (fun a => by
        have h := T.ring_hom_eigenvalue_on_weighted_homogeneous h_threshold_2 (isWeightedHomogeneous_X ℤ T.cone.action_2 (Sum.inl a))
        rwa [show T.cone.action_2 (Sum.inl a) = 1 from rfl, pow_one] at h)
      h_deformation P P' (fun k j f => by rw [coeff_d_eq_one, h_divides_2]) (fun k => by rw [h_coeff_inv, hPc]) (fun k => by rw [h_poly_preserved_data, h_matrix_identity])
      (fun k => (h_smooth_frac k).2 c₀) aeval_homogeneous_scaling_span_integrality_transcendence (fun k => (h_smooth_frac k).1) (fun k => (B k).implies_gaussian_theta_transformations_4)
      (fun k => (B' k).implies_gaussian_theta_transformations_4)
      (fun k _ h_ne_top_2 => (B' k).adjoin_nonvanishing_algebra_map hM c₀ h_ne_top_2.ne_top)
  let F : geometric_data_bundle T.cone.quotient_ring_2 (complex_extension_type g) g :=
    { base_type := derivation_rank_kernel_structure g M
      base_type_2 := derivation_rank_kernel_structure g M
      Open := Fin T.r
      monic_homogeneous_degree_condition := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := extended_domain_as_option g
      injective := T.algebraMap_gen_injective
      scale := σ
      exists_sum := hsum
      coord := algebra_map_coefficient M
      nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system := algebra_map_coefficient_nonzero M
      scale_coord_eq := h_y_exists M
      origin := c₀
      den := T.mk_n_pair N
      den_ne_zero := T.scaled_generator_nonzero hN
      scale_den_power_two := fun k => ⟨4 ^ g, T.ring_hom_eigenvalue_on_weighted_homogeneous h_threshold_2 (by
        simpa using (isWeightedHomogeneous_C T.cone.action_2 (N : ℤ)).mul (T.weighted_homog k))⟩
      deriv := fun j => Derivation.derivation_restricts_to_subalgebra_gaussian_theta_transformations (derivation_for_index j) (T.algebra_map_vanishes_at_j j)
      grading_map := evaluation_via_monomial_map M
      volume := scaled_squared_generator g T.c
      minor := fun E => T.cone.quotient_mk (T.D E)
      natural_number_field := 1
      degree_field := 2
      scale_commutes_deriv := sigma_threshold
      scale_power_relation := fun e j => h_threshold_2 1 _ (singleton_scale_divisibility M e j)
      scale_volume_eq := by
        rw [scaled_squared_generator, map_mul, map_natCast, h_threshold_2 2 _ square_scale_divisibility]
        ring
      graded_localization := P
      deriv_eq_2 := h_divides_2
      h_invariant := hPc
      volume_eq := h_matrix_identity
      minor_eq := fun k E => by rw [p_eq_maximal_ideal]; exact h_bilinear_form_2 k E
      smooth := aeval_homogeneous_scaling_span_integrality_transcendence
      faithful := fun k a => structure_data_graded_localization_algebra.smoothness_transfer_property Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [coeff_d_eq_one, h_divides_2]) a (aeval_homogeneous_scaling_span_integrality_transcendence k a) ((h_smooth_frac k).2 a)
      cohomology_at_zero := fun k => (B k).implies_gaussian_theta_transformations_4
      order := n
      pull_zero := h_homogeneous_in_set
      rank := rk
      projective := h_vf_bound
      finrank_eq := hrank
      witt_vector_coefficient_evaluation := v
      helper_composition_qt := d
      forall_l_gamma := boolean_component_weight
      form := l
      form_eq := hlm
      span_decomposition := hsplit
      option_condition := N'
      independent := hind
      exists_point := fun k _ _ x => (B k).ring_hom_extension_to_field hM c₀ x
      frame := fun f i => T.cone.quotient_mk (X (.inl (T.theta_equiv.symm (T.phi_equiv_frame f.1 i))))
      jacobian := fun f => T.cone.quotient_mk (T.cone.W f.1)
      dim_nat := dimension_formula_g g
      scale_frame_eq := fun f i => by
        have h := T.ring_hom_eigenvalue_on_weighted_homogeneous h_threshold_2 (isWeightedHomogeneous_X ℤ T.cone.action_2 (Sum.inl (T.theta_equiv.symm (T.phi_equiv_frame f.1 i))))
        rwa [show T.cone.action_2 (Sum.inl (T.theta_equiv.symm (T.phi_equiv_frame f.1 i))) = 1 from rfl, pow_one] at h
      scale_jacobian_eq := fun f => by
        have h := T.ring_hom_eigenvalue_on_weighted_homogeneous h_threshold_2 (T.cone.is_weighted_homogeneous_2 f.1)
        rwa [T.k₁_eq] at h
      formally_smooth_2 := fun k => T.formally_smooth_over_int hN hN₀ k
      comm_ring_polynomial_derivative_structure := fun k f => Classical.choice (T.nonempty_localization_at_cone_element hN hN₀ k f.2) }
  exact ⟨N, F, hN, hN₀, ⟨{
    cone_fibration_equiv := Equiv.refl _
    den_eq := fun _ => rfl
    cone_equiv := Equiv.refl _
    as_determinant := fun _ => rfl
    shift_reindex_equiv := Equiv.refl _
    jacobian_of_up_G_h := fun _ => rfl
    good_pair_to_element := fun f i => T.theta_equiv.symm (T.phi_equiv_frame f.1 i)
    frame_eq := fun _ _ => rfl
    scale_degree_bound := h_threshold_2
    option_condition_2 := hN'
    weight_one_2 := rfl
    fiber_dim_eq_two := rfl
    h_dim_eq := rfl }⟩⟩

end ConeData

end bounded_height_framework.gaussian_theta_transformations
