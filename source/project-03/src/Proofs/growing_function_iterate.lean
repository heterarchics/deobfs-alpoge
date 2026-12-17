module
public import Proofs.growing_func_iteration
public import Proofs.frame_cofactor_identities

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.graded_localization_algebra bounded_height_framework.ring_localization_derivation bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift Fintype
open scoped Nat

namespace lift_preserves_bounded_module

variable {g M : ℕ}

private theorem growing_func_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem iterate_growing_func_geq_id {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (growing_func_lower_bound hG _))

private theorem iterate_growing_func_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact iterate_growing_func_geq_id hG k _

private theorem growing_func_dominates_product {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {r a : ℕ} (h : r ≤ a) : r * a ≤ G a :=
  calc r * a ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem growing_func_dominates_power {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {s n : ℕ} (h : s ≤ n) : s ^ n ≤ G n :=
  calc s ^ n ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem factorial_pow_divides_factorial (a r : ℕ) : a ! ^ r ∣ (r * a)! := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem card_subset_frame : card (derivation_rank_kernel_structure g M) ≤ card (Frame g M) := by
  classical
  simp only [Frame, Fintype.card_fun, Fintype.card_option]
  exact Nat.le_self_pow (by omega) _

private theorem aeval_quotient_eq_quotient_mk {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) (F : MvPolynomial σ ℤ) :
    aeval (fun l => Ideal.Quotient.mk I (X l)) F = Ideal.Quotient.mk I F := by
  have h : (aeval (fun l => Ideal.Quotient.mk I (X l)) : MvPolynomial σ ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
    MvPolynomial.algHom_ext fun l => by rw [aeval_X]; rfl
  exact DFunLike.congr_fun h F


end lift_preserves_bounded_module

open lift_preserves_bounded_module

public theorem main_theorem_39 : lift_preserves_bounded_module := by
  classical
  intro G G' hGG' hA hV g M s T R U hL hs hR hU
  have hG : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  obtain ⟨-, hM, h4, -, ht, -⟩ := id hL
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have hsucc : ∀ i, G^[i + 1] s = G (G^[i] s) := fun i => Function.iterate_succ_apply' G i s
  have hle' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi => (iterate_growing_func_monotone hG hi s).trans (hGG'.2 s)
  have h_pos_zero_two := hs.level
  set N := (G^[25] s)!
  have valuation_bound_submodule_2 : 0 < N := Nat.factorial_pos _
  have hsG : s + 2 ≤ G^[25] s :=
    (growing_func_lower_bound hG s).trans (by simpa using iterate_growing_func_monotone hG (show 1 ≤ 25 by norm_num) s)
  have hN2 : 2 * T.N₀ ∣ N := by
    have h1 : 2 * T.N₀ ∣ s ! * 2 ! := by
      rw [mul_comm]
      exact mul_dvd_mul hs.lattice_bounds_conjunction.2.2.2.2 (by simp [Nat.factorial])
    exact h1.trans ((Nat.factorial_mul_factorial_dvd_factorial_add s 2).trans (Nat.factorial_dvd_factorial hsG))
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  have h_det_nonzero : (G^[10] s)! ∣ N := Nat.factorial_dvd_factorial (iterate_growing_func_monotone hG (by norm_num) s)
  have upper_block_eq : (G^[25] s)! ∣ N := dvd_rfl
  have pow_le_house_pow : T.c ∣ N := Nat.dvd_factorial T.quadratic_constant_positive (hs.lattice_bounds_conjunction.1.trans (by omega))
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ k, smooth_at_all_points (T.localization_away_type N k) (algebra_map_coefficient (g := g) M) :=
    fun k => iterated_factorial_divisibility_result hG hA hL hs valuation_bound_submodule_2 h_det_nonzero k
  obtain ⟨σ, h_y_exists, sigma_threshold, h_threshold_2⟩ := unique_threshold_index g
  choose B h_bilinear_form_2 h_bilinear_form using fun k => T.exists_bilinear_form_with_prescribed_minors valuation_bound_submodule_2 hN2 k
  have B' := fun k => (T.nonempty_quadratic_module valuation_bound_submodule_2 hN2 k).some
  choose P h_divides_2 hPc h_matrix_identity p_eq_maximal_ideal using fun k => (B k).exists_polynomial_with_preserved_data hM h2
  choose P' coeff_d_eq_one h_coeff_inv h_poly_preserved_data h_preserved_data using fun k => (B' k).exists_polynomial_with_preserved_data hM h2
  have h_smooth_frac := fun k => T.tower_deriv_implies_approximation hM h2 ht valuation_bound_submodule_2 hN2 k (P' k) (coeff_d_eq_one k)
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
  let w : T.cone.θ ⊕ T.cone.η → T.cone.quotient_ring_2 := fun l => T.cone.quotient_mk (X l)
  have h_aeval_eq_map : ∀ F, aeval w F = T.cone.quotient_mk F := aeval_quotient_eq_quotient_mk T.cone.I
  have hw : Function.Surjective (aeval w : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] T.cone.quotient_ring_2) :=
    fun r => by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨F, h_aeval_eq_map F⟩
  have log_height_upper_bound_height_bounds_and_monotonicity : bounded_sized_family s (Sum.elim (fun l => algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (w l))
      (algebra_map_coefficient (g := g) M)) := hs.sized
  have hκ : card (Fin T.r) ≤ s := by
    rw [Fintype.card_fin]
    exact hs.lattice_bounds_conjunction.2.1
  have hH : ∀ k, main_estimates_and_descent s (T.ch k) := hs.triple_from_pair.2.2.1
  have h_alg_indep_apply : ∀ k, aeval w (T.ch k) ≠ 0 := fun k h =>
    T.h_not_in_cone k (Ideal.Quotient.eq_zero_iff_mem.1 ((h_aeval_eq_map _).symm.trans h))
  have h_sum_le_height : ∀ m k, T.mk_n_pair m k = (m : T.cone.quotient_ring_2) * aeval w (T.ch k) := fun m k => by
    rw [h_aeval_eq_map]
    show Ideal.Quotient.mk T.cone.I (C (m : ℤ) * T.ch k) = _
    rw [map_mul, map_natCast C, map_natCast]
  have hD : ∀ k, T.mk_n_pair N k = (N : T.cone.quotient_ring_2) * aeval w (T.ch k) := h_sum_le_height N
  have h_homogeneous_in_set := fun k => valuation_kernel_bound T.algebraMap_gen_injective w hw (algebra_map_coefficient (g := g) M)
    (algebra_map_coefficient_nonzero M) hG hA log_height_upper_bound_height_bounds_and_monotonicity hκ T.ch hH h_alg_indep_apply valuation_bound_submodule_2 h_det_nonzero (T.mk_n_pair N) hD hV
    (fun k => (B k).implies_gaussian_theta_transformations_4) aeval_homogeneous_scaling_span_integrality_transcendence k
  have h_noetherian_adjoin : ∀ k, IsNoetherianRing (T.localization_away_type N k) := fun k => by
    have := T.is_localization_away valuation_bound_submodule_2 k
    exact IsLocalization.isNoetherianRing (Submonoid.powers (T.mk_n_pair N k)) _ inferInstance
  have h_vf_bound := fun k m (hm : G^[20] s ≤ m) =>
    haveI := h_noetherian_adjoin k
    projective_from_smooth_ker_condition (algebra_map_coefficient_nonzero M) (B k).implies_gaussian_theta_transformations_4 (aeval_homogeneous_scaling_span_integrality_transcendence k)
      fun B' _ _ => h_homogeneous_in_set k B' 0 m hm
  have : IsDomain T.cone.quotient_ring_2 := Function.Injective.isDomain _ T.algebraMap_gen_injective
  have hpos := finrank_positive_nonzero_element T.algebraMap_gen_injective c₀ (algebra_map_coefficient_nonzero M c₀) (G^[20] s)
  have hr := fun k => (finrank_preserved_under_injective_map (y := algebra_map_coefficient (g := g) M) (m := G^[20] s)
    T.algebraMap_gen_injective (T.scaled_generator_nonzero valuation_bound_submodule_2 k)).trans (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
  have hcard : card (derivation_rank_kernel_structure g M) ≤ s := card_subset_frame.trans (by omega)
  have hrank : Module.finrank T.cone.quotient_ring_2 (span_power T.cone.quotient_ring_2 (algebra_map_coefficient (g := g) M) (G^[20] s)) - 1
      ≤ G' s := by
    have h1 := finrank_bound_by_card_pow_n (B := T.cone.quotient_ring_2) (algebra_map_coefficient (g := g) M) (G^[20] s)
    have h2 : card (derivation_rank_kernel_structure g M) ^ G^[20] s ≤ G^[21] s := by
      rw [hsucc 20]
      exact (Nat.pow_le_pow_left hcard _).trans (growing_func_dominates_power hG (iterate_growing_func_geq_id hG 20 s))
    have h3 := hle' 21 (by norm_num)
    omega
  have hwt : ∀ l, T.cone.action_2 l ≤ s := fun l => by
    cases l with
    | inl a =>
      show 1 ≤ s
      omega
    | inr y => exact hs.weight y
  have hgr : ∀ F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, aeval w F = 0 →
      ∀ d, aeval w (weightedHomogeneousComponent T.cone.action_2 d F) = 0 := fun F hF d => by
    rw [h_aeval_eq_map] at hF ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.2 (T.cone.cohomology_at_zero F (Ideal.Quotient.eq_zero_iff_mem.1 hF) d)
  have h_pow_le_pow_9 : G^[20] s + 2 ≤ G^[21] s := by
    rw [hsucc 20]
    exact growing_func_lower_bound hG _
  obtain ⟨L, d, V, l, h_decomposition, hds, h_decomp_component, h_l_in_v, hls⟩ := main_module_decomposition T.algebraMap_gen_injective w hw
    (algebra_map_coefficient (g := g) M) (algebra_map_coefficient_nonzero M) hG hA log_height_upper_bound_height_bounds_and_monotonicity hκ T.ch hH h_alg_indep_apply valuation_bound_submodule_2 upper_block_eq (T.mk_n_pair N) hD
    T.cone.action_2 hwt hgr σ (fun l => T.ring_hom_eigenvalue_on_weighted_homogeneous h_threshold_2 (isWeightedHomogeneous_X ℤ T.cone.action_2 l)) (h_y_exists M)
    (t := Sum.inl) (fun _ => rfl) h_deformation (G^[20] s + 2) h_pow_le_pow_9 (fun k => h_vf_bound k (G^[20] s + 2) (by omega))
  have h21 : G^[20] s ≤ G^[21] s := iterate_growing_func_monotone hG (by norm_num) s
  choose option_condition h_lift_11 h_lift_condition ht_result using fun k => main_existence_theorem_simultaneous_vanishing_lift_3 T.algebraMap_gen_injective w hw
    (algebra_map_coefficient (g := g) M) (algebra_map_coefficient_nonzero M) hG hA log_height_upper_bound_height_bounds_and_monotonicity hκ T.ch hH h_alg_indep_apply valuation_bound_submodule_2 h_det_nonzero (T.mk_n_pair N) hD dvd_rfl k
    (by omega) hcard (P k) (P' k) (fun j f => by rw [coeff_d_eq_one, h_divides_2]) (by rw [h_coeff_inv, hPc]) (by rw [h_poly_preserved_data, h_matrix_identity]) c₀ ((h_smooth_frac k).2 c₀)
    (h_smooth_frac k).1 (B' k).implies_gaussian_theta_transformations_4 (fun _ h_ne_top_2 => (B' k).adjoin_nonvanishing_algebra_map hM c₀ h_ne_top_2.ne_top) (h_homogeneous_in_set k)
    (h_vf_bound k _ le_rfl) (hr k) (l k) V h_decomposition (fun j γ => (h_decomp_component j γ).1) (h_l_in_v k) (hls k) fun E j β => by
      obtain ⟨C, e, m', hC, he, hm0, h_half_dim, q_exists⟩ := main_existence_bound_theorem_simultaneous_vanishing_lift hG hA hL hs valuation_bound_submodule_2 h_det_nonzero k (P k)
        (h_divides_2 k) (hPc k) (h_matrix_identity k) c₀ (G^[20] s) h21 E j β
      refine ⟨C, e, m', hC, he, hm0, h_half_dim, ?_⟩
      refine (congrArg (fun x : T.cone.quotient_ring_2 => algebraMap T.cone.quotient_ring_2 (complex_extension_type g) x ^ e *
        (algebra_map_coefficient M c₀ ^ (G^[20] s + 2) * (P k).field E j (finsupp_single_sum (algebra_map_coefficient (g := g) M) β /
          algebra_map_coefficient M c₀ ^ G^[20] s))) (h_sum_le_height m' k).symm).trans (q_exists.trans (Finset.sum_congr rfl fun γ _ => ?_))
      exact congrArg (fun x : T.cone.quotient_ring_2 => algebraMap T.cone.quotient_ring_2 (complex_extension_type g) x *
        finsupp_single_sum (algebra_map_coefficient (g := g) M) γ) (h_aeval_eq_map (C γ)).symm
  have h_prod_dvd : ∏ k, option_condition k ∣ (G' s)! := by
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => h_lift_condition k).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (factorial_pow_divides_factorial _ _).trans (Nat.factorial_dvd_factorial ?_)
    have h1 : T.r ≤ G^[60] s := hs.lattice_bounds_conjunction.2.1.trans (iterate_growing_func_geq_id hG 60 s)
    have h2 := hle' 61 (by norm_num)
    rw [hsucc 60] at h2
    exact (growing_func_dominates_product hG h1).trans h2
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
      den_ne_zero := T.scaled_generator_nonzero valuation_bound_submodule_2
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
      order := G^[20] s
      pull_zero := h_homogeneous_in_set
      rank := Module.finrank T.cone.quotient_ring_2 (span_power T.cone.quotient_ring_2 (algebra_map_coefficient (g := g) M) (G^[20] s)) - 1
      projective := fun k => h_vf_bound k _ le_rfl
      finrank_eq := hr
      witt_vector_coefficient_evaluation := fun j γ => T.cone.quotient_mk (V j γ)
      helper_composition_qt := d
      forall_l_gamma := fun j γ => T.ring_hom_eigenvalue_on_weighted_homogeneous h_threshold_2 (h_decomp_component j γ).2
      form := l
      form_eq := fun k j γ => (h_l_in_v k j γ).trans (congrArg _ (h_aeval_eq_map _))
      span_decomposition := hls
      option_condition := ∏ k, option_condition k
      independent := fun k A _ x hx => ht_result k A x fun h0 => hx (by
        rw [Nat.cast_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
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
      formally_smooth_2 := fun k => T.formally_smooth_over_int valuation_bound_submodule_2 hN₀ k
      comm_ring_polynomial_derivative_structure := fun k f => Classical.choice (T.nonempty_localization_at_cone_element valuation_bound_submodule_2 hN₀ k f.2) }
  refine ⟨N, F, Subtype.val, hN₀, Nat.factorial_dvd_factorial (hle' 25 (by norm_num)), h_prod_dvd, hrank,
    hds.trans (hle' 40 (by norm_num)), hcard, fun a => ⟨a, rfl⟩, ⟨{
      cone_fibration_equiv := Equiv.refl _
      den_eq := fun _ => rfl
      cone_equiv := Equiv.refl _
      as_determinant := fun _ => rfl
      shift_reindex_equiv := Equiv.refl _
      jacobian_of_up_G_h := fun _ => rfl
      good_pair_to_element := fun f i => T.theta_equiv.symm (T.phi_equiv_frame f.1 i)
      frame_eq := fun _ _ => rfl
      scale_degree_bound := h_threshold_2
      option_condition_2 := (Finset.prod_pos fun k _ => h_lift_11 k : 0 < ∏ k, option_condition k)
      weight_one_2 := rfl
      fiber_dim_eq_two := rfl
      h_dim_eq := rfl }⟩, rfl, fun _ => rfl, fun f i => ?_⟩
  obtain ⟨v, d, hfr, hch, hdiff, hcov, hri⟩ := lift_preserves_bounded_module.main_existence_theorem_frame_derivation_cofactor_identities T hM h2 valuation_bound_submodule_2 hN2 pow_le_house_pow hR U c₀ f.1 i
  exact ⟨v, d, hfr, hch, hdiff, hcov, hri⟩


end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
