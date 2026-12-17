module
public import Proofs.global_covering_bounds
public import Proofs.valuation_approximation_transcendental
public import Proofs.valuation_approximation_lift

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem Frame.frame_polynomial_evaluation_bound {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.frame_condition_D 1 y) {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) : η.frame_condition_D D (aeval y Q) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine Frame.valuation_finset_sum_Frame _ fun i hi => ((hy.pow i).mono ?_).smul _
  rw [mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem root_of_monic_with_integral_coeffs_is_integral_linear_recurrence_and_polynomial_bounds {K R : Type} [Field K] [CommRing R] [Algebra R K] {p : K[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {u : K} (hu : p.eval₂ (RingHom.id K) u = 0) :
    IsIntegral R u := by
  obtain ⟨q, hq, -, int_to_mv_polynomial_map⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R K) K)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hu
  exact isIntegral_trans u ⟨q, int_to_mv_polynomial_map, hu⟩

private theorem Frame.frame_root_condition {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}
    {D : ℕ} {u : K} {p : K[X]} (hp : p.Monic) (hu : p.eval u = 0)
    (hc : ∀ j, η.frame_condition_D ((p.natDegree - j) * D) (p.coeff j)) : η.frame_condition_D D u := by
  refine ⟨root_of_monic_with_integral_coeffs_is_integral_linear_recurrence_and_polynomial_bounds hp (fun i => (hc i).1) hu, ?_⟩
  have bounded_integral_power_and_root : (p.scaleRoots (η.T⁻¹ ^ D)).eval₂ (RingHom.id K) (η.T⁻¹ ^ D * u) = 0 :=
    scaleRoots_eval₂_eq_zero (RingHom.id K) hu
  rw [div_eq_inv_mul, ← inv_pow]
  refine root_of_monic_with_integral_coeffs_is_integral_linear_recurrence_and_polynomial_bounds ((monic_scaleRoots_iff _).2 hp) (fun i => ?_) bounded_integral_power_and_root
  rw [coeff_scaleRoots, ← pow_mul, inv_pow, ← div_eq_mul_inv, Nat.mul_comm D]
  exact (hc i).2

private theorem aeval_aeval_eq_map_eval {F K : Type} [CommRing F] [CommRing K] [Algebra F K] (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = (P.map (aeval x).toRingHom).eval y := by
  rw [eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem finite_place_valuation_bound_linear_recurrence_and_polynomial_bounds {F : Type} [Field F] [NumberField F] {l : HeightOneSpectrum (𝓞 F)}
    {c : F} (h : (FinitePlace.mk l).1 c ≤ 1) : l.valuation F c ≤ 1 := by
  have h' : (FinitePlace.mk l) c ≤ 1 := h
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding] at h'
  exact (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)).1
    (by rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'; exact_mod_cast h')

private theorem nat_degree_bound_by_index_card {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (r : gowers_sphere_energy_bounds ι → R)
    (v : pair_with_distinct_indices ι) : (pair_polynomial_construction r v).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.card_univ.symm, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun m _ => ?_
  unfold tree_data_witt_verschiebung_filtration_2.branch_polynomial_from_map
  split_ifs
  · exact natDegree_X_sub_C_le _
  · compute_degree

private theorem Frame.frame_evaluates_algebra_map {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} (D : ℕ)
    (c : F) : η.frame_condition_D D (algebraMap F K c) := by
  simpa using Frame.valuation_polynomial_eval (η := η) (Q := Polynomial.C c) ((natDegree_C c).le.trans (Nat.zero_le D))

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} (C : global_covering_structure la X e)

theorem equals_sigma_times (η : s.extended_vertex_type) : (C.build_frame η).intermediate_bound = s.σ.degree_param_map_ring_hom_group * s.weight_map_extended_vertex_fiber_types η :=
  C.finrank_of_adjoin_eta η

theorem le_sigma_times_beta_d (η : s.extended_vertex_type) : (C.build_frame η).intermediate_bound ≤ s.σ.degree_param_map_ring_hom_group * s.β.d := by
  rw [C.equals_sigma_times]
  refine Nat.mul_le_mul_left _ ?_
  rcases η with c | v
  · exact s.β.d_pos
  · exact le_rfl

private theorem pi_monic_degree_eq_beta_d : C.π.Monic ∧ C.π.natDegree = s.β.d := by
  have hn : C.π.natDegree = s.β.d :=
    natDegree_eq_of_le_of_coeff_ne_zero C.monic.2 (by rw [C.monic.1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hn, C.monic.1], hn⟩

private theorem one_perturbed_var_map_bounds_2 (η : s.extended_vertex_type) : (C.build_frame η).frame_condition_D 1 (C.eval_at_gamma (s.vertex_projection η)) := by
  rcases η with c | w
  · have h := Frame.valuation_polynomial_eval (η := C.build_frame (.inl c)) (Q := Polynomial.X) natDegree_X_le
    rw [aeval_X] at h
    exact h
  set T := (C.build_frame (.inr w)).T
  set x := C.eval_at_gamma s.σ.base_point_of_sigma
  set a := C.a w.1.2.1
  set c := C.a w.1.2.2 - C.a w.1.2.1
  have hc : algebraMap X.F X.K c ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne (Ne.symm w.2.1)))
  have hT : T = (aeval x C.π - algebraMap X.F X.K a) / algebraMap X.F X.K c := rfl
  obtain ⟨hm, hn⟩ := C.pi_monic_degree_eq_beta_d
  have hlt : (Polynomial.C (algebraMap X.F X.K c * T + algebraMap X.F X.K a)).natDegree < (C.π.map (algebraMap X.F X.K)).natDegree := by
    rw [natDegree_C, hm.natDegree_map, hn]
    exact s.β.d_pos
  have total_coeff_degree := natDegree_sub_eq_left_of_natDegree_lt hlt
  refine Frame.frame_root_condition (u := x) ((hm.map _).sub_of_left (degree_lt_degree hlt)) ?_ fun j => ?_
  · rw [eval_sub, eval_map, eval_C, ← aeval_def, hT, mul_div_cancel₀ _ hc]
    ring
  · rw [total_coeff_degree, hm.natDegree_map, hn, mul_one, coeff_sub, coeff_map, coeff_C]
    split_ifs with hj
    · subst hj
      have h1 : (C.build_frame (.inr w)).frame_condition_D 1 (aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X)) :=
        Frame.valuation_polynomial_eval (by compute_degree!)
      have he : aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X) =
          algebraMap X.F X.K (C.π.coeff 0) - (algebraMap X.F X.K c * T + algebraMap X.F X.K a) := by
        simp only [map_sub, map_mul, aeval_C, aeval_X]
        ring
      rw [← he]
      exact h1.mono (by have := s.β.d_pos; omega)
    · rw [sub_zero]
      exact Frame.frame_evaluates_algebra_map _ _

theorem one_perturbed_var_map_bounds_3 (η : s.extended_vertex_type) : (C.build_frame η).frame_condition_D 1 (C.eval2_at_gamma (s.vertex_projection η)) := by
  have hx := C.one_perturbed_var_map_bounds_2 η
  have intertwining_structured_decomposition_partition_3 := (C.affine_open_contains_evaluation_range (s.vertex_projection η)).poly_c_g_satisfies_condition
  have hd := (C.affine_open_contains_evaluation_range (s.vertex_projection η)).good_polynomial_divisibility s.σ.two_le
  have hn := (C.affine_open_contains_evaluation_range (s.vertex_projection η)).nat_degree_equals_A_degree s.σ.two_le
  refine Frame.frame_root_condition
    (p := (C.G (s.vertex_projection η)).map (aeval (C.eval_at_gamma (s.vertex_projection η))).toRingHom) (intertwining_structured_decomposition_partition_3.monic.map _) ?_ fun j => ?_
  · rw [← aeval_aeval_eq_map_eval]
    exact intertwining_structured_decomposition_partition_3.aeval_eq_zero
  · rw [intertwining_structured_decomposition_partition_3.monic.natDegree_map, coeff_map, hn, mul_one]
    exact Frame.frame_polynomial_evaluation_bound hx (hd.coeff_natDegree_bound_linear_recurrence_and_polynomial_bounds j)

theorem sigma_perturbed_var_map_bounds (η : s.extended_vertex_type) : (C.build_frame η).frame_condition_D s.auxiliary_degree_sq_plus_r (C.zeta_map η) := by
  rcases η with c | w
  · have hd := ((C.affine_open_contains_evaluation_range c).good_polynomial_divisibility s.σ.two_le).bounded_poly_derivative
    have hp : (C.build_frame (.inl c)).frame_condition_D (8 * s.σ.g - 8 - 1) (C.derivative_aeval_at_gamma c) :=
      Frame.valuation_bivariate_eval (C.one_perturbed_var_map_bounds_3 (.inl c)) hd
    refine (hp.pow s.σ.degree_param_map_ring_hom_group).mono ?_
    unfold graph_data_with_weight_condition.auxiliary_degree_sq_plus_r hyperbolic_graph_data.degree_param_map_ring_hom_group
    rw [sq]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)
  · refine Frame.valuation_polynomial_eval ((nat_degree_bound_by_index_card _ w).trans ?_)
    rw [Fintype.card_fin]
    exact Nat.le_add_left _ _

theorem in_perturbed_var_map_bounds {l : HeightOneSpectrum (𝓞 X.F)} {η : s.extended_vertex_type}
    (hη : η ∈ lift_index_set_to_sum (C.height_one_index_set l)) : C.zeta_map η ∈ (C.build_frame η).padic_integral_closure l := by
  obtain ⟨w, hw, rfl⟩ := hη
  have hC (c : X.F) (hc : l.valuation X.F c ≤ 1) : Polynomial.C c ∈ lifts (l.valuation X.F).integer.subtype :=
    (mem_lifts _).2 ⟨Polynomial.C ⟨c, hc⟩, by simp⟩
  have hL : pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple C.a) w ∈ lifts (l.valuation X.F).integer.subtype := by
    refine Subsemiring.prod_mem _ fun m _ => ?_
    unfold tree_data_witt_verschiebung_filtration_2.branch_polynomial_from_map
    split_ifs with hm
    · rw [sub_eq_add_neg, ← C_neg]
      refine add_mem (X_mem_lifts _) (hC _ ?_)
      rw [Valuation.map_neg]
      exact finite_place_valuation_bound_linear_recurrence_and_polynomial_bounds (hw.2.2.2.1 m hm).2
    · rw [sub_eq_add_neg, ← neg_mul, ← C_neg]
      refine add_mem (one_mem _) (mul_mem (hC _ ?_) (X_mem_lifts _))
      rw [Valuation.map_neg]
      exact finite_place_valuation_bound_linear_recurrence_and_polynomial_bounds (hw.2.2.2.2 m hm).2
  refine Frame.aeval_of_integral_poly_in_integral_extension (η := C.build_frame (.inr w)) fun i => ?_
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hL
  rw [← hq, coeff_map]
  exact (q.coeff i).2

theorem bound_beta_r_plus_two {v : InfinitePlace X.F} {η : s.extended_vertex_type} (hη : η ∈ lift_index_set_to_sum (C.infinite_place_index_set v))
    (B : ℕ) : (C.build_frame η).matrix_max_abs_entry v B (C.zeta_map η) ≤ (s.β.r + 2) ^ s.β.r := by
  obtain ⟨w, hw, rfl⟩ := hη
  obtain ⟨φ, hφ, he⟩ := (C.build_frame (.inr w)).frame_sup_norm_attained (v := v) (B := B) (C.zeta_map (.inr w))
  obtain ⟨j, -, hφ1, h_phi_zero⟩ := Set.mem_iUnion₂.mp hφ
  have hc (c : X.F) : φ (algebraMap X.F X.K c) = v.embedding c := RingHom.congr_fun hφ1 c
  have hb (q : gowers_sphere_energy_bounds (Fin s.β.r)) (hq : q ∈ C.infinite_place_index_set v) : v (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple C.a q) ≤ s.β.r + 1 := by
    have h := hq.2
    rw [Fintype.card_fin] at h
    exact h
  rw [he]
  change ‖φ (aeval (C.build_frame (.inr w)).T (pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple C.a) w))‖ ≤ _
  rw [pair_polynomial_construction, tree_data_witt_verschiebung_filtration_2.teichmuller_polynomial, map_prod, map_prod, norm_prod]
  calc _ ≤ ∏ _m : Fin s.β.r, ((s.β.r : ℝ) + 2) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
    _ = _ := by simp
  have hn := liouville_fractional_sequence_bounded j
  unfold tree_data_witt_verschiebung_filtration_2.branch_polynomial_from_map
  split_ifs with hm
  · rw [map_sub, aeval_X, aeval_C, map_sub, h_phi_zero, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [InfinitePlace.norm_embedding_eq]
    linarith [hb _ (hw.2.2.2.1 m hm)]
  · rw [map_sub, map_one, map_mul, aeval_X, aeval_C, map_sub, map_one, map_mul, h_phi_zero, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, InfinitePlace.norm_embedding_eq]
    have := mul_le_mul (hb _ (hw.2.2.2.2 m hm)) hn (norm_nonneg _) (by positivity)
    linarith

private theorem eval_or_aeval_zero_dichotomy (w : pair_with_distinct_indices (Fin s.β.r)) (P : place_type_measure_minkowski_constructions X.convex_closure X.L)
    (hP : P.1 (algebraMap X.K X.L (C.build_frame (.inr w)).T) ≤ 1) :
    P.valuation_log_val (algebraMap X.K X.L (C.build_frame (.inr w)).T -
        algebraMap X.convex_closure X.L (P.ev (algebraMap X.K X.L (C.build_frame (.inr w)).T))) = 1 ∨
      aeval (P.ev (algebraMap X.K X.L (C.build_frame (.inr w)).T)) (pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple C.a) w) = 0 := by
  set x := C.eval_at_gamma s.σ.base_point_of_sigma
  set tower_monotone_upper := algebraMap X.K X.L (C.build_frame (.inr w)).T
  set t := algebraMap X.K X.L (aeval x C.π)
  set ι := algebraMap X.convex_closure X.L
  set κ := algebraMap X.F X.convex_closure
  set i₀ := w.1.2.1
  set j₀ := w.1.2.2
  have eval2_homogeneous_scaling_compatible_embedding_lifting (z : X.F) : algebraMap X.K X.L (algebraMap X.F X.K z) = ι (κ z) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have kernel_nonzero (i j : Fin s.β.r) (h : i ≠ j) : κ (C.a i - C.a j) ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne h))
  have hc : ι (κ (C.a j₀ - C.a i₀)) ≠ 0 := (_root_.map_ne_zero _).2 (kernel_nonzero _ _ (Ne.symm w.2.1))
  have hT : tower_monotone_upper = (t - ι (κ (C.a i₀))) / ι (κ (C.a j₀ - C.a i₀)) := by
    change algebraMap X.K X.L ((aeval x C.π - algebraMap X.F X.K (C.a i₀)) /
      algebraMap X.F X.K (C.a j₀ - C.a i₀)) = _
    rw [map_div₀, map_sub, eval2_homogeneous_scaling_compatible_embedding_lifting, eval2_homogeneous_scaling_compatible_embedding_lifting]
  have hconst (z : X.convex_closure) : P.1 (ι z) ≤ 1 := (P.valuation_le_one_implies_int_val_nonneg _).1 (by rw [P.valuation_base_field_trivial])
  have ht : t = ι (κ (C.a j₀ - C.a i₀)) * tower_monotone_upper + ι (κ (C.a i₀)) := by
    rw [hT, mul_div_cancel₀ _ hc]
    ring
  have htP : P.1 t ≤ 1 := by
    rw [ht]
    exact P.1.map_add_le ((map_mul P.1 _ _).trans_le (mul_le_one' (hconst _) hP)) (hconst _)
  have hx : P.1 (algebraMap X.K X.L x) ≤ 1 := by
    obtain ⟨hm, hn⟩ := C.pi_monic_degree_eq_beta_d
    have hlt : (Polynomial.C (Polynomial.X : X.convex_closure[X])).natDegree < ((C.π.map κ).map Polynomial.C).natDegree := by
      rw [natDegree_C, (hm.map κ).natDegree_map, hm.natDegree_map, hn]
      exact s.β.d_pos
    refine valuation_y_bound_from_monic_poly P (x := t) (((hm.map κ).map _).sub_of_left (degree_lt_degree hlt)) ?_ htP
    have hr : ((aeval t).toRingHom.comp Polynomial.C).comp κ = algebraMap X.F X.L := by
      ext z
      simp [κ, ← IsScalarTower.algebraMap_apply]
    rw [aeval_aeval_eq_map_eval, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hr, Polynomial.map_C,
      eval_sub, eval_map, eval_C, ← aeval_def, aeval_algebraMap_apply]
    simp [t]
  have v_le_bound_expr : tower_monotone_upper - ι ((P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀)) = ι (κ (C.a j₀ - C.a i₀))⁻¹ * (t - ι (P.ev t)) := by
    simp only [hT, map_div₀, map_sub, map_inv₀]
    field_simp
    ring
  have homogeneous_form_eval_diophantine_approximation_main_2 : P.ev tower_monotone_upper = (P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀) := by
    refine P.ev_eq_section_hom ?_
    rw [v_le_bound_expr, map_mul]
    exact (mul_le_of_le_one_left' (hconst _)).trans_lt (P.ring_hom_to_spec_construction htP)
  by_cases hb : ∃ i, P.ev t = κ (C.a i)
  · right
    obtain ⟨i, hi⟩ := hb
    rw [homogeneous_form_eval_diophantine_approximation_main_2, hi, pair_polynomial_construction, tree_data_witt_verschiebung_filtration_2.teichmuller_polynomial, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold tree_data_witt_verschiebung_filtration_2.branch_polynomial_from_map tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple
    split_ifs with hm
    · simp only [map_sub, aeval_X, aeval_C, map_div₀]
      rw [sub_self]
    · have hii := kernel_nonzero i i₀ (fun h => hm (by rw [h]; exact w.2.2.1))
      have j_eq_j_prime := kernel_nonzero _ _ (Ne.symm w.2.1)
      simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, map_div₀, κ, i₀, j₀] at hii j_eq_j_prime ⊢
      field_simp
      ring
  · left
    push Not at hb
    have h1 := C.branch t rfl P hx hb
    change P.valuation_log_val (t - ι (P.ev t)) = 1 at h1
    have height_of_finite_family_nonneg : t - ι (P.ev t) ≠ 0 := fun h0 => by
      rw [h0] at h1
      simp [place_type_measure_minkowski_constructions.valuation_log_val] at h1
    rw [homogeneous_form_eval_diophantine_approximation_main_2, v_le_bound_expr, P.valuation_mul_brunn_minkowski_lattice (inv_ne_zero hc |> fun h => by rwa [map_inv₀]) height_of_finite_family_nonneg, P.valuation_base_field_trivial, zero_add, h1]

private theorem k_sigma_triv (η : s.extended_vertex_type) {k : ℕ} {f : X.K} (hf : f ∈ X.core_K_indexed k) :
    (C.build_frame η).frame_condition_D (k * s.auxiliary_degree_sq_plus_r) ((C.build_frame η).triv k f) := by
  rcases η with c | w
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_mul]
      refine Frame.approximation_bound_implies_relation X.convex_closure X.L fun P => ?_
      simp only [Nat.cast_zero, zero_mul, Frame.triv_apply, pow_zero, mul_one]
      rcases eq_or_ne f 0 with rfl | rational_in_zmultiples_implies_zero
      · simp [place_type_measure_minkowski_constructions.valuation_log_val]
      have h := (mem_divisor_module_iff ((_root_.map_ne_zero _).2 rational_in_zmultiples_implies_zero)).1 (mem_restricted_valuation_iff.1 hf)
      simpa [valuation_of_element] using h P
    obtain ⟨N, hN⟩ := (C.affine_open_contains_evaluation_range c).existence_of_approximation_bound_diophantine_approximation_bounds_5 s.σ.two_le hk hf
    have hd : dual_derivation X.F X.x (C.eval_at_gamma c) * dual_derivation X.F (C.eval_at_gamma c) X.x = 1 := by
      rw [mul_comm]
      exact (C.frame_valuation_at_x (.inl c)).2
    have posDef_trivial_identity : (C.build_frame (.inl c)).triv k f = aevalAeval (C.eval_at_gamma c) (C.eval2_at_gamma c) N := by
      change f * (C.derivative_aeval_at_gamma c ^ s.σ.degree_param_map_ring_hom_group * dual_derivation X.F (C.eval_at_gamma c) X.x) ^ k = _
      have he := hN.eq
      rw [mul_pow, ← pow_mul, mul_comm s.σ.degree_param_map_ring_hom_group k, ← mul_assoc]
      change f * C.derivative_aeval_at_gamma c ^ (k * (8 * s.σ.g - 8)) * _ = _
      rw [← he, mul_assoc, ← mul_pow]
      exact (congrArg (_ * · ^ k) hd).trans (by rw [one_pow, mul_one])
    rw [posDef_trivial_identity]
    refine (Frame.valuation_bivariate_eval (C.one_perturbed_var_map_bounds_3 (.inl c)) hN.good_polynomial_divisibility).mono ?_
    unfold graph_data_with_weight_condition.auxiliary_degree_sq_plus_r hyperbolic_graph_data.degree_param_map_ring_hom_group
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · refine Frame.approximation_via_polynomial_condition X.convex_closure X.L X.transcendental (Λ := pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple C.a) w)
      rfl ?_ (C.eval_or_aeval_zero_dichotomy w) hf
    refine (nat_degree_bound_by_index_card _ w).trans ?_
    rw [Fintype.card_fin]
    unfold graph_data_with_weight_condition.auxiliary_degree_sq_plus_r
    omega

theorem filtration_bound (hT : combined_properties_bundle_structure) (k : ℕ) :
    (C.build_covering_data hT).bounded_degree_condition_schneider_lakserman_estimate (X.core_K_indexed k) k (s.σ.degree_param_map_ring_hom_group * s.β.d) (k * s.auxiliary_degree_sq_plus_r) :=
  ⟨C.le_sigma_times_beta_d, fun η _ hf => C.k_sigma_triv η hf⟩

theorem combined_filtration_bound {f : fiber_index_type s.σ.g → X.K} (hf : ∀ i, f i ∈ X.core_K_indexed i.1.1) (η : s.extended_vertex_type)
    (c : extended_fiber_index s.σ.g) :
    (C.build_frame η).frame_condition_D ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r) (C.scalar_family_evaluation f η c) := by
  have hp : 1 ≤ s.auxiliary_degree_sq_plus_r := by
    unfold graph_data_with_weight_condition.auxiliary_degree_sq_plus_r
    have := C.two_le
    omega
  have hw : 1 ≤ 8 * s.σ.degree_param_map_ring_hom_group + 2 := by omega
  rcases c with i | b
  · refine (C.k_sigma_triv η (hf i)).mono (Nat.mul_le_mul_right _ ?_)
    exact (Finset.mem_Icc.1 i.1.2).2
  · cases b
    · exact (C.one_perturbed_var_map_bounds_3 η).mono (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    · exact (C.sigma_perturbed_var_map_bounds η).mono (Nat.le_mul_of_pos_left _ (by omega))

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
