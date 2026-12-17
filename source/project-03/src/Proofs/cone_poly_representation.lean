module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.weighted_homogeneous_decomp_2
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

theorem ConeData.aeval_cone_homomorphism_commutes (T : ConeData g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    aeval (fun l => cone_target_map T (Sum.inl l)) F = algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk F) := by
  rw [ConeData.alg_map_poly_eq_eval]
  have h : (aeval (fun l => cone_target_map T (Sum.inl l)) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] complex_extension_type g).toRingHom =
      (fraction_ring_lift_to_target g).comp T.ρ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · have h1 := eq_intCast ((aeval (fun l => cone_target_map T (Sum.inl l)) :
        MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] complex_extension_type g).toRingHom.comp C) r
      have h2 := eq_intCast (((fraction_ring_lift_to_target g).comp T.ρ).comp C) r
      simp only [RingHom.comp_apply] at h1 h2
      rw [h1, h2]
    · simp [cone_target_map]
      rfl
  exact RingHom.congr_fun h F

theorem ConeData.aeval_X_generator_image (T : ConeData g M) (c : derivation_rank_kernel_structure g M) :
    algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (X (Sum.inl (T.theta_equiv.symm c)))) =
      alg_hom_to_extension g (scaled_matrix_function M c) := by
  rw [ConeData.alg_map_poly_eq_eval, T.rho_inl_eq_theta, Equiv.apply_symm_apply, of_algebra_map_eq]

private theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, (bounded_poly_closure_properties_holds (Option τ) (Option τ) a b H H).1 hab hb, hz⟩

private theorem power_condition_base_case {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : bounded_dependence_with_constant b y 0 :=
  ⟨X none, X_ne_zero _, (bounded_poly_closure_properties_holds (Option τ) (Option τ) 1 b (X none) (X none)).1 hb
    ((bounded_poly_closure_properties_holds (Option τ) (Option τ) 1 b (X none) (X none)).2.2.1 none), by simp⟩

open scoped Classical in
theorem existence_bounded_polynomial_representation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hA : group_hypotheses_conjunction G) {s : ℕ} {T : ConeData g M}
    (hs : cone_structure_simultaneous_vanishing_lift T s) (k : Fin T.r) (r : derivation_rank_kernel_structure g M) :
    ∃ (N' : ℕ) (U : derivation_rank_kernel_structure g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ), 0 < N' ∧ N' ≤ G^[2] s ∧
      (∀ c, main_estimates_and_descent (G^[2] s) (U c)) ∧
      (N' : complex_extension_type g) * algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.ch k)) =
        ∑ c, algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (U c)) *
          (if same_parity_mod_two c r then alg_hom_to_extension g (scaled_matrix_function M c) else 0) := by
  classical
  obtain ⟨τ, _, y, hy, weighted_monomial_function⟩ := hs.sized
  have hs1 : s ≤ G s := (good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG s).le
  have wronskian_valuation_bounds_2 : 1 ≤ G s := by have := good_function_structure_probabilistic_independence_bounds.g_lower_bound_linear hG s; omega
  set w : (T.cone.θ ⊕ T.cone.η) → complex_extension_type g := fun l => cone_target_map T (Sum.inl l) with h_w_def
  have h_card_eq_degree : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
    have h := weighted_monomial_function.2.1
    simp only [Fintype.card_sum] at h ⊢
    omega
  have card_ge_two : card (derivation_rank_kernel_structure g M) ≤ s := by
    have h := weighted_monomial_function.2.1
    have hc : card (derivation_rank_kernel_structure g M) = card T.cone.θ := (Fintype.card_congr T.theta_equiv).symm
    simp only [Fintype.card_sum] at h
    omega
  have hθ : ∀ c, alg_hom_to_extension g (scaled_matrix_function M c) = w (Sum.inl (T.theta_equiv.symm c)) := fun c => by
    rw [← ConeData.aeval_X_generator_image T c, ← ConeData.aeval_cone_homomorphism_commutes, aeval_X]
  have hw : (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy).good_tuple_structure_truncated_gauge_approximation (G s) w :=
    ⟨weighted_monomial_function.1.trans hs1, h_card_eq_degree.trans hs1, fun l => approx_bound_monotone_degree hs1 (weighted_monomial_function.2.2 (Sum.inl l))⟩
  set v : derivation_rank_kernel_structure g M × Unit → complex_extension_type g :=
    fun p => if same_parity_mod_two p.1 r then alg_hom_to_extension g (scaled_matrix_function M p.1) else 0 with h_composed_bound
  have boolean_component_weight : (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy).good_tuple_structure_truncated_gauge_approximation (G s) v := by
    refine ⟨weighted_monomial_function.1.trans hs1, by rw [Fintype.card_prod, Fintype.card_unit, mul_one]; omega, fun p => ?_⟩
    rw [h_composed_bound]
    dsimp only
    split_ifs
    · rw [hθ]
      exact approx_bound_monotone_degree hs1 (weighted_monomial_function.2.2 (Sum.inl _))
    · exact power_condition_base_case _ wronskian_valuation_bounds_2
  set x : Unit → complex_extension_type g := fun _ => algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.ch k))
    with h_def_x
  have hx : (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy).good_tuple_structure_truncated_gauge_approximation (G s) x := by
    refine ⟨weighted_monomial_function.1.trans hs1, by simp only [Fintype.card_unit]; exact wronskian_valuation_bounds_2, fun _ => ?_⟩
    refine (hA.1.1.2.1 (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy) s (T.cone.θ ⊕ T.cone.η)).1 w _
      (fun l => weighted_monomial_function.2.2 (Sum.inl l)) ⟨T.ch k, 1, hs.triple_from_pair.2.2.1 k, ?_, by simp, ?_⟩
    · exact (bounded_poly_closure_properties_holds (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) s s 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · rw [map_one, one_mul, h_w_def, ConeData.aeval_cone_homomorphism_commutes]
  set t₀ : derivation_rank_kernel_structure g 2 := (fun j => ⟨(r.1 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩,
    fun j => ⟨(r.2 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩) with ht₀
  have pred_trace : ∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, parity_preserving_map σ → same_parity_mod_two (σ t₀) r :=
    fun σ hσ j => ⟨(hσ t₀ j).1, (hσ t₀ j).2⟩
  obtain ⟨h_sigma_isometry, h_sigma_bound, hρ⟩ := T.height_function k
  set R : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → complex_extension_type g :=
    fun σ => ∏ t ∈ Finset.univ.erase t₀, alg_hom_to_extension g (scaled_matrix_function M (σ t)) with h_rho_def_2
  set k_le_pred_submodule : derivation_rank_kernel_structure g M → complex_extension_type g :=
    fun c => ∑ σ, if σ t₀ = c then (h_sigma_isometry σ : complex_extension_type g) * R σ else 0 with h_sum_eq_17
  have theta_series_in_adjoin : ∀ c, alg_hom_to_extension g (scaled_matrix_function M c) ∈ adjoin_range_bounded_integral_presentation w := fun c => by
    rw [hθ]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hmem : ∀ c, k_le_pred_submodule c ∈ adjoin_range_bounded_integral_presentation w := fun c => by
    refine Subalgebra.sum_mem _ fun σ _ => ?_
    split_ifs
    · exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.prod_mem _ fun t _ => theta_series_in_adjoin _)
    · exact Subalgebra.zero_mem _
  have h_scaled_card_sum : x () = ∑ c, k_le_pred_submodule c * v (c, ()) := by
    have h1 : x () = ∑ σ, (h_sigma_isometry σ : complex_extension_type g) * ∏ t, alg_hom_to_extension g (scaled_matrix_function M (σ t)) := by
      rw [h_def_x]
      dsimp only
      rw [ConeData.alg_map_poly_eq_eval]
      refine ((congrArg (fraction_ring_lift_to_target g) hρ).trans
        (linear_combination_gaussian_theta_transformations h_sigma_isometry fun σ => (product_over_parity_maps M σ).1)).trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_intCast, product_over_parity_maps]
      simp [map_prod]
    rw [h1, h_sum_eq_17]
    dsimp only
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h0 : h_sigma_isometry σ = 0
    · simp [h0]
    · rw [h_composed_bound]
      dsimp only
      simp only [pred_trace σ (h_sigma_bound σ h0), ↓reduceIte]
      rw [h_rho_def_2]
      dsimp only
      rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
  obtain ⟨N', a, hpos, hle, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, heq⟩ := hA.2.2.2.1 (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy) (G s)
    (T.cone.θ ⊕ T.cone.η) (derivation_rank_kernel_structure g M) Unit w v x hw boolean_component_weight hx (by omega)
    ⟨fun c => ⟨k_le_pred_submodule c, hmem c⟩, fun _ => h_scaled_card_sum⟩
  refine ⟨N', a, hpos, hle, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, ?_⟩
  have h := heq ()
  rw [h_def_x] at h
  dsimp only at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h_w_def, ConeData.aeval_cone_homomorphism_commutes]

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
