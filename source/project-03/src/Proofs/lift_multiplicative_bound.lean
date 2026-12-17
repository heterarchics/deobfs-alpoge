module
public import Proofs.nonvanishing_height_scheme
public import Proofs.graded_reduction_bound
public import Proofs.growth_divisibility_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.gaussian_theta_transformations Fintype simultaneous_vanishing_lift
open scoped Nat

public theorem lift_preserves_multiplicative_bound_exported : lift_preserves_multiplicative_bound := by
  classical
  intro h_intro_17 h_bounded h_log_bound_7 G G' h_iso hT bounded_submodule_family g M s T R U cone_satisfaction_2 hs hR hU
  obtain ⟨N, F, ι, hN₀, h_family_bound_2, ht_result, hrank, group_convolution_form, hcard, hypothesis_name, ⟨hF⟩, h_final_bound_4⟩ :=
    bounded_submodule_family g M s T R U cone_satisfaction_2 hs hR hU
  obtain ⟨hg2, -⟩ := cone_satisfaction_2
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos h_family_bound_2 (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := simultaneous_vanishing_lift.lifted_growth_divisibility_bound h_iso hgs h_family_bound_2 ht_result hrank group_convolution_form hN₀
  obtain ⟨b, b_def_3⟩ : ∃ b, b = (F.rank + 1) * (F.helper_composition_qt + 2 + (g - 1)) := ⟨_, rfl⟩
  have h_place_height_2 : b ≤ (g + F.rank) * (F.helper_composition_qt + 2 + (g - 1)) := by
    rw [b_def_3]; exact Nat.mul_le_mul_right _ (by omega)
  have hsG : s ≤ G' s := (Nat.le_mul_self s).trans ((Nat.le_add_left _ _).trans ((le_max_right _ _).trans hb.2))
  have hp₁ : max (simultaneous_vanishing_lift.bounding_factorial_expression G s N F.option_condition) (max T.N₀ N) ≤ G' s := (le_max_left _ _).trans hb.2
  refine ⟨b, h_place_height_2.trans hb.1, h_log_bound_7 _ g _ b (G' s) ?_⟩
  refine ⟨T.root, T.Φ, T.action_homogeneous, T.monic_2, T.aeval_root_in_cone, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hps : s < p := lt_of_le_of_lt hsG hp
  have hp₀ : simultaneous_vanishing_lift.bounding_factorial_expression G s N F.option_condition < p := lt_of_le_of_lt ((le_max_left _ _).trans hp₁) hp
  have h_not_dvd : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.cone_pos h
    have := (le_max_left T.N₀ N).trans ((le_max_right (simultaneous_vanishing_lift.bounding_factorial_expression G s N F.option_condition) _).trans hp₁)
    omega
  have h_prime_contains : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := (le_max_right T.N₀ N).trans ((le_max_right (simultaneous_vanishing_lift.bounding_factorial_expression G s N F.option_condition) _).trans hp₁)
    omega
  refine ⟨fun α => ?_, ?_, fun ω hω => ?_⟩
  · obtain ⟨-, n, a, hn, hΔ⟩ := hU α
    refine ⟨n, fun hpn => ?_, hΔ⟩
    have := (Nat.Prime.dvd_factorial hpp).1 (hpp.dvd_of_dvd_pow (hpn.trans hn))
    omega
  · have := (T.map_separable p hpp h_not_dvd).map (f := algebraMap (ZMod p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, h_norm_le_add, h_graded_reduction, h_graded_reduction_3, h_graded_reduction_2⟩ := simultaneous_vanishing_lift.graded_reduction_existence h_iso.1 hT T hs hN hN₀ h_family_bound_2 hF hypothesis_name
    hcard p hpp hp₀ (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω hω
  obtain ⟨𝒜, ⟨h_s_c_ne_zero⟩, hcov, hreg⟩ := h_intro_17 T.cone.quotient_ring_2 (complex_extension_type g) (construct_cone_data T R U).E T.cone.θ g hg F ι
    ((construct_cone_data T R U).cone_target_map rfl (Ideal.Quotient.mk T.cone.I)) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ρ
    ⟨hF.cone_fibration_equiv.symm T.k₁⟩ h_final_bound_4
  have last_component_2 := T.fibre p hpp h_not_dvd (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω hω
  have h_cast_left : ((N : ℕ) : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact h_prime_contains
  let gauss_theta_def : T.cone.cone_structure_gaussian_theta_transformations_2 (T.cone.root_ideal_span T.root ω) 𝒜 :=
    { toBase := Ideal.Quotient.mk T.cone.I
      alg_hom := π
      frame_integral_ring_hom_surjective := Ideal.Quotient.mk_surjective
      surjective_lift_x := h_norm_le_add
      ker_eq_ideal := Ideal.mk_ker
      kernel_eq_ideal_map := h_graded_reduction
      red_map_eq := h_graded_reduction_3
      zmodq_module_extension := h_graded_reduction_2
      index := hF.shift_reindex_equiv.toEmbedding.trans (Function.Embedding.subtype _)
      good_pair_to_element := hF.good_pair_to_element
      frame_eq := hF.frame_eq
      jacobian_of_up_G_h := hF.jacobian_of_up_G_h
      cone_weight_vanish := by
        intro ψ hψ
        have hW : T.cone.W ψ ∈ T.cone.I := by
          by_contra h
          exact hψ ⟨_, congrArg Subtype.val (hF.shift_reindex_equiv.apply_symm_apply ⟨ψ, h⟩)⟩
        have : map (Int.castRingHom (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (T.cone.W ψ) ∈ RingHom.ker π := by
          rw [h_graded_reduction]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.quotient_mk (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.cone_div_cond α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have tau_eval_bound : F.minor (hF.cone_equiv.symm ∘ E) = T.cone.quotient_mk (T.D E) := by
          rw [hF.as_determinant]
          congr 2
          funext i
          simp
        refine hcov A x (hF.cone_fibration_equiv.symm k') (hF.cone_equiv.symm ∘ E) ?_ ?_
        · rw [tau_eval_bound, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (ψ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd ψ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : ψ (C (N : ℤ)) = (x.comp (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ρ.Red)) (N : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
            rw [map_natCast C N]
            simp only [map_natCast]
          rw [hC]
          exact (Ne.isUnit h_cast_left).map _
        · rw [tau_eval_bound, h_graded_reduction_3]
          intro h
          exact last_component_2.2.2.2.1 E hE (by rw [← h_graded_reduction]; exact h)
      regular := by
        intro x α hα
        obtain ⟨k', f, E, hf, -, hdvd⟩ := T.cone_div_cond α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p :=
          (x : (F.trivial_polynomial_frame ρ).Red →+* entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : ψ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.cone_fibration_equiv.symm k') ?_, hF.shift_reindex_equiv.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change ψ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd ψ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact h_cast_left
        · rw [show (F.trivial_polynomial_frame ρ).jacobian = F.jacobian from rfl, hF.jacobian_of_up_G_h, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd ψ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  have hp2 : p ≠ 2 := by omega
  have rank_composition_eq : (F.trivial_polynomial_frame ρ).rank * (F.trivial_polynomial_frame ρ).graded_degree + ((F.trivial_polynomial_frame ρ).rank + 1) * (F.trivial_polynomial_frame ρ).helper_composition_qt =
      (b : ℤ) := by
    simp only [geometric_data_bundle.trivial_polynomial_frame, hF.weight_one_2, hF.fiber_dim_eq_two, b_def_3]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring
  obtain ⟨ℒ, P₀, P, hcol⟩ := h_bounded p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ _ (F.trivial_polynomial_frame ρ) 𝒜 _ b hp2 h_s_c_ne_zero rank_composition_eq
  refine ⟨F.trivial_polynomial_frame ρ, 𝒜, gauss_theta_def, rfl, ℒ, P₀, P, ?_, hcol⟩
  change F.dim_nat = T.cone.k₁
  rw [hF.h_dim_eq, T.k₁_eq]

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
