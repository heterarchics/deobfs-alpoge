module
public import Proofs.graded_reduction_bound
public import Proofs.cone_bound_properties
public import Proofs.uniform_cone_existence
public import Proofs.patched_algebra_convergence

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.gaussian_theta_transformations Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

theorem cone_rank_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {s : ℕ} (T : ConeData g M)
    (hs : cone_structure_simultaneous_vanishing_lift T s) (hg : 0 < g) {N : ℕ}
    (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (h_family_bound_2 : N ∣ (G s)!) {F : geometric_data_bundle T.cone.quotient_ring_2 (complex_extension_type g) g}
    (hF : T.cone_fibration_structure N F) (hypothesis_name : ∀ a, ∃ c, F.coord a = algebra_map_coefficient M c) (hcard : card F.base_type ≤ s) :
    T.cone.cone_weighted_homogeneous_root_separable g (g * dimension_formula_g g - 2) ((g + F.rank) * (F.helper_composition_qt + 2 + (g - 1)))
      (max (bounding_factorial_expression G s N F.option_condition) (max T.N₀ N)) := by
  classical
  have h_main_bound_3 := graded_reduction_existence hG hT T hs hN hN₀ h_family_bound_2 hF hypothesis_name hcard
  refine ⟨T.root, T.Φ, T.action_homogeneous, T.monic_2, T.aeval_root_in_cone, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hp₀ : bounding_factorial_expression G s N F.option_condition < p := lt_of_le_of_lt (le_max_left _ _) hp
  have h_not_dvd : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.cone_pos h
    have := le_max_left T.N₀ N
    have := le_max_right (bounding_factorial_expression G s N F.option_condition) (max T.N₀ N)
    omega
  have h_prime_contains : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := le_max_right T.N₀ N
    have := le_max_right (bounding_factorial_expression G s N F.option_condition) (max T.N₀ N)
    omega
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (T.map_separable p hpp h_not_dvd).map (f := algebraMap (ZMod p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, h_norm_le_add, h_graded_reduction, h_graded_reduction_3, h_graded_reduction_2⟩ := h_main_bound_3 p hpp hp₀ (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω hω
  obtain ⟨𝒜, hcov, hreg⟩ :=
    valuation_ring_division_transfer.main_smoothness_result_valuation_ring_division_transfer T.cone.quotient_ring_2 (complex_extension_type g) g hg F _ ρ ⟨hF.cone_fibration_equiv.symm T.k₁⟩
  have last_component_2 := T.fibre p hpp h_not_dvd (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω hω
  have h_cast_left : ((N : ℕ) : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact h_prime_contains
  refine ⟨F.trivial_polynomial_frame ρ, 𝒜, ⟨?_⟩, rfl, ?_⟩
  · exact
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
  · have hd : 2 ≤ dimension_formula_g g := by unfold dimension_formula_g; omega
    have hgd : 2 ≤ g * dimension_formula_g g := le_trans hd (Nat.le_mul_of_pos_left _ hg)
    simp only [descent_data_frobenius_lifting.graded_ring_data.action_2, geometric_data_bundle.trivial_polynomial_frame, hF.weight_one_2, hF.fiber_dim_eq_two,
      hF.h_dim_eq]
    push_cast [Nat.cast_sub hgd, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
