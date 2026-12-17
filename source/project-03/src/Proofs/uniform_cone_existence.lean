module
public import Proofs.graded_quotient_decomposition
public import Proofs.cone_frobenius_lifting

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.ring_localization_derivation bounded_height_framework.graded_localization_algebra TensorProduct

variable {g M : ℕ}

namespace ConeData

variable (T : ConeData g M)

theorem cone_existence_for_even_M (hA : main_smoothness_statement) (hS : hahn_series_homogeneous.nakayama_uniform_bound_statement) (hg : 0 < g) (hM : 0 < M)
    (h2 : 2 ∣ M) (ht : transcendence_degree_bound_gaussian_theta_transformations_4 g M) :
    ∃ b : ℕ, T.cone.cone_weighted_homogeneous_root_condition g (g * dimension_formula_g g - 2) b := by
  obtain ⟨N, F, hN, hN₀, ⟨hF⟩⟩ := T.existence_of_cone_fibration hS hM h2 ht
  obtain ⟨p₀, h_main_bound_3⟩ := T.nonempty_prime_structure hN hN₀ hF
  refine ⟨(g + F.rank) * (F.helper_composition_qt + 2 + (g - 1)), T.root, T.Φ, max p₀ (max T.N₀ N),
    T.action_homogeneous, T.monic_2, T.aeval_root_in_cone, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hp₀ : p₀ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have h_not_dvd : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.cone_pos h
    have := le_max_left T.N₀ N
    have := le_max_right p₀ (max T.N₀ N)
    omega
  have h_prime_contains : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := le_max_right T.N₀ N
    have := le_max_right p₀ (max T.N₀ N)
    omega
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (T.map_separable p hpp h_not_dvd).map (f := algebraMap (ZMod p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, h_norm_le_add, h_graded_reduction, h_graded_reduction_3, h_graded_reduction_2⟩ := h_main_bound_3 p hpp hp₀ (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω hω
  obtain ⟨𝒜, hcov, hreg⟩ := hA T.cone.quotient_ring_2 (complex_extension_type g) g hg F _ ρ ⟨hF.cone_fibration_equiv.symm T.k₁⟩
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
        intro φ hφ
        have hW : T.cone.W φ ∈ T.cone.I := by
          by_contra h
          exact hφ ⟨_, congrArg Subtype.val (hF.shift_reindex_equiv.apply_symm_apply ⟨φ, h⟩)⟩
        have : map (Int.castRingHom (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (T.cone.W φ) ∈ RingHom.ker π := by
          rw [h_graded_reduction]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.quotient_mk (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.cone_div_cond α
        let φ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have tau_eval_bound : F.minor (hF.cone_equiv.symm ∘ E) = T.cone.quotient_mk (T.D E) := by
          rw [hF.as_determinant]
          congr 2
          funext i
          simp
        refine hcov A x (hF.cone_fibration_equiv.symm k') (hF.cone_equiv.symm ∘ E) ?_ ?_
        · rw [tau_eval_bound, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (φ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd φ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : φ (C (N : ℤ)) = (x.comp (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ρ.Red)) (N : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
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
        let φ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p :=
          (x : (F.trivial_polynomial_frame ρ).Red →+* entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : φ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.cone_fibration_equiv.symm k') ?_, hF.shift_reindex_equiv.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change φ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd φ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact h_cast_left
        · rw [show (F.trivial_polynomial_frame ρ).jacobian = F.jacobian from rfl, hF.jacobian_of_up_G_h, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd φ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  · have hd : 2 ≤ dimension_formula_g g := by unfold dimension_formula_g; omega
    have hgd : 2 ≤ g * dimension_formula_g g := le_trans hd (Nat.le_mul_of_pos_left _ hg)
    simp only [descent_data_frobenius_lifting.graded_ring_data.action_2, geometric_data_bundle.trivial_polynomial_frame, hF.weight_one_2, hF.fiber_dim_eq_two,
      hF.h_dim_eq]
    push_cast [Nat.cast_sub hgd, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring

end ConeData

theorem uniform_cone_existence (hC : main_conjecture_gaussian_theta_transformations) (hF : all_properties_hold_eventually) (hA : main_smoothness_statement)
    (hS : hahn_series_homogeneous.nakayama_uniform_bound_statement) : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.is_theta_compatible g M ∧ 𝒞.cone_weighted_homogeneous_root_condition g (g * dimension_formula_g g - 2) b := by
  intro g hg
  obtain ⟨M₁, hM₁⟩ := hC g hg
  obtain ⟨M₂, hM₂⟩ := hF g
  refine ⟨4 * (M₁ + M₂ + 1), by positivity, fun M hM hdvd => ?_⟩
  have hle : 4 * (M₁ + M₂ + 1) ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  obtain ⟨T⟩ := hM₁ M hM (by omega) h4
  have ht := (hM₂ M hM (by omega) h4).2.1
  obtain ⟨b, hb⟩ := T.cone_existence_for_even_M hA hS (by omega) hM (dvd_trans (by norm_num) h4) ht
  exact ⟨T.cone, b, T.some_property, hb⟩

end bounded_height_framework.gaussian_theta_transformations
