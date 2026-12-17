import Proofs.sieve_height_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace amalgamation_step

variable {p : ℕ} [Fact p.Prime]

theorem matrix_construction_preserves_property {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : witt_vector_over_Zp p) {M : Matrix σ 𝒜 (witt_vector_over_Zp p)} (hM : matrix_factorization_of_submodule M) :
    matrix_factorization_of_submodule (matrix_sum_elim_construction top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold matrix_factorization_of_submodule at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → probabilistic_independence_bounds.positive_valuation_set p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrix_sum_elim_construction, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem matrix_of_commutes_with_construction {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ] (f : R →+* witt_vector_over_Zp p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (modified_weights top bot (fun _ => c) w α l)) =
      matrix_sum_elim_construction top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [modified_weights, matrix_sum_elim_construction, map_add, map_sum, apply_ite f, map_mul]

end amalgamation_step

theorem prop_chain_d_holds : prop_chain_d_sieve_bilinear_intersection_axioms := by
  intro h_intro_116 h_approx_update h_nonvanishing_frame A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ hsN hH hX hT hrep
  refine (h_intro_116 S).mono ((h_intro_116 S).and hrep (h_nonvanishing_frame S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, boolean_component_weight⟩, h_witness_95, hunit, h_main_bound_2⟩
  have base_change_fiber_2 : matrix_factorization_of_submodule (matrix_sum_elim_construction top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    amalgamation_step.matrix_construction_preserves_property hinj _ hfr
  have base_change_fiber : cone_relation P (modified_weights top bot (fun _ => s) w) := by
    unfold cone_relation
    rw [amalgamation_step.matrix_of_commutes_with_construction]
    exact base_change_fiber_2
  refine ⟨base_change_fiber, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (witt_vector_over_Zp P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.lift_zmod_equidistribution_approximation P).M.F := fun v => S.ξ P.1 E (matrix_sum_elim_construction top bot ((N v : ℤ) : witt_vector_over_Zp P.1) M) a with h_y_def_5
  set Y := S.ξ P.1 E (matrix_sum_elim_construction top bot (P.2 s) M) a with h_y_def_3
  have hy : ∀ v, S.scaled_y0 (modified_weights top bot (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) w) a P E = y v := fun v => by
    simp only [h_y_def_5, algebraic_cocycle_data.scaled_y0, amalgamation_step.matrix_of_commutes_with_construction, map_intCast, hM]
  have hY : S.scaled_y0 (modified_weights top bot (fun _ => s) w) a P E = Y := by
    simp only [h_y_def_3, algebraic_cocycle_data.scaled_y0, amalgamation_step.matrix_of_commutes_with_construction, hM]
  have reindexed_eq : S.scaled_y0 (modified_weights top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [h_y_def_3, algebraic_cocycle_data.scaled_y0, amalgamation_step.matrix_of_commutes_with_construction, hM]
    exact cont.derivation_orbit_set.smul _ _ _ _ hU base_change_fiber_2
  set r := h_mu_property S a 0 with h_r_def
  have h_sep : p_adic_norm_formula Y = r := hY ▸ ((h_approx_update S P _ E hP base_change_fiber hU).metric a a).2.1
  have hny : ∀ v, p_adic_norm_formula (y v) = r := fun v => hy v ▸ ((h_approx_update S P _ E hP (boolean_component_weight v).1 hU).metric a a).2.1
  have quadratic_form_real_part_nonnegativity : p_adic_norm_formula (S.ξ P.1 E M a) = r := ((h_approx_update S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.field_map P (z v)) (y v) ≤ e := fun v => hy v ▸ (boolean_component_weight v).2 E hE
  have h_injective_14 : Function.Injective fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1) := row_ops_weighted_comb.zmod_unit_injective.comp h_witness_95
  have minimizer_stability := (lipschitz_and_norm_bound_measure_minkowski_constructions_3 (A.lift_zmod_equidistribution_approximation P).mass P.1 h_injective_14 (fun v => A.field_map P (z v)) y (constant_term_to_one_point (P.2 s))).1
  have coordinate_norm_bound_cocycle_weight_and_analytic_approximation := (lipschitz_and_norm_bound_measure_minkowski_constructions_3 (A.lift_zmod_equidistribution_approximation P).mass P.1 h_injective_14 y y (constant_term_to_one_point (P.2 s))).2
  set h := mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) y (constant_term_to_one_point (P.2 s)) with hh
  have h_separation_4 := cont.base_structure_exists E M a top bot k N y (P.2 s) hU hfr hinj hint h_witness_95 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp P.1) M) a) = 0 := fun v => dist_self _
  simp only [hd, sub_zero, quadratic_form_real_part_nonnegativity, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_separation_4
  have hip : k * r ^ 2 - μ ≤ fin_sum_inclusion h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have aux_result : p_adic_norm_formula h ≤ k * r := coordinate_norm_bound_cocycle_weight_and_analytic_approximation.trans_eq (by simp [hny])
  have h_integrable_10 : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.inner_smul_right_normed_cone_structure, h_sep, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 h) aux_result 2
    nlinarith
  have hsum : ∑ v, dist (A.field_map P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [reindexed_eq]
  calc dist (A.field_map P (C.box_sum_over_finite_set s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.field_map P (C.box_sum_over_finite_set s)) (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.field_map P (z v))
          (constant_term_to_one_point (P.2 s))) +
        dist (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.field_map P (z v)) (constant_term_to_one_point (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
