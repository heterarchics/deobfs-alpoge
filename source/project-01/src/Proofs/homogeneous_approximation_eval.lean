import Proofs.cone_existence_chain
import Proofs.homogeneous_eval_representation

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation.divisor_rank_bound

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

namespace homogeneous_approximation_2

theorem eval_map_eq_aeval_algebraic_evaluation_inductive_step {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : complex_vector_main_multivariable_approximation N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem homogeneous_approximation_existence_homogeneous_approximation_3 [Algebra k ℂ] (Y₀ Y : cone_data_transcendence_cone_existence k K) (S : Set (complex_vector_main_multivariable_approximation (Y.M + 1)))
    (hS : cone_membership_condition_main_multivariable_approximation (k := k) Y.x S) :
    ∃ (dA d_a_param : ℕ) (a₀ : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k)
      (q : K),
      q ≠ 0 ∧ (∀ i, (a₀ i).IsHomogeneous (1 + dA)) ∧ (∀ l, (b l).IsHomogeneous (1 + d_a_param)) ∧
        (∀ i, aeval Y.x (a₀ i) = q * Y₀.x i) ∧ aeval Y.x h ≠ 0 ∧
          ∀ y ∈ S, ∀ l, aeval (fun i => aeval y (a₀ i)) (b l) = aeval y h * y l := by
  obtain ⟨dA, A, product_manifold_block_decomposition, hA, _, aeval_ne_zero_4, h_aeval_eq_13⟩ := clear_rational_denominators (k := k) Y.x 0 Y.x_zero Y₀.x
    (fun i => by rw [Y.adjoin_eq_top_2]; exact IntermediateField.mem_top)
  obtain ⟨d_a_param, b, b_is_homogeneous, hbt, corollary_Q⟩ :=
    exists_homogeneous_representation_under_algebra_map (AlgHom.id k K) Y₀.x 0 Y₀.x_zero Y.x Y.x_zero
    (fun l => by simp only [AlgHom.id_apply]; rw [Y₀.adjoin_eq_top_2]; exact IntermediateField.mem_top)
  have hAx : (fun i => aeval Y.x (A i)) = fun i => aeval Y.x product_manifold_block_decomposition * Y₀.x i :=
    funext fun i => by rw [h_aeval_eq_13, mul_comm]
  have homogeneous_poly_bound : ∀ (p : MvPolynomial (Fin (Y₀.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval Y.x (aeval A p) = aeval Y.x product_manifold_block_decomposition ^ m * aeval Y₀.x p := fun p m hp => by
    rw [aeval_composition_aeval_homogeneous_representation, hAx, aeval_homogeneous_scaling_aeval_homogeneous_representation hp]
  refine ⟨dA, d_a_param, fun i => X 0 * A i, b, X 0 ^ d_a_param * aeval A (b 0), aeval Y.x product_manifold_block_decomposition, aeval_ne_zero_4,
    fun i => (isHomogeneous_X _ _).mul (hA i), b_is_homogeneous, fun i => ?_, ?_, fun y hy l => ?_⟩
  · rw [map_mul, aeval_X, Y.x_zero, one_mul, h_aeval_eq_13, mul_comm]
  · rw [map_mul, map_pow, aeval_X, Y.x_zero, one_pow, one_mul, homogeneous_poly_bound _ _ (b_is_homogeneous 0)]
    exact mul_ne_zero (pow_ne_zero _ aeval_ne_zero_4) corollary_Q
  · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
        MvPolynomial (Fin (Y.M + 1)) k).IsHomogeneous (1 + dA * (1 + d_a_param)) :=
      ((isHomogeneous_X _ _).mul ((b_is_homogeneous l).aeval A hA)).sub
        ((isHomogeneous_X _ _).mul ((b_is_homogeneous 0).aeval A hA))
    have h0 := ((hS y).1 hy).2 _ _ hH (by
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, homogeneous_poly_bound _ _ (b_is_homogeneous l), homogeneous_poly_bound _ _ (b_is_homogeneous 0),
        hbt l, Y.x_zero]
      ring)
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
    have ratio_le_sum_cross : (fun i => aeval y (X 0 * A i)) = fun i => y 0 * aeval y (A i) :=
      funext fun i => by rw [map_mul, aeval_X]
    rw [ratio_le_sum_cross, aeval_homogeneous_scaling_aeval_homogeneous_representation (b_is_homogeneous l), ← aeval_composition_aeval_homogeneous_representation y A, map_mul, map_pow, aeval_X]
    linear_combination y 0 ^ d_a_param * h0

end homogeneous_approximation_2

open homogeneous_approximation_2 in
theorem prop_def_i : five_hypothesis_ideal_implication_prop := by
  intro h_integrality_bounds hLog h_intro_43 h_main_19 h_witness_22 k K _ _ _ _ Y n s d e g G hn pred_trace hg hgx hG scaled_denominator_result hMod
  have : CharZero k := (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance
  obtain ⟨Y', hY'⟩ := hLog k K Y n s d g pred_trace hg hgx
  obtain ⟨C, ω, ε, pred_trace_result, hMin, hinner⟩ := h_intro_43 k K Y Y' n s d g pred_trace hg hY'
  obtain ⟨ξ, D, s_eq_lam, ζ, is_open_n, cone_witt_cond⟩ := h_main_19 k K Y Y' n s d _ _ g ω ε pred_trace hMin
  have hcone : cone_membership_condition_main_multivariable_approximation (k := k) Y'.x C.matrix_factorization_consequence := pred_trace_result.1
  obtain ⟨dA, d_a_param, a₀, b, h, q, hq, ha₀, hb, hax, hhx, fiber_product_construction⟩ :=
    homogeneous_approximation_existence_homogeneous_approximation_3 Y Y' C.matrix_factorization_consequence hcone
  have h_homogeneous_in_set : ∀ y ∈ C.matrix_factorization_consequence, ∀ (H : MvPolynomial (Fin (Y'.M + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval Y'.x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hcone y).1 hy).2 H m hH h0
  have kernel_nonzero_hyp : (fun i => aeval Y'.x (a₀ i)) = fun i => q * Y.x i := funext hax
  have hbound : ∀ y ∈ C.nondegenerate_locus, aeval y (h * aeval a₀ G) ≠ 0 →
      ∃ B, ∀ᶠ x in nhds y, C.derivative_bound x B := by
    intro y hy hy0
    rw [map_mul] at hy0
    have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
    have h_g_exists_2 : aeval (fun i => aeval y (a₀ i)) G ≠ 0 := by
      have := right_ne_zero_of_mul hy0
      rwa [aeval_composition_aeval_homogeneous_representation] at this
    refine h_integrality_bounds (Y'.M + 1) n (Y.M + 1) (1 + d_a_param) (1 + dA) C
      {y : complex_vector_main_multivariable_approximation (Y.M + 1) | schneider_transcendence_height.prime_avoids_spec_image Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0}
      (fun i => map (algebraMap k ℂ) (a₀ i)) (fun l => map (algebraMap k ℂ) (b l))
      (map (algebraMap k ℂ) h) (fun h0 => h0.1.1 rfl) ?_ hMod (by omega) (fun i => (hb i).map _)
      (fun i => (ha₀ i).map _) ?_ ?_ y hy ?_ ?_
    · rintro z ⟨⟨norm_nonneg_z, witness_exists_4⟩, l, hl⟩ c hc
      have hcz : c • z = fun i => c * z i := rfl
      refine ⟨⟨smul_ne_zero hc norm_nonneg_z, fun G' e' hG' h0 => ?_⟩, l, ?_⟩
      · rw [hcz, aeval_homogeneous_scaling_aeval_homogeneous_representation hG', witness_exists_4 G' e' hG' h0, mul_zero]
      · rw [hcz, aeval_homogeneous_scaling_aeval_homogeneous_representation (hg l)]
        exact mul_ne_zero (pow_ne_zero _ hc) hl
    · intro z hz
      obtain ⟨a, e₁, c, ha, hane, l, hl⟩ := hinner z hz
      have aeval_eq_scaled_2 : (fun i => aeval Y'.x (a i)) = fun i => c * Y.x i := funext fun i => (ha i).2
      refine ⟨fun i => map (algebraMap k ℂ) (a i), ?_, fun z' hz' i i' => ?_⟩
      · simp only [eval_map_eq_aeval_algebraic_evaluation_inductive_step]
        refine ⟨⟨hane, fun G' e' hG' h0 => ?_⟩, l, hl⟩
        rw [← aeval_composition_aeval_homogeneous_representation]
        refine h_homogeneous_in_set z hz.1 _ _ (hG'.aeval a fun i => (ha i).1) ?_
        rw [aeval_composition_aeval_homogeneous_representation, aeval_eq_scaled_2, aeval_homogeneous_scaling_aeval_homogeneous_representation hG', h0, mul_zero]
      · simp only [eval_mul, eval_map_eq_aeval_algebraic_evaluation_inductive_step]
        have h0 := h_homogeneous_in_set z' hz' (a i * a₀ i' - a i' * a₀ i) _
          (((ha i).1.mul (ha₀ i')).sub ((ha i').1.mul (ha₀ i))) (by
            rw [map_sub, map_mul, map_mul, (ha i).2, (ha i').2, hax, hax]
            ring)
        rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
        exact h0
    · intro z hz l
      simp only [eval_map_eq_aeval_algebraic_evaluation_inductive_step]
      exact fiber_product_construction z hz l
    · rwa [eval_map_eq_aeval_algebraic_evaluation_inductive_step]
    · intro hmem
      apply h_g_exists_2
      simpa only [eval_map_eq_aeval_algebraic_evaluation_inductive_step, Set.mem_ofPred_eq] using hmem
  have kernel_nonzero : aeval Y'.x (h * aeval a₀ G) ≠ 0 := by
    rw [map_mul, aeval_composition_aeval_homogeneous_representation, kernel_nonzero_hyp, aeval_homogeneous_scaling_aeval_homogeneous_representation hG]
    exact mul_ne_zero hhx (mul_ne_zero (pow_ne_zero _ hq) scaled_denominator_result)
  obtain ⟨m, j, w, hjm, hw, hW⟩ := h_witness_22 k K n Y' C ω ε ξ D s_eq_lam ζ (h * aeval a₀ G) hn pred_trace_result is_open_n kernel_nonzero
    (fun y hy hy0 => hbound y hy hy0)
  exact cone_witt_cond m j w hjm hw hW

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
