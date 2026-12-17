module
public import Proofs.gaussian_theta_transformations_8

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

private lemma weighted_homogeneous_eval_scaling_gaussian_theta_transformations_3 {σ : Type*} [Fintype σ] (w : σ → ℕ) {φ : MvPolynomial σ ℂ}
    {m : ℕ} (hφ : IsWeightedHomogeneous w φ m) (κ : ℂ) (x : σ → ℂ) :
    eval (fun i => κ ^ w i * x i) φ = κ ^ m * eval x φ := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : ∑ i, w i * d i = m := by
    rw [← hφ (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [mul_comm]
    · simp
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

private lemma rank_one_perturbation_det {g : ℕ} (i : Fin g) (c : ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : (single i i c * τ + 1).det = 1 + c * τ i i := by
  have h : single i i c * τ = replicateCol Unit (Pi.single i c) * replicateRow Unit (τ i) := by
    ext j k
    by_cases hj : j = i
    · subst hj
      simp [Matrix.mul_apply, Matrix.single_apply, replicateCol, replicateRow]
    · simp [Matrix.mul_apply, replicateCol, replicateRow, hj, Ne.symm hj]
  rw [h, add_comm, det_one_add_replicateCol_mul_replicateRow, dotProduct_single, mul_comm]

private lemma infinite_range_of_quadratic_sequence (a : ℂ) (ha : 0 < a.im) (L : ℕ) (hL : 0 < L) (κ : ℕ → ℂ)
    (hκ : ∀ t : ℕ, κ t ^ 2 = 1 + ((L : ℂ) * t) * a) : (Set.range κ).Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image norm).bddAbove
  have hb : ∀ t : ℕ, ((L : ℝ) * t) * a.im ≤ B ^ 2 := by
    intro t
    have h1 : ‖κ t‖ ≤ B := hB ⟨κ t, ⟨t, rfl⟩, rfl⟩
    have h2 : ‖κ t‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : ((L : ℝ) * t) * a.im ≤ ‖κ t ^ 2‖ := by
      rw [hκ t]
      calc ((L : ℝ) * t) * a.im = (1 + ((L : ℂ) * t) * a).im := by simp
        _ ≤ |(1 + ((L : ℂ) * t) * a).im| := le_abs_self _
        _ ≤ ‖1 + ((L : ℂ) * t) * a‖ := Complex.abs_im_le_norm _
    rw [norm_pow] at h3
    linarith
  have h_analytic_on_ball_2 : 0 < (L : ℝ) * a.im := mul_pos (by exact_mod_cast hL) ha
  obtain ⟨t, ht⟩ := exists_nat_gt (B ^ 2 / ((L : ℝ) * a.im))
  rw [div_lt_iff₀ h_analytic_on_ball_2] at ht
  have := hb t
  nlinarith

private lemma vanishing_on_infinite_set (S : Finset ℕ) (v : ℕ → ℂ) (K : Set ℂ) (hK : K.Infinite)
    (h : ∀ κ ∈ K, ∑ n ∈ S, κ ^ n * v n = 0) {m : ℕ} (hm : m ∈ S) : v m = 0 := by
  classical
  set P : Polynomial ℂ := ∑ n ∈ S, Polynomial.C (v n) * Polynomial.X ^ n with h_p_def_4
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hK.mono fun κ hκ => ?_
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, h_p_def_4, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h κ hκ]
    exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  have := congrArg (fun p => Polynomial.coeff p m) hP
  simpa [h_p_def_4, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hm] using this

theorem frame_symmetric_shift_implies_vanishing : main_theorem_implication_chain_6 := by
  intro hJC g M hg hM2 omega1_relation G hG m τ hτ
  classical
  obtain ⟨L, hL, hC⟩ := hJC g M hM2 omega1_relation
  set i0 : Fin g := ⟨0, hg⟩
  set w := multiplicity_on_sum_type g M with h_w_def_2
  have hfin := weightedHomogeneousComponent_finsupp (w := w) G
  set S := hfin.toFinset with h_s_def_3
  have hsum : G = ∑ n ∈ S, weightedHomogeneousComponent w n G := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent w G]
    exact finsum_eq_sum _ hfin
  set v : ℕ → ℂ := fun n => aeval (combined_theta_on_sum_type M τ) (weightedHomogeneousComponent w n G)
    with v_def_2
  have key : ∀ t : ℕ, ∃ κ : ℂ, κ ^ 2 = 1 + ((L : ℂ) * t) * τ i0 i0 ∧
      ∑ n ∈ S, κ ^ n * v n = 0 := by
    intro t
    set is_zariski_closed_up_to_degree : Matrix (Fin g) (Fin g) ℤ := single i0 i0 ((L : ℤ) * t) with h_c_le_t
    have hsymm : is_zariski_closed_up_to_degree.IsSymm := by simp [h_c_le_t, Matrix.IsSymm, Matrix.transpose_single]
    have hdvd : ∀ i j, (L : ℤ) ∣ is_zariski_closed_up_to_degree i j := by
      intro i j
      simp only [h_c_le_t, Matrix.single_apply]
      split_ifs <;> simp
    obtain ⟨-, h_well_defined, κ, hκ, hθ, hW⟩ := hC is_zariski_closed_up_to_degree hsymm hdvd τ hτ
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : is_zariski_closed_up_to_degree.map (Int.cast : ℤ → ℂ) = single i0 i0 ((L : ℂ) * t) := by
      ext i j
      simp only [h_c_le_t, Matrix.map_apply, Matrix.single_apply]
      split_ifs <;> simp
    refine ⟨κ, ?_, ?_⟩
    · rw [hκ, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, rank_one_perturbation_det]
    · have complex_sign_to_zmod2 : combined_theta_on_sum_type M (τ * (is_zariski_closed_up_to_degree.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) =
          fun s => κ ^ w s * combined_theta_on_sum_type M τ s := by
        funext s
        rcases s with c | f
        · simp [combined_theta_on_sum_type, h_w_def_2, multiplicity_on_sum_type, hθ]
        · simp [combined_theta_on_sum_type, h_w_def_2, multiplicity_on_sum_type, hW]
      have h0 := hG _ h_well_defined
      rw [complex_sign_to_zmod2, hsum, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [v_def_2, aeval_eq_eval]
      rw [weighted_homogeneous_eval_scaling_gaussian_theta_transformations_3 w (weightedHomogeneousComponent_isWeightedHomogeneous n G)]
  choose κ hκ house_zero_eq_zero_house_function_and_theta_polynomials using key
  have hasFDeriv_im_of_hasDerivAt : 0 < (τ i0 i0).im := by
    have := hτ.2.diag_pos (i := i0)
    simpa using this
  have hinf := infinite_range_of_quadratic_sequence (τ i0 i0) hasFDeriv_im_of_hasDerivAt L hL κ hκ
  by_cases hm : m ∈ S
  · exact vanishing_on_infinite_set S v _ hinf (by rintro _ ⟨t, rfl⟩; exact house_zero_eq_zero_house_function_and_theta_polynomials t) hm
  · have hcomp : weightedHomogeneousComponent w m G = 0 := by
      by_contra kernel_nonzero
      exact hm ((Set.Finite.mem_toFinset hfin).2 kernel_nonzero)
    simp [hcomp]

end bounded_height_framework_2.gaussian_theta_transformations
