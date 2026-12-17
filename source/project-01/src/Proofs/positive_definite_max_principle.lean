module
public import Proofs.theta_transformation_psd
public import Proofs.symplectic_block_relations

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix

variable {g : ℕ}

private theorem imaginary_unit_matrix_property_gaussian_theta_transformations_2 : symmetric_positive_definite_complex_matrix (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [h]
  exact Matrix.PosDef.one

private theorem matrix_op_one_is_identity (τ : Matrix (Fin g) (Fin g) ℂ) :
    fractional_linear_transformation 1 τ = τ := by
  have h₁ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h₂ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have h₃ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have h₄ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp [fractional_linear_transformation, upper_block_linear_action, lower_block_linear_action, h₁, h₂, h₃, h₄]

private theorem positive_def_implies_has_mem {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hτ : imaginary_part_lower_bound_condition c τ) : symmetric_positive_definite_complex_matrix τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · rw [star_trivial]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have hsum : 0 < ∑ i, (τ i i).im * x i ^ 2 :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hc.le.trans (hτ.1 i)) (sq_nonneg _))
        ⟨j, Finset.mem_univ _, mul_pos (hc.trans_le (hτ.1 j)) (by positivity)⟩
    exact lt_of_lt_of_le (mul_pos hc hsum) (hτ.2.2.1 x)

private theorem symm_matrix_set_isCompact {c : ℝ} (R : ℝ) (hc : 0 < c) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ imaginary_part_lower_bound_condition c τ ∧ ∑ j, (τ j j).im ≤ R} := by
  have height_product_bound_height_invariance_and_dependence : IsCompact (Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
      Metric.closedBall (0 : ℂ) (1 / 2 + R / c) : Set (Matrix (Fin g) (Fin g) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine height_product_bound_height_invariance_and_dependence.of_isClosed_subset ?_ ?_
  · have he : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j :=
      fun i j => continuous_id.matrix_elem i j
    have hY : Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ.map Complex.im :=
      continuous_id.matrix_map Complex.continuous_im
    simp only [imaginary_part_lower_bound_condition, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (((isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (he i i))).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (he i j)).abs)
        ((Complex.continuous_im.comp (he i i)).min (Complex.continuous_im.comp (he j j)))).inter
      ((isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (he i i)).mul continuous_const))
        (continuous_const.dotProduct (hY.matrix_mulVec continuous_const))).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (he i j)).abs continuous_const)))).inter
      (isClosed_le (continuous_finsetSum _ fun j _ => Complex.continuous_im.comp (he j j))
        continuous_const))
  · rintro τ ⟨-, hτ, hR⟩
    simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, forall_const]
    intro i j
    have hii : (τ i i).im ≤ R := by
      refine le_trans ?_ hR
      exact Finset.single_le_sum (f := fun j => (τ j j).im)
        (fun j _ => hc.le.trans (hτ.1 j)) (Finset.mem_univ i)
    have hasFDeriv_im_of_hasDerivAt : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans hii
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := add_le_add (hτ.2.2.2 i j) hasFDeriv_im_of_hasDerivAt

theorem maximum_principle_conjecture_holds : maximum_principle_conjecture := by
  intro g c a ι _ _ F hc ha h_main_bound_3 hcont dg_deg_bot_eq h_cont
  set s : ι → Matrix (Fin g) (Fin g) ℂ → ℝ :=
    fun i τ => ‖F i τ‖ * (τ.map Complex.im).det ^ a with h_s_def
  have hnn : ∀ i τ, symmetric_positive_definite_complex_matrix τ → 0 ≤ s i τ := fun i τ hτ =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hτ.2.det_pos.le a)
  have h_valuation_filtration : ∀ j τ, symmetric_positive_definite_complex_matrix τ →
      ∃ k τ', symmetric_positive_definite_complex_matrix τ' ∧ imaginary_part_lower_bound_condition c τ' ∧ s j τ = s k τ' := by
    intro j τ hτ
    obtain ⟨γ, hγ, hden_2⟩ := h_main_bound_3 τ hτ
    obtain ⟨-, h_sig_le_lam, hmul⟩ := symplectic_action_well_definedness_instance g γ hγ τ hτ
    let witness_4 : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
    have hinv : ((witness_4⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
        ∈ symplecticGroup (Fin g) ℤ := (witness_4⁻¹).2
    obtain ⟨k, hk⟩ := dg_deg_bot_eq _ hinv j
    refine ⟨k, _, h_sig_le_lam, hden_2, ?_⟩
    have h1 : fractional_linear_transformation ((witness_4⁻¹ : symplecticGroup (Fin g) ℤ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (fractional_linear_transformation γ τ) = τ := by
      rw [← hmul _ hinv]
      have h2 : ((witness_4⁻¹ : symplecticGroup (Fin g) ℤ) :
          Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 :=
        congrArg Subtype.val (inv_mul_cancel witness_4)
      rw [h2, matrix_op_one_is_identity]
    have h3 := hk _ h_sig_le_lam
    rw [h1] at h3
    exact h3
  obtain ⟨τr, imag_part_lower_bound_2⟩ : ∃ τ, symmetric_positive_definite_complex_matrix τ ∧ imaginary_part_lower_bound_condition c τ := by
    obtain ⟨γ, hγ, hden_2⟩ := h_main_bound_3 _ imaginary_unit_matrix_property_gaussian_theta_transformations_2
    exact ⟨_, (symplectic_action_well_definedness_instance g γ hγ _ imaginary_unit_matrix_property_gaussian_theta_transformations_2).2.1, hden_2⟩
  suffices H : ∃ i τ₀, symmetric_positive_definite_complex_matrix τ₀ ∧ imaginary_part_lower_bound_condition c τ₀ ∧
      ∀ j τ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ → s j τ ≤ s i τ₀ by
    obtain ⟨i, τ₀, h0, zero_in_ball_4, hmax⟩ := H
    refine ⟨i, τ₀, h0, zero_in_ball_4, fun j τ hτ => ?_⟩
    obtain ⟨k, τ', h', h'r, he⟩ := h_valuation_filtration j τ hτ
    show s j τ ≤ s i τ₀
    rw [he]
    exact hmax k τ' h' h'r
  by_cases hpos : ∃ i τ, symmetric_positive_definite_complex_matrix τ ∧ imaginary_part_lower_bound_condition c τ ∧ 0 < s i τ
  swap
  · push Not at hpos
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, τr, imag_part_lower_bound_2.1, imag_part_lower_bound_2.2, fun j τ hτ h_tau_bound_3 =>
      (hpos j τ hτ h_tau_bound_3).trans (hnn i₀ τr imag_part_lower_bound_2.1)⟩
  obtain ⟨i₁, τ₁, h₁, h_tau_prop, h_pos_last⟩ := hpos
  obtain ⟨R, hR⟩ := h_cont (s i₁ τ₁ / 2) (by positivity)
  have hK := symm_matrix_set_isCompact (g := g) R hc
  set K := {τ : Matrix (Fin g) (Fin g) ℂ |
    τ.IsSymm ∧ imaginary_part_lower_bound_condition c τ ∧ ∑ j, (τ j j).im ≤ R} with h_k_def
  have hKs : K ⊆ {τ | symmetric_positive_definite_complex_matrix τ} := fun τ hτ => positive_def_implies_has_mem hc hτ.1 hτ.2.1
  have h_tau1_in_k : τ₁ ∈ K := by
    refine ⟨h₁.1, h_tau_prop, ?_⟩
    by_contra h
    push Not at h
    have := hR i₁ τ₁ h₁ h_tau_prop h.le
    linarith
  have h_continuous_on_13 : ∀ i, ContinuousOn (s i) K := fun i =>
    ((hcont i).mono hKs).norm.mul ((Real.continuous_rpow_const ha).comp
      (continuous_id.matrix_map Complex.continuous_im).matrix_det).continuousOn
  choose h_max_point result_component h_max_on_point using fun i => hK.exists_isMaxOn ⟨τ₁, h_tau1_in_k⟩ (h_continuous_on_13 i)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => s i (h_max_point i)
  refine ⟨i, h_max_point i, hKs (result_component i), (result_component i).2.1, fun j τ hτ h_tau_bound_3 => ?_⟩
  by_cases ht : R ≤ ∑ j, (τ j j).im
  · have h4 := hR j τ hτ h_tau_bound_3 ht
    have h5 : s i₁ τ₁ ≤ s i₁ (h_max_point i₁) := isMaxOn_iff.mp (h_max_on_point i₁) τ₁ h_tau1_in_k
    have reduction_coordinate_height_dichotomy := hi i₁
    linarith
  · push Not at ht
    exact (isMaxOn_iff.mp (h_max_on_point j) τ ⟨hτ.1, h_tau_bound_3, ht.le⟩).trans (hi j)

end bounded_height_framework_2.gaussian_theta_transformations
