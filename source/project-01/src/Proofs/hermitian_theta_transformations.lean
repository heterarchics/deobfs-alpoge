module
public import Proofs.jacobian_vanishing_ideal

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma theta_shift_integer_gaussian_theta_transformations_2 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (w : Fin g → ℂ) (m q : Fin g → ℤ) (c : derivation_rank_kernel_structure g M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ (w + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m) + int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • q)) c =
      exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m) ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m))) -
        2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m) ⬝ᵥ w)) * theta_series_with_shift_gaussian_theta_transformations_3 M τ w c := by
  have omega1_relation : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set m' : Fin g → ℂ := int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m) with hm'
  set q' : Fin g → ℂ := int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • q) with hq'
  have key : ∀ u : Fin g → ℂ, (u + m') ⬝ᵥ τ *ᵥ (u + m') =
      u ⬝ᵥ τ *ᵥ u + 2 * (u ⬝ᵥ τ *ᵥ m') + m' ⬝ᵥ τ *ᵥ m' := by
    intro u
    have hs : m' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m' := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hs]
    ring
  unfold theta_series_with_shift_gaussian_theta_transformations_3
  conv_rhs => rw [← (Equiv.addRight ((M : ℤ) • m)).tsum_eq, ← tsum_mul_left]
  congr 1
  funext n
  simp only [Equiv.coe_addRight]
  set bM : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with bm_def
  set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hu
  have ratio_le_sum_cross : (fun j => (((n + (M : ℤ) • m) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u + m' := by
    funext j
    simp [hu, hm', int_to_complex_embedding_gaussian_theta_transformations_2]
    ring
  have hz : (fun j => (w + τ *ᵥ m' + q') j + ((c.2 j : ℕ) : ℂ) / M) =
      (w + bM) + τ *ᵥ m' + q' := by
    funext j
    simp [bm_def]
    ring
  have hw : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + bM := by
    funext j
    simp [bm_def]
  simp only [ratio_le_sum_cross, hz, hw]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j - m j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hN : u ⬝ᵥ q' - m' ⬝ᵥ bM = ((∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j -
      m j * ((c.2 j : ℕ) : ℤ)) : ℤ) : ℂ) := by
    simp only [dotProduct, hu, hq', hm', bm_def, int_to_complex_embedding_gaussian_theta_transformations_2, ← Finset.sum_sub_distrib, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [key]
  simp only [dotProduct_add, add_dotProduct]
  linear_combination (2 * Real.pi * I) * hN

private def symmetric_matrix_entry (D : Matrix (Fin g) (Fin g) ℂ) : upper_triangle_indices g → ℂ :=
  fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.1 / 2 else D p.1.1 p.1.2

private lemma hermitian_symmetrization_continuous : Continuous (symmetric_matrix_entry (g := g)) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [symmetric_matrix_entry, h, ite_true]
    fun_prop
  · simp only [symmetric_matrix_entry, h, ite_false]
    fun_prop

private lemma symm_matrix_sum_decomposition {D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) :
    ∑ p, symmetric_matrix_entry D p • symmetric_single_entry_matrix p = D := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, symmetric_single_entry_matrix, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Fintype.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [symmetric_matrix_entry, hij.ne]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [symmetric_matrix_entry]; ring
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [symmetric_matrix_entry, hij.ne, hD.apply]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => hp (Subtype.ext (Prod.ext h.2 h.1))
      simp [h1, h2]

private lemma tendsto_matrix_function_continuity (hS : local_smoothness_prop) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) {w : Fin g → ℂ} (c : derivation_rank_kernel_structure g M)
    {mat_seq : ℕ → Matrix (Fin g) (Fin g) ℂ} {ws : ℕ → Fin g → ℂ} (hsym : ∀ k, (mat_seq k).IsSymm)
    (h_tendsto_11 : Tendsto mat_seq atTop (𝓝 τ)) (hws : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun k => theta_series_with_shift_gaussian_theta_transformations_3 M (mat_seq k) (ws k) c) atTop (𝓝 (theta_series_with_shift_gaussian_theta_transformations_3 M τ w c)) := by
  obtain ⟨ε, hε, -, hcd⟩ := hS g M τ hτ
  have hcont : ContinuousAt (fun p : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) =>
      theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ p.1) p.2 c) (0, w) :=
    (hcd c).continuousOn.continuousAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hε, trivial⟩)
  have h1 : Tendsto (fun k => symmetric_matrix_entry (mat_seq k - τ)) atTop (𝓝 0) := by
    have := ((hermitian_symmetrization_continuous.comp
      (continuous_id.sub (continuous_const (y := τ)))).tendsto τ).comp h_tendsto_11
    have h0 : symmetric_matrix_entry (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
      ext p; simp [symmetric_matrix_entry]
    simpa [Function.comp_def, h0] using this
  have := hcont.tendsto.comp (h1.prodMk_nhds hws)
  have eventually_near_zero : ∀ k, tau_deformation_by_basis τ (symmetric_matrix_entry (mat_seq k - τ)) = mat_seq k := fun k => by
    rw [tau_deformation_by_basis, symm_matrix_sum_decomposition ((hsym k).sub hτ.1)]; abel
  have h0 : tau_deformation_by_basis τ 0 = τ := by simp [tau_deformation_by_basis]
  convert this using 2 with k
  · simp only [Function.comp_apply, eventually_near_zero]
  · simp only [h0]


private lemma positive_def_implies_has_mem {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hr : imaginary_part_lower_bound_condition c τ) : symmetric_positive_definite_complex_matrix τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h1 := hr.2.2.1 x
    have hpos : 0 < ∑ k, (τ k k).im * x k ^ 2 := by
      apply Finset.sum_pos' (fun k _ => mul_nonneg (hc.le.trans (hr.1 k)) (sq_nonneg _))
      exact ⟨i, Finset.mem_univ _, mul_pos (hc.trans_le (hr.1 i))
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩
    simpa using (mul_pos hc hpos).trans_le h1

private lemma compact_symmetric_matrix_set {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ imaginary_part_lower_bound_condition c τ ∧ ∑ i, (τ i i).im ≤ R} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
    isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (1 / 2 + R / c))
  · have h_main_bound_3 : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ | imaginary_part_lower_bound_condition c τ} := by
      simp only [imaginary_part_lower_bound_condition, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact isClosed_iInter fun i => isClosed_le continuous_const
          (Complex.continuous_im.comp (continuous_id.matrix_elem i i))
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (continuous_const.mul (Complex.continuous_im.comp
            (continuous_id.matrix_elem i j)).abs)
          ((Complex.continuous_im.comp (continuous_id.matrix_elem i i)).min
            (Complex.continuous_im.comp (continuous_id.matrix_elem j j)))
      · refine isClosed_iInter fun m => isClosed_le ?_ ?_
        · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_im.comp (continuous_id.matrix_elem i i)).mul continuous_const)
        · simp only [dotProduct, mulVec, Matrix.map_apply]
          exact continuous_finsetSum _ fun i _ => continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (Complex.continuous_im.comp (continuous_id.matrix_elem i j)).mul continuous_const)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (Complex.continuous_re.comp (continuous_id.matrix_elem i j)).abs continuous_const
    simp only [Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter h_main_bound_3 ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_le (continuous_finsetSum _ fun i _ =>
        Complex.continuous_im.comp (continuous_id.matrix_elem i i)) continuous_const
  · rintro τ ⟨hs, hr, pred_trace⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    have hii : (τ i i).im ≤ R :=
      (Finset.single_le_sum (fun k _ => hc.le.trans (hr.1 k)) (Finset.mem_univ i)).trans pred_trace
    have hij : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc]
      nlinarith [hr.2.1 i j, min_le_left (τ i i).im (τ j j).im]
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := by linarith [hr.2.2.2 i j]


private lemma approximate_integer_vector_decomposition {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (w : Fin g → ℂ) :
    ∃ m q : Fin g → ℤ, ‖w - τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m) - int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • q)‖ ≤
      M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
  classical
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with hY
  have det_bound_divisibility : IsUnit Y.det := (hτ.2.det_pos).ne'.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ (fun j => (w j).im) with ha
  have h_decomp_14 : Y *ᵥ a = fun j => (w j).im := by
    rw [ha, mulVec_mulVec, mul_nonsing_inv _ det_bound_divisibility, one_mulVec]
  set b : Fin g → ℝ := fun i => (w i - ∑ j, τ i j * (a j : ℂ)).re with hb
  have h_linear_eq : ∀ i, w i - ∑ j, τ i j * (a j : ℂ) = (b i : ℂ) := by
    intro i
    apply Complex.ext
    · simp [hb]
    · have h := congrFun h_decomp_14 i
      simp only [mulVec, dotProduct, hY, map_apply] at h
      simp [Complex.im_sum, Complex.mul_im, h]
  have m_pos_x : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ∀ x : ℝ, 0 ≤ x - M * ⌊x / M⌋ ∧ x - M * ⌊x / M⌋ ≤ M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ m_pos_x] at h1
    rw [div_lt_iff₀ m_pos_x] at h2
    constructor <;> nlinarith
  refine ⟨fun j => ⌊a j / M⌋, fun j => ⌊b j / M⌋, ?_⟩
  have key : ∀ i, (w - τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • fun j => ⌊a j / M⌋) -
      int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • fun j => ⌊b j / M⌋)) i =
      ∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ) := by
    intro i
    have h := h_linear_eq i
    simp only [Pi.sub_apply, mulVec, dotProduct, int_to_complex_embedding_gaussian_theta_transformations_2, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← h]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnn : (0 : ℝ) ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [key i]
  calc ‖∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ)‖
      ≤ ∑ j, ‖τ i j‖ * M + M := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hfl (a j)], (hfl (a j)).2⟩)
            (norm_nonneg _)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith [hfl (b i)], (hfl (b i)).2⟩
    _ ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
        rw [← Finset.sum_mul]
        have : ∑ j, ‖τ i j‖ ≤ ∑ i, ∑ j, ‖τ i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖τ i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
        nlinarith


private lemma scalar_limit_in_nonzero_direction {ι : Type*} {a : ℕ → ℂ} {v : ℕ → ι → ℂ}
    {v₀ x : ι → ℂ} (ratio_le_sum_cross : Tendsto v atTop (𝓝 v₀)) (hx : Tendsto (fun k => a k • v k) atTop (𝓝 x))
    (kernel_nonzero : v₀ ≠ 0) : ∃ b : ℂ, x = b • v₀ := by
  obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero (funext h)
  have tendsto_v : Tendsto (fun k => v k i) atTop (𝓝 (v₀ i)) := (tendsto_pi_nhds.mp ratio_le_sum_cross) i
  have hxi : Tendsto (fun k => a k * v k i) atTop (𝓝 (x i)) := (tendsto_pi_nhds.mp hx) i
  have ha : Tendsto a atTop (𝓝 (x i / v₀ i)) := by
    refine (hxi.div tendsto_v hi).congr' ?_
    filter_upwards [tendsto_v.eventually_ne hi] with k hk
    simp only [Pi.div_apply]
    field_simp
  exact ⟨x i / v₀ i, tendsto_nhds_unique hx (ha.smul ratio_le_sum_cross)⟩

private lemma matrix_op_one_is_identity (τ : Matrix (Fin g) (Fin g) ℂ) :
    fractional_linear_transformation (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h_block_one : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h_off_diag_zero : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have block_two_two_one : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp only [fractional_linear_transformation, upper_block_linear_action, lower_block_linear_action, h_block_one, h_off_diag_zero, frame_e2_minus_e1_nonzero_frame_lambda_nonzero_and_j_invariant, block_two_two_one]
  simp

private lemma symplectic_action_surjectivity (h_intro_assumption_3 : symplectic_action_well_definedness)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    ∃ τ₀, symmetric_positive_definite_complex_matrix τ₀ ∧ fractional_linear_transformation γ τ₀ = τ := by
  have hinv : γ⁻¹ ∈ symplecticGroup (Fin g) ℤ := by
    have h := (⟨γ, hγ⟩⁻¹ : symplecticGroup (Fin g) ℤ).2
    rwa [SymplecticGroup.coe_inv'] at h
  refine ⟨fractional_linear_transformation γ⁻¹ τ, (h_intro_assumption_3 g _ hinv τ hτ).2.1, ?_⟩
  rw [← (h_intro_assumption_3 g _ hinv τ hτ).2.2 γ hγ, Matrix.mul_nonsing_inv _ (SymplecticGroup.symplectic_det hγ),
    matrix_op_one_is_identity]

private lemma theta_function_even_modulus_compatibility {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (h : derivation_rank_kernel_structure g 2) :
    ∃ c : derivation_rank_kernel_structure g M, theta_series_with_shift_gaussian_theta_transformations_3 M τ w c = theta_series_with_shift_gaussian_theta_transformations_3 2 τ w h := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 0 < k := by omega
  have hlt : ∀ a : Fin 2, k * (a : ℕ) < 2 * k := fun a => by
    have := a.isLt
    interval_cases (a : ℕ) <;> omega
  have key : ∀ a : ℕ, ((k * a : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ) = (a : ℂ) / ((2 : ℕ) : ℂ) := by
    intro a
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  refine ⟨(fun j => ⟨k * h.1 j, hlt _⟩, fun j => ⟨k * h.2 j, hlt _⟩), ?_⟩
  simp only [theta_series_with_shift_gaussian_theta_transformations_3, key]

private lemma root_of_unity_subsequence_extraction {M : ℕ} (hM : 0 < M)
    (π : ℕ → derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : ℕ → derivation_rank_kernel_structure g M → ℂ)
    (hζ : ∀ k c, ζ k c ^ (8 * M ^ 2) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ π₀ h_q_4, ∀ k, π (φ k) = π₀ ∧ ζ (φ k) = h_q_4 := by
  let S : Set ((derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) × (derivation_rank_kernel_structure g M → ℂ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ => {z : ℂ | z ^ (8 * M ^ 2) = 1})
  have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite := by
    refine (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots (by positivity : 0 < 8 * M ^ 2)] using hz
  have hfin : S.Finite := Set.finite_univ.prod (Set.Finite.pi fun _ => hroots)
  have := hfin.to_subtype
  let f : ℕ → S := fun k => ⟨(π k, ζ k), ⟨trivial, fun c _ => hζ k c⟩⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  replace hy := Set.infinite_coe_iff.mp hy
  refine ⟨Nat.nth (fun k => f k ∈ ({y} : Set S)), Nat.nth_strictMono hy, y.1.1, y.1.2,
    fun k => ?_⟩
  have h := congrArg Subtype.val (Set.mem_singleton_iff.mp (Nat.nth_mem_of_infinite hy k))
  exact Prod.ext_iff.mp h

private lemma limit_in_theta_space (h_intro_assumption_3 : symplectic_action_well_definedness)
    (local_smoothness : local_smoothness_prop) (h_level2_nonvanishing : level_two_nonvanishing_gaussian_theta_transformations) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {C δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c₀ τ →
      (∃ c' : derivation_rank_kernel_structure g M, δ ≤ ‖theta_series_zero_linear_term M τ c'‖) ∧
      (∀ c' : derivation_rank_kernel_structure g M, ‖theta_series_zero_linear_term M τ c'‖ ≤ C) ∧
      ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
        ‖eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    (π₀ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (h_q_4 : derivation_rank_kernel_structure g M → ℂ)
    (h_36 : ∀ c, h_q_4 c ^ (8 * M ^ 2) = 1)
    (h_finset_property : ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
      good_finset_gaussian_theta_transformations M (T.map π₀.toEmbedding))
    (γ : ℕ → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hγ : ∀ k, γ k ∈ symplecticGroup (Fin g) ℤ)
    (group_convolution_form : ∀ k, ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
        ∀ (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M),
          theta_series_with_shift_gaussian_theta_transformations_3 M (fractional_linear_transformation (γ k) τ) (A *ᵥ z) (π₀ c) =
            s * h_q_4 c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)
    (τ : ℕ → Matrix (Fin g) (Fin g) ℂ) (hτ : ∀ k, symmetric_positive_definite_complex_matrix (τ k))
    (h_gamma_bound_7 : ∀ k, imaginary_part_lower_bound_condition c₀ (fractional_linear_transformation (γ k) (τ k)))
    (z : ℕ → Fin g → ℂ) (s r : ℕ → ℂ) {x : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ}
    (h_tendsto_sum : Tendsto (fun k => Sum.elim (s k • eval_tau_at_c M (τ k))
      (r k • fun c => theta_series_with_shift_gaussian_theta_transformations_3 M (τ k) (z k) c)) atTop (𝓝 x))
    {T : Finset (derivation_rank_kernel_structure g M)} (hT : good_finset_gaussian_theta_transformations M T)
    (eval_nonzero_5 : eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) :
    x ∈ parametric_solution_set g M := by
  set U := fun k => Sum.elim (s k • eval_tau_at_c M (τ k))
    (r k • fun c => theta_series_with_shift_gaussian_theta_transformations_3 M (τ k) (z k) c) with hU
  choose σ A N hσ hA hN using fun k => group_convolution_form k (τ k) (hτ k)
  set τ' := fun k => fractional_linear_transformation (γ k) (τ k) with def_tau_prime
  have hτ' : ∀ k, symmetric_positive_definite_complex_matrix (τ' k) := fun k => (h_intro_assumption_3 g _ (hγ k) _ (hτ k)).2.1
  have coeff_ne_zero_7 : ∀ c, h_q_4 c ≠ 0 := fun c h => by
    have := h_36 c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have h_norm_eq_one : ∀ c, ‖h_q_4 c‖ = 1 := fun c => norm_eq_one_of_pow_eq_one (h_36 c) (by positivity)
  set lam : ℕ → ℂ := fun k => s k * (σ k)⁻¹ with is_homogeneous_5
  set v : ℕ → derivation_rank_kernel_structure g M → ℂ :=
    fun k c => (h_q_4 c)⁻¹ * theta_series_with_shift_gaussian_theta_transformations_3 M (τ' k) 0 (π₀ c) with ratio_le_sum_cross
  have first_map_eq : ∀ k c, U k (Sum.inl c) = lam k * v k c := by
    intro k c
    have h := hN k 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    simp only [hU, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, eval_tau_at_c, theta_series_zero_linear_term, is_homogeneous_5, ratio_le_sum_cross,
      def_tau_prime, h]
    field_simp [hσ k, coeff_ne_zero_7 c]
  choose m q integrality_iff_real_cast using fun k => approximate_integer_vector_decomposition hM (hτ' k) (A k *ᵥ z k)
  set w : ℕ → Fin g → ℂ := fun k => A k *ᵥ z k - τ' k *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m k) -
    int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • q k) with hw
  set mu : ℕ → ℂ := fun k => r k * (σ k * exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ *
    exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m k) ⬝ᵥ τ' k *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m k))) -
      2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m k) ⬝ᵥ w k)) with h_mu_bound_2
  set v2 : ℕ → derivation_rank_kernel_structure g M → ℂ :=
    fun k c => (h_q_4 c)⁻¹ * theta_series_with_shift_gaussian_theta_transformations_3 M (τ' k) (w k) (π₀ c) with global_presentation_existence_conjecture_trivial
  have h_second_in_k0 : ∀ k c, U k (Sum.inr c) = mu k * v2 k c := by
    intro k c
    have h1 := hN k (z k) c
    have h2 := theta_shift_integer_gaussian_theta_transformations_2 hM (hτ' k).1 (w k) (m k) (q k) (π₀ c)
    have hsum : w k + τ' k *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m k) + int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • q k) =
        A k *ᵥ z k := by
      simp only [hw]
      abel
    rw [hsum] at h2
    simp only [def_tau_prime] at h2
    rw [h2] at h1
    simp only [hU, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, h_mu_bound_2, global_presentation_existence_conjecture_trivial]
    have he : exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)) ≠ 0 := Complex.exp_ne_zero _
    have hθ : theta_series_with_shift_gaussian_theta_transformations_3 M (τ k) (z k) c = (σ k * h_q_4 c * exp (Real.pi * I *
        (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ * (exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m k) ⬝ᵥ
        τ' k *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m k))) - 2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 ((M : ℤ) • m k) ⬝ᵥ
        w k)) * theta_series_with_shift_gaussian_theta_transformations_3 M (τ' k) (w k) (π₀ c)) := by
      rw [h1]
      field_simp [hσ k, coeff_ne_zero_7 c, he]
    rw [hθ]
    field_simp [hσ k, coeff_ne_zero_7 c, he]
  obtain ⟨transcendence_valuation_approximation, h_bounded_6⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto U h_tendsto_sum)
  have h_lam_norm_bound : ∀ k, ‖lam k‖ ≤ transcendence_valuation_approximation / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hB (τ' k) (hτ' k) (h_gamma_bound_7 k)).1
    have h1 : ‖U k (Sum.inl (π₀.symm c'))‖ ≤ transcendence_valuation_approximation :=
      (norm_le_pi_norm (U k) _).trans (h_bounded_6 _ ⟨k, rfl⟩)
    rw [first_map_eq, ratio_le_sum_cross] at h1
    simp only [Equiv.apply_symm_apply, norm_mul, norm_inv, h_norm_eq_one, inv_one, one_mul] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have h_eval_product : ∀ k, eval (fun c => U k (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) =
      ∏ c ∈ T, U k (Sum.inl c) := fun k => by simp [product_of_variables_gaussian_theta_transformations, map_prod]
  have h_eval_norm_bound_2 : ∀ k, ‖eval (fun c => U k (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T)‖ ≤
      (transcendence_valuation_approximation / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) := by
    intro k
    have hT' := (hB (τ' k) (hτ' k) (h_gamma_bound_7 k)).2.2 _ (h_finset_property T hT)
    have he : eval (eval_tau_at_c M (τ' k)) (product_of_variables_gaussian_theta_transformations (T.map π₀.toEmbedding)) =
        ∏ c ∈ T, theta_series_with_shift_gaussian_theta_transformations_3 M (τ' k) 0 (π₀ c) := by
      simp [product_of_variables_gaussian_theta_transformations, map_prod, eval_tau_at_c, theta_series_zero_linear_term, Finset.prod_map]
    rw [he] at hT'
    rw [h_eval_product, norm_prod]
    simp only [first_map_eq, ratio_le_sum_cross, norm_mul, norm_inv, h_norm_eq_one, inv_one, one_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← norm_prod]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h_lam_norm_bound k) _) hT' (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (h_lam_norm_bound 0)) _)
  have h_tendsto_eval : Tendsto (fun k => eval (fun c => U k (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T)) atTop
      (𝓝 (eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T))) := by
    have hypothesis_name : ∀ c, Tendsto (fun k => U k (Sum.inl c)) atTop (𝓝 (x (Sum.inl c))) :=
      fun c => (tendsto_pi_nhds.mp h_tendsto_sum) (Sum.inl c)
    simp only [h_eval_product]
    rw [show eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) = ∏ c ∈ T, x (Sum.inl c) by
      simp [product_of_variables_gaussian_theta_transformations, map_prod]]
    exact tendsto_finsetProd _ fun c _ => hypothesis_name c
  set η := ‖eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T)‖ / 2 with hη
  have h_cc_nonzero : 0 < η := by positivity
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ k in atTop, η < ‖eval (fun c => U k (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T)‖ :=
    h_tendsto_eval.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr eval_nonzero_5)))
  set K := (transcendence_valuation_approximation / δ) ^ T.card * C with hK
  set R := (Real.log K - Real.log η) / δ with hR
  have pred_trace : ∀ᶠ k in atTop, ∑ i, (τ' k i i).im ≤ R := by
    filter_upwards [aeval_homogeneous_scaling_independence_valuation] with k hk
    have h := hk.trans_le (h_eval_norm_bound_2 k)
    rw [← mul_assoc, ← hK] at h
    have hK0 : 0 < K := by
      by_contra hK0
      push Not at hK0
      have : K * Real.exp (-(δ * ∑ i, (τ' k i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 (Real.exp_pos _).le
      linarith
    have hl := Real.log_lt_log h_cc_nonzero h
    rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    rw [hR, le_div_iff₀ hδ]
    linarith
  have delta_neighborhood : ∃ᶠ k in atTop, τ' k ∈ {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ imaginary_part_lower_bound_condition c₀ τ ∧ ∑ i, (τ i i).im ≤ R} :=
    (pred_trace.mono fun k hk => ⟨(hτ' k).1, h_gamma_bound_7 k, hk⟩).frequently
  have : FirstCountableTopology (Matrix (Fin g) (Fin g) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin g → Fin g → ℂ))
  obtain ⟨mat_seq, ⟨h_inner_property, h_property_5, -⟩, φ₁, hφ₁, h_phi_one⟩ :=
    (compact_symmetric_matrix_set hc₀ R).tendsto_subseq' delta_neighborhood
  have h_tendsto_11 : symmetric_positive_definite_complex_matrix mat_seq := positive_def_implies_has_mem hc₀ h_inner_property h_property_5
  have hβ : Tendsto (fun k => (M : ℝ) * (∑ i, ∑ j, ‖τ' (φ₁ k) i j‖ + 1)) atTop
      (𝓝 ((M : ℝ) * (∑ i, ∑ j, ‖mat_seq i j‖ + 1))) := by
    refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).add
      tendsto_const_nhds).const_mul _
    exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h_phi_one) i)) j).norm
  obtain ⟨inclusion_maps_integral_closure_into_val_ideal, bdd_above_witness⟩ := hβ.bddAbove_range
  have hwball : ∀ k, w (φ₁ k) ∈ Metric.closedBall (0 : Fin g → ℂ) inclusion_maps_integral_closure_into_val_ideal := fun k => by
    rw [mem_closedBall_zero_iff]
    exact (integrality_iff_real_cast (φ₁ k)).trans (bdd_above_witness ⟨k, rfl⟩)
  obtain ⟨ws, -, φ₂, hφ₂, h_limit⟩ := (isCompact_closedBall (0 : Fin g → ℂ) inclusion_maps_integral_closure_into_val_ideal).tendsto_subseq hwball
  set ψ := φ₁ ∘ φ₂ with hψ
  have strict_mono_4 : StrictMono ψ := hφ₁.comp hφ₂
  have h_tendsto_compose : Tendsto (fun k => τ' (ψ k)) atTop (𝓝 mat_seq) := h_phi_one.comp hφ₂.tendsto_atTop
  have h_tendsto_7 : Tendsto (fun k => w (ψ k)) atTop (𝓝 ws) := h_limit
  have tendsto_composition : Tendsto (fun k => U (ψ k)) atTop (𝓝 x) := h_tendsto_sum.comp strict_mono_4.tendsto_atTop
  have v_comp_psi_tendsto : Tendsto (fun k => v (ψ k)) atTop
      (𝓝 fun c => (h_q_4 c)⁻¹ * theta_series_with_shift_gaussian_theta_transformations_3 M mat_seq 0 (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendsto_matrix_function_continuity local_smoothness h_tendsto_11 (π₀ c) (fun k => (hτ' _).1)
      h_tendsto_compose tendsto_const_nhds).const_mul _
  have cons_le_sum_pairs : (fun c => (h_q_4 c)⁻¹ * theta_series_with_shift_gaussian_theta_transformations_3 M mat_seq 0 (π₀ c)) ≠ 0 := by
    obtain ⟨c', hc'⟩ := (hB mat_seq h_tendsto_11 h_property_5).1
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, coeff_ne_zero_7,
      false_or] at h'
    rw [theta_series_zero_linear_term, h', norm_zero] at hc'
    linarith
  have hx1 : Tendsto (fun k => lam (ψ k) • v (ψ k)) atTop (𝓝 fun c => x (Sum.inl c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← first_map_eq]
    exact (tendsto_pi_nhds.mp tendsto_composition) (Sum.inl c)
  obtain ⟨a, ha⟩ := scalar_limit_in_nonzero_direction v_comp_psi_tendsto hx1 cons_le_sum_pairs
  have tendsto_v2_psi : Tendsto (fun k => v2 (ψ k)) atTop
      (𝓝 fun c => (h_q_4 c)⁻¹ * theta_series_with_shift_gaussian_theta_transformations_3 M mat_seq ws (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendsto_matrix_function_continuity local_smoothness h_tendsto_11 (π₀ c) (fun k => (hτ' _).1)
      h_tendsto_compose h_tendsto_7).const_mul _
  have coeff_ne_zero_5 : (fun c => (h_q_4 c)⁻¹ * theta_series_with_shift_gaussian_theta_transformations_3 M mat_seq ws (π₀ c)) ≠ 0 := by
    obtain ⟨e, he⟩ := h_level2_nonvanishing g mat_seq h_tendsto_11 ws
    obtain ⟨c', hc'⟩ := theta_function_even_modulus_compatibility hM h2 mat_seq ws e
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, coeff_ne_zero_7,
      false_or] at h'
    exact he (hc' ▸ h')
  have hx2 : Tendsto (fun k => mu (ψ k) • v2 (ψ k)) atTop (𝓝 fun c => x (Sum.inr c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← h_second_in_k0]
    exact (tendsto_pi_nhds.mp tendsto_composition) (Sum.inr c)
  obtain ⟨b, hb⟩ := scalar_limit_in_nonzero_direction tendsto_v2_psi hx2 coeff_ne_zero_5
  obtain ⟨τ₀, h_tau0_nonneg, h_surj_image⟩ := symplectic_action_surjectivity h_intro_assumption_3 (hγ 0) h_tendsto_11
  obtain ⟨σ₀, A₀, N₀, h_convolution, hA₀, hN₀⟩ := group_convolution_form 0 τ₀ h_tau0_nonneg
  rw [h_surj_image] at hN₀
  have inv_mul_cancel_2 : A₀ *ᵥ (A₀⁻¹ *ᵥ ws) = ws := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA₀, one_mulVec]
  refine ⟨τ₀, h_tau0_nonneg, A₀⁻¹ *ᵥ ws, a * σ₀,
    b * σ₀ * exp (Real.pi * I * ((A₀⁻¹ *ᵥ ws) ⬝ᵥ N₀ *ᵥ (A₀⁻¹ *ᵥ ws))), ?_⟩
  funext i
  cases i with
  | inl c =>
    have h := hN₀ 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    have hx := congrFun ha c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, eval_tau_at_c, theta_series_zero_linear_term, hx, h]
    field_simp [coeff_ne_zero_7 c]
  | inr c =>
    have h := hN₀ (A₀⁻¹ *ᵥ ws) c
    rw [inv_mul_cancel_2] at h
    have hx := congrFun hb c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hx, h]
    field_simp [coeff_ne_zero_7 c]

public theorem closure_membership_main_result : main_implication_2_gaussian_theta_transformations := by
  intro h_intro_assumption_3 h_nonvanishing_frame h_symplectic_invariance local_smoothness h_decay_bound h_level2_nonvanishing g
  obtain ⟨c₀, hc₀, h_main_bound_3⟩ := h_nonvanishing_frame g
  obtain ⟨M₁, hM₁⟩ := h_decay_bound g c₀ hc₀
  refine ⟨4 * max M₁ 1, by positivity, fun M hM hdvd x hx hT _ => ?_⟩
  obtain ⟨T, hT, eval_nonzero_5⟩ := hT
  have h2 : 2 ∣ M := dvd_trans ⟨2 * max M₁ 1, by ring⟩ hdvd
  have hle : M₁ ≤ M := le_trans (by omega : M₁ ≤ 4 * max M₁ 1) (Nat.le_of_dvd hM hdvd)
  obtain ⟨C, δ, hδ, hB⟩ := hM₁ M hle
  obtain ⟨u, hu, h_tendsto_sum⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ z s r hu using hu
  choose γ hγ h_gamma_bound_7 using fun k => h_main_bound_3 (τ k) (hτ k)
  choose π ζ hζ h_finset_property group_convolution_form using fun k => h_symplectic_invariance g M h2 (γ k) (hγ k)
  obtain ⟨φ, hφ, π₀, h_q_4, h_root_unity⟩ := root_of_unity_subsequence_extraction hM π ζ hζ
  rw [show u = _ from funext hu] at h_tendsto_sum
  refine limit_in_theta_space h_intro_assumption_3 local_smoothness h_level2_nonvanishing hc₀ hM h2 hδ hB π₀ h_q_4
    (fun c => (h_root_unity 0).2 ▸ hζ (φ 0) c) (fun T hT => (h_root_unity 0).1 ▸ h_finset_property (φ 0) T hT)
    (fun k => γ (φ k)) (fun k => hγ (φ k)) (fun k => ?_) (fun k => τ (φ k)) (fun k => hτ (φ k))
    (fun k => h_gamma_bound_7 (φ k)) (fun k => z (φ k)) (fun k => s (φ k)) (fun k => r (φ k))
    (h_tendsto_sum.comp hφ.tendsto_atTop) hT eval_nonzero_5
  rw [← (h_root_unity k).1, ← (h_root_unity k).2]
  exact group_convolution_form (φ k)

end bounded_height_framework_2.gaussian_theta_transformations
