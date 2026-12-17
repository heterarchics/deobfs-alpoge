module
public import Proofs.twisted_lattice_sum

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology theta_deformation_limit

private theorem sum_diagonal_entries_eq_diag_sum {g : ℕ} (h : upper_triangle_indices g → ℝ) :
    ∑ p : upper_triangle_indices g, (if p.1.1 = p.1.2 then h p else 0) = ∑ i, h ⟨(i, i), le_rfl⟩ := by
  symm
  refine Fintype.sum_of_injective (fun i => (⟨(i, i), le_rfl⟩ : upper_triangle_indices g)) ?_ _ _ ?_ ?_
  · intro i i' hii
    simpa using congrArg (fun p : upper_triangle_indices g => p.1.1) hii
  · intro p hp
    rw [ite_eq_right_iff]
    intro he
    exact (hp ⟨p.1.1, Subtype.ext (Prod.ext rfl he)⟩).elim
  · intro i
    simp

private theorem pos_semidef_weighted_sum_nonneg {g : ℕ} {T : upper_triangle_indices g → ℤ}
    (hT : psd_quadratic_form T) {Z : Matrix (Fin g) (Fin g) ℝ} (morphism_evaluation_at_points : Z.PosSemidef) :
    0 ≤ ∑ p : upper_triangle_indices g, (T p : ℝ) * Z p.1.1 p.1.2 := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp morphism_evaluation_at_points
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun r _ => ?_
  have := hT (v r)
  convert this using 2 with p
  ring

private theorem imaginary_part_lower_bound_gaussian_theta_transformations {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (hr : imaginary_part_lower_bound_condition c τ)
    {T : upper_triangle_indices g → ℤ} (hT : psd_quadratic_form T) (j : Fin g) (hj : 1 ≤ T ⟨(j, j), le_rfl⟩) :
    c ^ 2 / 2 * (diagonal_sum_gaussian_theta_transformations_2 T : ℝ) + c / 2 * (τ j j).im ≤
      ∑ p : upper_triangle_indices g, (T p : ℝ) * (τ p.1.1 p.1.2).im := by
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with hY
  have h_im_symm : Y.IsSymm := hτ.1.map _
  set Z : Matrix (Fin g) (Fin g) ℝ := Y - c • Matrix.diagonal fun i => Y i i with z_def_3
  have morphism_evaluation_at_points : Z.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact h_im_symm.sub ((Matrix.isSymm_diagonal _).smul c)
    · intro x
      have h := hr.2.2.1 x
      simp only [star_trivial, z_def_3, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, sub_nonneg]
      convert h using 2
      simp only [dotProduct, hY, Matrix.map_apply, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  have hsplit : ∑ p : upper_triangle_indices g, (T p : ℝ) * (τ p.1.1 p.1.2).im =
      ∑ p : upper_triangle_indices g, (T p : ℝ) * Z p.1.1 p.1.2 +
        c * ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i := by
    rw [← sum_diagonal_entries_eq_diag_sum (fun p => (T p : ℝ) * Y p.1.1 p.1.1), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [z_def_3, hY, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.map_apply, smul_eq_mul]
    split_ifs <;> ring
  have hdiag : ∀ i, (0 : ℝ) ≤ T ⟨(i, i), le_rfl⟩ := fun i => by
    exact_mod_cast diagonal_entries_nonneg hT i
  have h_continuous_ext : ∀ i, c ≤ Y i i := fun i => by simpa [hY] using hr.1 i
  have hsum : c / 2 * (diagonal_sum_gaussian_theta_transformations_2 T : ℝ) + 1 / 2 * Y j j ≤
      ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i := by
    have h1 : ∀ i, c / 2 * (T ⟨(i, i), le_rfl⟩ : ℝ) + (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i / 2 ≤
        (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i := fun i => by
      nlinarith [mul_le_mul_of_nonneg_left (h_continuous_ext i) (hdiag i)]
    have h2 : (T ⟨(j, j), le_rfl⟩ : ℝ) * Y j j / 2 ≤
        ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i / 2 :=
      Finset.single_le_sum (f := fun i => (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i / 2)
        (fun i _ => div_nonneg (mul_nonneg (hdiag i) (hc.le.trans (h_continuous_ext i))) zero_le_two)
        (Finset.mem_univ j)
    have hj' : (1 : ℝ) ≤ T ⟨(j, j), le_rfl⟩ := by exact_mod_cast hj
    have h3 : 1 / 2 * Y j j ≤ (T ⟨(j, j), le_rfl⟩ : ℝ) * Y j j / 2 := by
      nlinarith [hc.le.trans (h_continuous_ext j)]
    have pred_trace : (diagonal_sum_gaussian_theta_transformations_2 T : ℝ) = ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) := by
      simp [diagonal_sum_gaussian_theta_transformations_2]
    calc c / 2 * (diagonal_sum_gaussian_theta_transformations_2 T : ℝ) + 1 / 2 * Y j j
        ≤ ∑ i, c / 2 * (T ⟨(i, i), le_rfl⟩ : ℝ) + ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i / 2 := by
          rw [pred_trace, Finset.mul_sum]; linarith
      _ ≤ ∑ i, (T ⟨(i, i), le_rfl⟩ : ℝ) * Y i i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => h1 i
  have h_diag_nonneg_2 : (τ j j).im = Y j j := by simp [hY]
  rw [hsplit, h_diag_nonneg_2]
  have := pos_semidef_weighted_sum_nonneg hT morphism_evaluation_at_points
  nlinarith [mul_le_mul_of_nonneg_left hsum hc.le]

private theorem norm_of_weighted_sum_exp {g : ℕ} (L : ℕ) (a : (upper_triangle_indices g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : upper_triangle_indices g → ℤ) :
    ‖twisted_lattice_sum L a τ T‖ =
      ‖a T‖ * Real.exp (-(2 * Real.pi * ∑ p : upper_triangle_indices g, (T p : ℝ) * (τ p.1.1 p.1.2).im) /
        L) := by
  unfold twisted_lattice_sum
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im, Finset.mul_sum]

private theorem imag_det_positive_upper_bound {g : ℕ} {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (hr : imaginary_part_lower_bound_condition c τ) (j : Fin g) (hj : ∀ i, (τ i i).im ≤ (τ j j).im) :
    0 < (τ.map Complex.im).det ∧
      (τ.map Complex.im).det ≤ (g.factorial : ℝ) * ((τ j j).im / c) ^ g := by
  refine ⟨hτ.2.det_pos, ?_⟩
  have hb : ∀ i k, AbsoluteValue.abs ((τ.map Complex.im) i k) ≤ (τ j j).im / c := by
    intro i k
    rw [le_div_iff₀ hc, AbsoluteValue.abs_apply, Matrix.map_apply, mul_comm]
    exact (hr.2.1 i k).trans ((min_le_left _ _).trans (hj i))
  have h := Matrix.det_le hb
  rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at h
  exact (le_abs_self _).trans h

private theorem imag_diagonal_matrix_weighted_sum {g : ℕ} (s : ℝ) (T : upper_triangle_indices g → ℤ) :
    ∑ p : upper_triangle_indices g, (T p : ℝ) *
        ((Matrix.diagonal fun _ : Fin g => (s : ℂ) * I) p.1.1 p.1.2).im =
      s * diagonal_sum_gaussian_theta_transformations_2 T := by
  classical
  rw [diagonal_sum_gaussian_theta_transformations_2, Int.cast_sum, Finset.mul_sum]
  have h : ∀ p : upper_triangle_indices g, (T p : ℝ) *
      ((Matrix.diagonal fun _ : Fin g => (s : ℂ) * I) p.1.1 p.1.2).im =
        if p.1.1 = p.1.2 then s * T p else 0 := by
    intro p
    by_cases hp : p.1.1 = p.1.2 <;> simp [hp, mul_comm]
  rw [Finset.sum_congr rfl (fun p _ => h p), ← Finset.sum_filter]
  refine Finset.sum_bij' (fun p _ => p.1.1) (fun i _ => ⟨(i, i), le_rfl⟩) ?_ ?_ ?_ ?_ ?_
  · intros
    exact Finset.mem_univ _
  · intro i _
    simp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Subtype.ext (Prod.ext rfl hp)
  · intro i _
    rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hp' : (⟨(p.1.1, p.1.1), le_rfl⟩ : upper_triangle_indices g) = p := Subtype.ext (Prod.ext rfl hp)
    rw [hp']

private theorem theta_series_norm_upper_bound {g L : ℕ} (hL : 0 < L) {c : ℝ} (hc : 0 < c)
    {a : (upper_triangle_indices g → ℤ) → ℂ} (ha : ∀ T, a T ≠ 0 → psd_quadratic_form T)
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} (hF : ∀ τ, symmetric_positive_definite_complex_matrix τ → HasSum (twisted_lattice_sum L a τ) (F τ))
    (h0 : ∀ j τ, symmetric_positive_definite_complex_matrix τ → (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then twisted_lattice_sum L a τ T else 0) = 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (hr : imaginary_part_lower_bound_condition c τ) (j : Fin g) :
    ‖F τ‖ ≤ (∑' T, ‖a T‖ * Real.exp (-(Real.pi * c ^ 2 * diagonal_sum_gaussian_theta_transformations_2 T) / L)) *
      Real.exp (-(Real.pi * c * (τ j j).im) / L) := by
  classical
  have h_pow_pos_6 : (0 : ℝ) < L := by exact_mod_cast hL
  set τ₀ : Matrix (Fin g) (Fin g) ℂ :=
    Matrix.diagonal fun _ => ((c ^ 2 / 2 : ℝ) : ℂ) * I with tau_def
  have h_tau0_nonneg : symmetric_positive_definite_complex_matrix τ₀ := by
    refine ⟨Matrix.diagonal_transpose _, ?_⟩
    have hd : τ₀.map Complex.im = Matrix.diagonal fun _ => c ^ 2 / 2 := by
      ext i k
      by_cases h : i = k
      · subst h
        simp only [τ₀, Matrix.map_apply, Matrix.diagonal_apply_eq, Complex.mul_I_im,
          Complex.ofReal_re]
      · simp [τ₀, h]
    rw [hd, Matrix.posDef_diagonal_iff]
    intro
    positivity
  set m : (upper_triangle_indices g → ℤ) → ℝ :=
    fun T => ‖a T‖ * Real.exp (-(Real.pi * c ^ 2 * diagonal_sum_gaussian_theta_transformations_2 T) / L) with h_m_def
  have hm : Summable m := by
    have h1 : Summable fun T => ‖twisted_lattice_sum L a τ₀ T‖ :=
      summable_norm_iff.mpr (hF τ₀ h_tau0_nonneg).summable
    refine h1.congr fun T => ?_
    rw [norm_of_weighted_sum_exp, tau_def, imag_diagonal_matrix_weighted_sum]
    simp only [h_m_def]
    congr 2
    ring
  set E := Real.exp (-(Real.pi * c * (τ j j).im) / L) with h_e_def_2
  have hE : 0 ≤ E := (Real.exp_pos _).le
  set f := twisted_lattice_sum L a τ with hf_def
  set f₀ : (upper_triangle_indices g → ℤ) → ℂ := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then f T else 0
  set f₁ : (upper_triangle_indices g → ℤ) → ℂ := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then 0 else f T
  have bilinear_form_neg_left : Summable fun T => ‖f T‖ := summable_norm_iff.mpr (hF τ hτ).summable
  have hf₀ : Summable f₀ := Summable.of_norm_bounded bilinear_form_neg_left fun T => by
    simp only [f₀]
    split_ifs <;> simp
  have hbound : ∀ T, ‖f₁ T‖ ≤ m T * E := by
    intro T
    simp only [f₁]
    split_ifs with hT
    · simp only [norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hE
    by_cases h_20 : a T = 0
    · simp only [hf_def, twisted_lattice_sum, h_20, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hE
    have hP := ha T h_20
    have j_eq_j_prime : 1 ≤ T ⟨(j, j), le_rfl⟩ := by
      have := diagonal_entries_nonneg hP j
      omega
    have pred_trace := imaginary_part_lower_bound_gaussian_theta_transformations hc hτ hr hP j j_eq_j_prime
    rw [hf_def, norm_of_weighted_sum_exp]
    simp only [h_m_def, h_e_def_2]
    rw [mul_assoc ‖a T‖, ← Real.exp_add]
    gcongr
    rw [← add_div, div_le_div_iff_of_pos_right h_pow_pos_6]
    nlinarith [mul_le_mul_of_nonneg_left pred_trace Real.pi_pos.le]
  have h_summable_2 : Summable fun T => ‖f₁ T‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (hm.mul_right E)
  have hsplit : F τ = ∑' T, f₀ T + ∑' T, f₁ T := by
    refine (hF τ hτ).unique ?_
    convert hf₀.hasSum.add h_summable_2.of_norm.hasSum using 1
    ext T
    simp only [f₀, f₁]
    split_ifs <;> simp [hf_def]
  have hz : ∑' T, f₀ T = 0 := h0 j τ hτ
  rw [hsplit, hz, zero_add]
  calc ‖∑' T, f₁ T‖ ≤ ∑' T, ‖f₁ T‖ := norm_tsum_le_tsum_norm h_summable_2
    _ ≤ ∑' T, m T * E := h_summable_2.tsum_le_tsum hbound (hm.mul_right E)
    _ = (∑' T, m T) * E := tsum_mul_right

private theorem vanishing_diagonal_sum_for_multilinear (hS : local_uniform_bound_gaussian_theta_transformations) (hD : theta_series_special_values_gaussian_theta_transformations_3)
    {g M L : ℕ} (hM : 0 < M) (hL : 0 < L) {ρ' ρ : ℝ} (hρ : ρ' ≤ ρ)
    (hN : homogeneous_vanishing_property g M L ρ') {k : ℕ} (hk : 1 ≤ k)
    {G : MvPolynomial (derivation_rank_kernel_structure (g + 1) M ⊕ Frame (g + 1) M) ℂ}
    (hG : G.IsWeightedHomogeneous (multiplicity_on_sum_type (g + 1) M) k)
    (hE : ∀ (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M)
      (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      fourier_expansion_property (g + 1) L (ρ * k) (fun τ => aeval (theta_transformed σ ζ τ) G))
    (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M) (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ)
    (hζ : ∀ c, ζ c ^ (8 * M ^ 2) = 1) {a : (upper_triangle_indices (g + 1) → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → psd_quadratic_form T)
    (hF : ∀ τ, symmetric_positive_definite_complex_matrix τ → HasSum (twisted_lattice_sum L a τ) (aeval (theta_transformed σ ζ τ) G))
    (j : Fin (g + 1)) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then twisted_lattice_sum L a τ T else 0) = 0 := by
  rw [tendsto_nhds_unique (twisted_sum_limit_diagonal_vanishing hL ha hF hτ j)
    (aeval_limit_under_deformation hS hD hM hτ j σ ζ G)]
  have hH := hN k (specialize_polynomial_at_index j σ ζ G) hk (specialized_polynomial_homogeneous j σ ζ hG) ?_ (submatrix_deletion j τ)
    (submatrix_preserves_property_theta_deformation_limit j hτ)
  · rw [eval_specialized_polynomial] at hH
    exact hH
  · intro σ' ζ' hζ'
    obtain ⟨σ₁, ζ₁, hζ₁, complex_sign_to_zmod2⟩ := reparametrize_specialized_polynomial j σ ζ hζ σ' ζ' hζ' G
    obtain ⟨a₁, ha₁, hF₁⟩ := hE σ₁ ζ₁ hζ₁
    obtain ⟨b, hb, hbF⟩ := dimension_reduction_has_sum (t := ρ * k) ha₁ hF₁ j
      (F' := fun τ' => aeval (evaluation_map_reduced j σ₁ ζ₁ τ') G) fun τ₁ hτ₁ =>
        tendsto_nhds_unique (twisted_sum_limit_diagonal_vanishing hL (fun T h => (ha₁ T h).1) hF₁ hτ₁ j)
          (aeval_limit_under_deformation hS hD hM hτ₁ j σ₁ ζ₁ G)
    refine ⟨b, fun T hT => ⟨(hb T hT).1, le_trans ?_ (hb T hT).2⟩, fun τ' hτ' => ?_⟩
    · exact mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg k)
    · simpa only [complex_sign_to_zmod2] using hbF τ' hτ'

theorem main_result_142 : local_bound_special_values_summability_implies_inductive_decay := by
  classical
  intro hS hD _ g M L _ hM hL ρ' hN
  refine ⟨max ρ' 0, fun c hc k G hk hG hE ε hε => ?_⟩
  have hB : ∀ (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M)
      (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ B : ℝ, 0 ≤ B ∧
        ∀ τ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ → ∀ j, (∀ i, (τ i i).im ≤ (τ j j).im) →
          ‖aeval (theta_transformed σ ζ τ) G‖ ≤ B * Real.exp (-(Real.pi * c * (τ j j).im) / L) := by
    intro σ ζ hζ
    obtain ⟨a, ha, hF⟩ := hE σ ζ hζ
    exact ⟨_, tsum_nonneg fun T => by positivity, fun τ hτ hr j hj =>
      theta_series_norm_upper_bound hL hc (fun T h => (ha T h).1) hF
        (fun j τ hτ => vanishing_diagonal_sum_for_multilinear hS hD hM hL (le_max_left _ _) hN hk hG hE σ ζ hζ
          (fun T h => (ha T h).1) hF j hτ) hτ hr j⟩
  set N := 8 * M ^ 2 with n_def_eq
  have h_pos_n : 0 < N := by positivity
  let S : Finset (derivation_rank_kernel_structure (g + 1) M → ℂ) :=
    Fintype.piFinset fun _ => (Polynomial.nthRoots N (1 : ℂ)).toFinset
  let algebraic_dependence_decomposition : (derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M) →
      (derivation_rank_kernel_structure (g + 1) M → ℂ) → ℝ := fun σ ζ =>
    if h : ∀ c, ζ c ^ N = 1 then Classical.choose (hB σ ζ h) else 0
  have h_class_nonneg : ∀ σ ζ, 0 ≤ algebraic_dependence_decomposition σ ζ := by
    intro σ ζ
    simp only [algebraic_dependence_decomposition]
    split_ifs with h
    · exact (Classical.choose_spec (hB σ ζ h)).1
    · exact le_rfl
  set compatible_ring_hom_pair : ℝ := ∑ σ, ∑ ζ ∈ S, algebraic_dependence_decomposition σ ζ with b_le_approximation
  have h_approx_nonneg : 0 ≤ compatible_ring_hom_pair := Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun ζ _ => h_class_nonneg σ ζ
  have equiv_preservation : ∀ σ ζ, (∀ c, ζ c ^ N = 1) → algebraic_dependence_decomposition σ ζ ≤ compatible_ring_hom_pair := by
    intro σ ζ hζ
    have hmem : ζ ∈ S := by
      simp only [S, Fintype.mem_piFinset, Multiset.mem_toFinset]
      exact fun c => (Polynomial.mem_nthRoots h_pos_n).2 (hζ c)
    calc algebraic_dependence_decomposition σ ζ ≤ ∑ ζ' ∈ S, algebraic_dependence_decomposition σ ζ' :=
          Finset.single_le_sum (fun ζ' _ => h_class_nonneg σ ζ') hmem
      _ ≤ compatible_ring_hom_pair := Finset.single_le_sum (f := fun σ => ∑ ζ' ∈ S, algebraic_dependence_decomposition σ ζ')
          (fun σ' _ => Finset.sum_nonneg fun ζ' _ => h_class_nonneg σ' ζ') (Finset.mem_univ σ)
  have hbound : ∀ (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M)
      (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ), (∀ c, ζ c ^ N = 1) →
        ∀ τ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ → ∀ j, (∀ i, (τ i i).im ≤ (τ j j).im) →
          ‖aeval (theta_transformed σ ζ τ) G‖ ≤ compatible_ring_hom_pair * Real.exp (-(Real.pi * c * (τ j j).im) / L) := by
    intro σ ζ hζ τ hτ hr j hj
    have hspec := Classical.choose_spec (hB σ ζ hζ)
    have class_preserves_equiv_val : algebraic_dependence_decomposition σ ζ = Classical.choose (hB σ ζ hζ) := by simp [algebraic_dependence_decomposition, hζ]
    calc ‖aeval (theta_transformed σ ζ τ) G‖ ≤ Classical.choose (hB σ ζ hζ) *
          Real.exp (-(Real.pi * c * (τ j j).im) / L) := hspec.2 τ hτ hr j hj
      _ ≤ compatible_ring_hom_pair * Real.exp (-(Real.pi * c * (τ j j).im) / L) := by
          gcongr
          rw [← class_preserves_equiv_val]
          exact equiv_preservation σ ζ hζ
  set A : ℝ := ((g + 1).factorial : ℝ) / c ^ (g + 1) with hA
  have h_poly_coeff_nonneg : 0 < A := by positivity
  set s : ℝ := ((g + 1 : ℕ) : ℝ) * ((k : ℝ) / 4) with hs
  set b : ℝ := Real.pi * c / L with hb
  have corollary_Q : 0 < b := by positivity
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b corollary_Q).const_mul
    (compatible_ring_hom_pair * A ^ ((k : ℝ) / 4))
  rw [mul_zero] at hlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hε))
  refine ⟨(g + 1 : ℝ) * max R₀ 1, fun σ ζ hζ τ hτ hr hR => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => (τ i i).im
  set t := (τ j j).im with ht
  have hsum : ∑ i, (τ i i).im ≤ (g + 1 : ℝ) * t := by
    calc ∑ i, (τ i i).im ≤ ∑ _i : Fin (g + 1), t := Finset.sum_le_sum fun i _ => hj i
      _ = (g + 1 : ℝ) * t := by simp
  have log_bound_7 : max R₀ 1 ≤ t := by
    have hg : (0 : ℝ) < g + 1 := by positivity
    exact le_of_mul_le_mul_left (hR.trans hsum) hg
  have height_of_finite_family_nonneg : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans log_bound_7)
  obtain ⟨h_scalar_det_zero, det_bound_divisibility⟩ := imag_det_positive_upper_bound hc hτ hr j hj
  have hdet' : (τ.map Complex.im).det ≤ A * t ^ (g + 1) :=
    det_bound_divisibility.trans (le_of_eq (by rw [hA, div_pow]; ring))
  have hnorm := hbound σ ζ hζ τ hτ hr j hj
  have v_le_bound_expr := hR₀ t ((le_max_left _ _).trans log_bound_7)
  unfold weighted_norm_gaussian_theta_transformations
  calc ‖aeval (theta_transformed σ ζ τ) G‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4)
      ≤ (compatible_ring_hom_pair * Real.exp (-(Real.pi * c * t) / L)) * (A * t ^ (g + 1)) ^ ((k : ℝ) / 4) := by
        gcongr
      _ = compatible_ring_hom_pair * A ^ ((k : ℝ) / 4) * (t ^ s * Real.exp (-b * t)) := by
        rw [Real.mul_rpow h_poly_coeff_nonneg.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul height_of_finite_family_nonneg.le]
        rw [hs, hb]
        have : -(Real.pi * c * t) / (L : ℝ) = -(Real.pi * c / L) * t := by ring
        rw [this]
        push_cast
        ring
      _ ≤ ε := v_le_bound_expr

end bounded_height_framework_2.gaussian_theta_transformations
