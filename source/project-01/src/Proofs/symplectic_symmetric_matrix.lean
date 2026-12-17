module
public import Proofs.character_variety_prime_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

private lemma matrix_op_one_is_identity {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    fractional_linear_transformation 1 τ = τ := by
  have h1 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  rw [fractional_linear_transformation, upper_block_linear_action, lower_block_linear_action, h1]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  simp [Matrix.map_one]

private lemma symplectic_inverse_exists (hA : symplectic_action_well_definedness) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    ∃ β ∈ symplecticGroup (Fin g) ℤ, fractional_linear_transformation β (fractional_linear_transformation γ τ) = τ := by
  let a : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  refine ⟨((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ), (a⁻¹).2, ?_⟩
  have h1 : ((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ) * γ = 1 :=
    congrArg Subtype.val (inv_mul_cancel a)
  rw [← (hA g γ hγ τ hτ).2.2 _ (a⁻¹).2, h1, matrix_op_one_is_identity]

private def symmetric_matrix_entry {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangle_indices g) : ℂ :=
  if p.1.1 = p.1.2 then A p.1.1 p.1.2 / 2 else A p.1.1 p.1.2

private lemma symm_matrix_sum_decomposition {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm) :
    ∑ p : upper_triangle_indices g, symmetric_matrix_entry A p • symmetric_single_entry_matrix p = A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, symmetric_single_entry_matrix, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [symmetric_matrix_entry, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      simp [hp, this]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [symmetric_matrix_entry]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have h2 : ¬(b = i ∧ a = i) := fun h => hp ⟨h.2, h.1⟩
      simp [hp, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [symmetric_matrix_entry, h.ne, h.ne', hA.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      have h3 : ¬(b = i ∧ a = j) := fun h' => hp ⟨h'.2, h'.1⟩
      simp [this, h3]
    · simp

private lemma symm_difference {g : ℕ} {τ A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hA : A.IsSymm) : tau_deformation_by_basis τ (symmetric_matrix_entry (A - τ)) = A := by
  rw [tau_deformation_by_basis, symm_matrix_sum_decomposition (hA.sub hτ), add_sub_cancel]

private lemma continuous_function_limit_symmetric_matrices {g : ℕ} {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (fun t => F (tau_deformation_by_basis τ t)) (Metric.ball 0 ε))
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hu : ∀ n, (u n).IsSymm) (hlim : Tendsto u atTop (𝓝 τ)) :
    Tendsto (fun n => F (u n)) atTop (𝓝 (F τ)) := by
  have hcont : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => symmetric_matrix_entry (A - τ) := by
    refine continuous_pi fun p => ?_
    unfold symmetric_matrix_entry
    split_ifs
    · exact ((continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)).div_const _
    · exact (continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)
  have h0 : symmetric_matrix_entry (τ - τ) = 0 := by
    funext p
    simp [symmetric_matrix_entry]
  have ht : Tendsto (fun n => symmetric_matrix_entry (u n - τ)) atTop (𝓝 0) := by
    rw [← h0]
    exact (hcont.tendsto τ).comp hlim
  have hat := (hF.continuousAt (Metric.ball_mem_nhds 0 hε)).tendsto.comp ht
  have hc0 : tau_deformation_by_basis τ 0 = τ := by simp [tau_deformation_by_basis]
  simp only [Function.comp_def, symm_difference hτ (hu _), hc0] at hat
  exact hat

private lemma symmetric_matrix_entry_bound {g : ℕ} {c R : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : imaginary_part_lower_bound_condition c τ) (hR : ∑ i, (τ i i).im ≤ R)
    (i j : Fin g) : ‖τ i j‖ ≤ 1 / 2 + |R| / c := by
  have hii : (τ i i).im ≤ R := by
    refine le_trans ?_ hR
    exact Finset.single_le_sum (fun k _ => (hc.le.trans (hτ.1 k))) (Finset.mem_univ i)
  have hasFDeriv_im_of_hasDerivAt : |(τ i j).im| ≤ |R| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans (hii.trans (le_abs_self R))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hτ.2.2.2 i j) hasFDeriv_im_of_hasDerivAt)

private lemma limit_preserves_positive_semidefinite {g : ℕ} {c : ℝ} (hc : 0 < c)
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hsymm : ∀ n, (u n).IsSymm)
    (h_main_bound_3 : ∀ n, imaginary_part_lower_bound_condition c (u n)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hlim : Tendsto u atTop (𝓝 τ)) : symmetric_positive_definite_complex_matrix τ := by
  have h_p_divides : ∀ i j, Tendsto (fun n => u n i j) atTop (𝓝 (τ i j)) := fun i j =>
    ((continuous_apply_apply i j).tendsto τ).comp hlim
  have hsym : τ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((h_p_divides j i).congr fun n => (hsymm n).apply i j) (h_p_divides i j)
  have hdiag : ∀ i, c ≤ (τ i i).im := fun i =>
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (h_p_divides i i))
      (Eventually.of_forall fun n => (h_main_bound_3 n).1 i)
  have group_convolution_form : ∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m := by
    intro m
    have hl : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => c * ∑ i, (A i i).im * m i ^ 2 := by
      fun_prop
    have hr : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => m ⬝ᵥ A.map Complex.im *ᵥ m := by
      simp only [dotProduct, mulVec, Matrix.map_apply]
      fun_prop
    exact le_of_tendsto_of_tendsto' ((hl.tendsto τ).comp hlim) ((hr.tendsto τ).comp hlim)
      fun n => (h_main_bound_3 n).2.2.1 m
  refine ⟨hsym, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym.apply i j]
  · have hpos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by simpa using hi)))⟩
    have h2 : c * ∑ i, x i ^ 2 ≤ ∑ i, (τ i i).im * x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
    have := group_convolution_form x
    simp only [star_trivial]
    nlinarith [mul_pos hc hpos]

private lemma exponential_decay_bound_on_t {ε A δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < A * Real.exp (-(δ * t))) : t ≤ (Real.log A - Real.log ε) / δ := by
  have exp_nilpotent_intertiner := Real.exp_pos (-(δ * t))
  have hA : 0 < A := by
    by_contra hA
    have hA' := not_lt.1 hA
    nlinarith
  have nonvanishing_log_representation := Real.log_lt_log hε h
  rw [Real.log_mul hA.ne' exp_nilpotent_intertiner.ne', Real.log_exp] at nonvanishing_log_representation
  rw [le_div_iff₀ hδ]
  linarith

private lemma roots_of_unity_finite_gaussian_theta_transformations {N : ℕ} (hN : 0 < N) : {z : ℂ | z ^ N = 1}.Finite :=
  (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
    simpa [Polynomial.mem_nthRoots hN] using hz

private lemma closure_membership_via_evaluation (hA : symplectic_action_well_definedness) (left_kernel_of_one_minus_eps : theta_transformation_law_with_frames_gaussian_theta_transformations_2)
    (hθ : theta_local_analyticity) (hW : smooth_perturbation_property) {g M : ℕ} (h2 : 2 ∣ M) (hM : 0 < M)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, imaginary_part_lower_bound_condition c (fractional_linear_transformation γ τ))
    {C δ : ℝ} (hδ : 0 < δ)
    (hCD : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      (∃ c' : derivation_rank_kernel_structure g M, δ ≤ ‖theta_series_zero_linear_term M τ c'‖) ∧
      (∀ c' : derivation_rank_kernel_structure g M, ‖theta_series_zero_linear_term M τ c'‖ ≤ C) ∧
      ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
        ‖eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {x : derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ} (hx : x ∈ closure (character_variety_points g M))
    {T : Finset (derivation_rank_kernel_structure g M)} (hT : good_finset_gaussian_theta_transformations M T)
    (hχ : eval (fun c => x (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) : x ∈ character_variety_points g M := by
  classical
  obtain ⟨u, h_seq_limit_2, h_seq_limit_3⟩ := mem_closure_iff_seq_limit.1 hx
  choose τ hτ a ha using h_seq_limit_2
  choose γ hγ h_main_bound_3 using fun k => hc (τ k) (hτ k)
  set τ' : ℕ → Matrix (Fin g) (Fin g) ℂ := fun k => fractional_linear_transformation (γ k) (τ k)
  have h_height_bound_4 : ∀ k, symmetric_positive_definite_complex_matrix (τ' k) := fun k => (hA g (γ k) (hγ k) (τ k) (hτ k)).2.1
  choose β hβ term_rwjavr using fun k => symplectic_inverse_exists hA (hγ k) (hτ k)
  choose σ ζ hζ threshold_3 infimum_related_value using fun k => left_kernel_of_one_minus_eps g M h2 hM (β k) (hβ k)
  choose h h_infimum infimum_value h_log_height_eval using fun k => infimum_related_value k (τ' k) (h_height_bound_4 k)
  have h_u_expand : ∀ k c, u k (Sum.inl c) = a k * h k * ζ k c * theta_series_zero_linear_term M (τ' k) (σ k c) := by
    intro k c
    have e := infimum_value k c
    rw [term_rwjavr k] at e
    rw [ha k, Sum.elim_inl, e]
    ring
  have aeval_identity_2 : ∀ k f, u k (Sum.inr f) = (a k * h k) ^ dimension_formula_g g * (∏ s, ζ k (f s)) *
      extended_frame_determinant M (τ' k) (fun s => σ k (f s)) := by
    intro k f
    have e := h_log_height_eval k f
    rw [term_rwjavr k] at e
    rw [ha k, Sum.elim_inr, e, mul_pow]
    ring
  have zeta_norm_one : ∀ k c, ‖ζ k c‖ = 1 := fun k c =>
    norm_eq_one_of_pow_eq_one (hζ k c) (by positivity)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u h_seq_limit_3)
  have hb_cast_k : ∀ k, ‖u k‖ ≤ B := fun k => hB _ ⟨k, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hb_cast_k 0)
  have hμ : ∀ k, ‖a k * h k‖ ≤ B / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hCD (τ' k) (h_height_bound_4 k) (h_main_bound_3 k)).1
    have h1 : ‖u k (Sum.inl ((σ k).symm c'))‖ ≤ B := (norm_le_pi_norm (u k) _).trans (hb_cast_k k)
    rw [h_u_expand, Equiv.apply_symm_apply, norm_mul, norm_mul, zeta_norm_one, mul_one] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have finset_summability : ∀ (S : Finset (derivation_rank_kernel_structure g M)) (y : derivation_rank_kernel_structure g M → ℂ),
      eval y (product_of_variables_gaussian_theta_transformations S) = ∏ c ∈ S, y c := by
    intro S y
    simp [product_of_variables_gaussian_theta_transformations, map_prod]
  have h_tendsto_prod : Tendsto (fun k => ∏ c ∈ T, u k (Sum.inl c)) atTop
      (𝓝 (∏ c ∈ T, x (Sum.inl c))) :=
    tendsto_finsetProd T fun c _ => ((continuous_apply (Sum.inl c)).tendsto x).comp h_seq_limit_3
  have h_embed_exists : 0 < ‖∏ c ∈ T, x (Sum.inl c)‖ := norm_pos_iff.2 (by simpa [finset_summability] using hχ)
  set ε := ‖∏ c ∈ T, x (Sum.inl c)‖ / 2
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ k in atTop, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ :=
    ((continuous_norm.tendsto _).comp h_tendsto_prod).eventually (lt_mem_nhds (half_lt_self h_embed_exists))
  set R := (Real.log ((B / δ) ^ T.card * C) - Real.log ε) / δ
  have pred_trace : ∀ k, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ → ∑ i, (τ' k i i).im ≤ R := by
    intro k hk
    apply exponential_decay_bound_on_t (half_pos h_embed_exists) hδ
    have H_product_rule : ∏ c ∈ T, u k (Sum.inl c) = (a k * h k) ^ T.card * (∏ c ∈ T, ζ k c) *
        eval (eval_tau_at_c M (τ' k)) (product_of_variables_gaussian_theta_transformations (T.map (σ k).toEmbedding)) := by
      rw [finset_summability, Finset.prod_map]
      simp only [h_u_expand, Finset.prod_mul_distrib, Finset.prod_const, eval_tau_at_c,
        Equiv.coe_toEmbedding, mul_pow]
    have hnorm : ‖∏ c ∈ T, ζ k c‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun c _ => zeta_norm_one k c
    have h_frobenius_defect_eq := (hCD (τ' k) (h_height_bound_4 k) (h_main_bound_3 k)).2.2 _ (threshold_3 k T hT)
    rw [H_product_rule, norm_mul, norm_mul, hnorm, mul_one, norm_pow] at hk
    calc ε < _ := hk
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ k) _) h_frobenius_defect_eq (norm_nonneg _)
          (pow_nonneg (div_nonneg hB0 hδ.le) _)
      _ = _ := by ring
  set N := 8 * M ^ 2
  have hN : 0 < N := by positivity
  have hIfin : ((Set.univ : Set (derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)) ×ˢ
      Set.pi Set.univ (fun _ : derivation_rank_kernel_structure g M => {z : ℂ | z ^ N = 1})).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => roots_of_unity_finite_gaussian_theta_transformations hN)
  have delta_neighborhood : ∃ᶠ k in atTop, ∃ i ∈ (Set.univ : Set (derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)) ×ˢ
      Set.pi Set.univ (fun _ : derivation_rank_kernel_structure g M => {z : ℂ | z ^ N = 1}), (σ k, ζ k) = i :=
    Frequently.of_forall fun k =>
      ⟨(σ k, ζ k), ⟨Set.mem_univ _, fun c _ => show ζ k c ^ N = 1 from hζ k c⟩, rfl⟩
  obtain ⟨⟨σ₀, h_q_4⟩, -, hi⟩ := hIfin.frequently_exists.1 delta_neighborhood
  obtain ⟨φ, hφ, aeval_commutes_phi⟩ := extraction_of_frequently_atTop (hi.and_eventually aeval_homogeneous_scaling_independence_valuation)
  obtain ⟨P, hP1, hP2⟩ : ∃ P : ℕ → (Fin g → Fin g → ℂ) × ℂ,
      (∀ n i j, (P n).1 i j = τ' (φ n) i j) ∧ ∀ n, (P n).2 = a (φ n) * h (φ n) :=
    ⟨fun n => (fun i j => τ' (φ n) i j, a (φ n) * h (φ n)), fun _ _ _ => rfl, fun _ => rfl⟩
  have hr : 0 ≤ 1 / 2 + |R| / c := by positivity
  have p_mem_prime : ∀ n, P n ∈ Metric.closedBall 0 (max (1 / 2 + |R| / c) (B / δ)) := by
    intro n
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun i =>
      (pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun j => ?_,
      by rw [hP2]; exact (hμ _).trans (le_max_right _ _)⟩
    rw [hP1]
    exact (symmetric_matrix_entry_bound hc0 (h_main_bound_3 _) (pred_trace _ (aeval_commutes_phi n).2) i j).trans (le_max_left _ _)
  obtain ⟨⟨tau_map, h_pair_snd⟩, -, φ₂, hφ₂, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall p_mem_prime
  have hψ : StrictMono (φ ∘ φ₂) := hφ.comp hφ₂
  have tendsto_composition_2 : Tendsto (fun n => τ' (φ (φ₂ n))) atTop (𝓝 (tau_map : Matrix (Fin g) (Fin g) ℂ)) := by
    have e : Tendsto (fun n => (P (φ₂ n)).1) atTop (𝓝 tau_map) := (continuous_fst.tendsto _).comp hlim
    have h_sum_elim_eq : (fun n => τ' (φ (φ₂ n))) = fun n => (P (φ₂ n)).1 :=
      funext fun n => funext fun i => funext fun j => (hP1 _ i j).symm
    rw [h_sum_elim_eq]
    exact e
  have h_tendsto_mu_psi : Tendsto (fun n => a (φ (φ₂ n)) * h (φ (φ₂ n))) atTop (𝓝 h_pair_snd) := by
    have e : Tendsto (fun n => (P (φ₂ n)).2) atTop (𝓝 h_pair_snd) := (continuous_snd.tendsto _).comp hlim
    exact e.congr fun n => hP2 _
  have siegel_lemma : symmetric_positive_definite_complex_matrix (tau_map : Matrix (Fin g) (Fin g) ℂ) :=
    limit_preserves_positive_semidefinite hc0 (u := fun n => τ' (φ (φ₂ n))) (fun n => (h_height_bound_4 _).1)
      (fun n => h_main_bound_3 _) tendsto_composition_2
  obtain ⟨ε₁, hε₁, -, h_continuous_theta⟩ := hθ g M tau_map siegel_lemma
  obtain ⟨ε₂, hε₂, -, w_continuous_on⟩ := hW g M tau_map siegel_lemma
  have h_aeval_eq : ∀ n, σ (φ (φ₂ n)) = σ₀ := fun n => (Prod.ext_iff.1 (aeval_commutes_phi (φ₂ n)).1).1
  have h_zeta_eq_2 : ∀ n, ζ (φ (φ₂ n)) = h_q_4 := fun n => (Prod.ext_iff.1 (aeval_commutes_phi (φ₂ n)).1).2
  have h_tendsto_comp : Tendsto (fun n => u (φ (φ₂ n))) atTop (𝓝 x) := h_seq_limit_3.comp hψ.tendsto_atTop
  have linear_term_eq : ∀ c, x (Sum.inl c) = h_pair_snd * h_q_4 c * theta_series_zero_linear_term M tau_map (σ₀ c) := by
    intro c
    have h1 := ((continuous_apply (Sum.inl c)).tendsto x).comp h_tendsto_comp
    have theta_sum_eq_c_times_x := continuous_function_limit_symmetric_matrices (F := fun τ => theta_series_zero_linear_term M τ (σ₀ c)) siegel_lemma.1 hε₁
      (h_continuous_theta (σ₀ c)).continuousOn (fun n => (h_height_bound_4 _).1) tendsto_composition_2
    have h2 := (h_tendsto_mu_psi.mul_const (h_q_4 c)).mul theta_sum_eq_c_times_x
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, h_u_expand, h_aeval_eq, h_zeta_eq_2]
  have hxW : ∀ f, x (Sum.inr f) = h_pair_snd ^ dimension_formula_g g * (∏ s, h_q_4 (f s)) *
      extended_frame_determinant M tau_map (fun s => σ₀ (f s)) := by
    intro f
    have h1 := ((continuous_apply (Sum.inr f)).tendsto x).comp h_tendsto_comp
    have hWl := continuous_function_limit_symmetric_matrices (F := fun τ => extended_frame_determinant M τ (fun s => σ₀ (f s))) siegel_lemma.1
      hε₂ (w_continuous_on (fun s => σ₀ (f s))).continuousOn (fun n => (h_height_bound_4 _).1) tendsto_composition_2
    have h2 := ((h_tendsto_mu_psi.pow (dimension_formula_g g)).mul_const (∏ s, h_q_4 (f s))).mul hWl
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, aeval_identity_2, h_aeval_eq, h_zeta_eq_2]
  obtain ⟨h₀, h_infimum_bound, h_inf_val, infimum_bound_2⟩ := infimum_related_value (φ (φ₂ 0)) tau_map siegel_lemma
  rw [h_aeval_eq, h_zeta_eq_2] at h_inf_val infimum_bound_2
  have hact := hA g (β (φ (φ₂ 0))) (hβ _) tau_map siegel_lemma
  have hh₀ : h₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h_infimum_bound
    exact hact.1.ne_zero h_infimum_bound.symm
  refine ⟨fractional_linear_transformation (β (φ (φ₂ 0))) tau_map, hact.2.1, h_pair_snd / h₀, ?_⟩
  funext z
  rcases z with c | f
  · rw [Sum.elim_inl, linear_term_eq c, h_inf_val c]
    field_simp
  · rw [Sum.elim_inr, hxW f, infimum_bound_2 f, div_pow]
    field_simp

theorem main_result_gaussian_theta_transformations_5 : hypothesis_chain_a_gaussian_theta_transformations := by
  intro hA hR left_kernel_of_one_minus_eps hθ hW hD g
  obtain ⟨c, hc0, hc⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := hD g c hc0
  refine ⟨2 * (M₁ + 1), by omega, fun M hM log_height_division_bound x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hle : 2 * (M₁ + 1) ≤ M := Nat.le_of_dvd hM log_height_division_bound
  obtain ⟨C, δ, hδ, hCD⟩ := hM₁ M (by omega)
  exact closure_membership_via_evaluation hA left_kernel_of_one_minus_eps hθ hW (dvd_trans ⟨M₁ + 1, rfl⟩ log_height_division_bound) hM hc0 hc hδ hCD hx
    hT hχ

end bounded_height_framework_2.gaussian_theta_transformations
