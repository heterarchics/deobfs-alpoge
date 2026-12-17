module

public import Proofs.gaussian_theta_continuity
public import Proofs.theta_frame_nonvanishing
public import Proofs.theta_quasi_periodicity
public import Proofs.theta_transform_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

private lemma finite_symplectic_congruence_cover {g : ℕ} (L : ℕ) (hL : 0 < L) :
    ∃ R : Finset (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
      (∀ ρ ∈ R, ρ ∈ symplecticGroup (Fin g) ℤ) ∧
      ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∃ ρ ∈ R, congruent_identity_mod_n L (ρ * γ) := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  set red := (Int.castRingHom (ZMod L)).mapMatrix (m := Fin g ⊕ Fin g) with h_main_bound_3
  let pick : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod L) →
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun m =>
    if h : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m then h.choose else 0
  refine ⟨(Finset.univ.filter fun m => ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m).image pick,
    ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hρ
    have h := (Finset.mem_filter.1 hm).2
    simp only [pick, h, ↓reduceDIte]
    exact h.choose_spec.1
  · intro γ hγ
    let γi : symplecticGroup (Fin g) ℤ := (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹
    have hinv : (γi : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
      exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))
    have hex : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = red γi := ⟨γi, γi.2, rfl⟩
    refine ⟨pick (red γi), Finset.mem_image.2 ⟨red γi, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hex⟩, rfl⟩, ?_⟩
    have approx_z_exists : red (pick (red γi)) = red γi := by
      simp only [pick, hex, ↓reduceDIte]
      exact hex.choose_spec.2
    have house_zero_eq_zero_house_function_and_theta_polynomials : red (pick (red γi) * γ - 1) = 0 := by
      rw [map_sub, map_mul, map_one, approx_z_exists, ← map_mul, hinv, map_one, sub_self]
    intro i j
    have := congrFun (congrFun house_zero_eq_zero_house_function_and_theta_polynomials i) j
    simp only [h_main_bound_3, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 this

private lemma positive_def_implies_has_mem {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm) (hr : imaginary_part_lower_bound_condition c τ) : symmetric_positive_definite_complex_matrix τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.map_apply, star_trivial]
    rw [hs.apply i j]
  · intro x hx
    simp only [star_trivial]
    obtain ⟨h1, -, h3, -⟩ := hr
    have key := h3 x
    have hpos : 0 < c * ∑ i, (τ i i).im * x i ^ 2 := by
      apply mul_pos hc
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun i => (τ i i).im * x i ^ 2)
        (fun i _ => mul_nonneg (hc.le.trans (h1 i)) (sq_nonneg _)) (Finset.mem_univ k))
      exact mul_pos (hc.trans_le (h1 k)) (by simpa using sq_pos_of_ne_zero hk)
    linarith

private lemma symmetric_matrix_set_is_compact {g : ℕ} {c : ℝ} (hc : 0 < c) (B : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ imaginary_part_lower_bound_condition c τ ∧ ∑ i, (τ i i).im ≤ B} := by
  have h_p_divides : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ imaginary_part_lower_bound_condition c τ ∧ ∑ i, (τ i i).im ≤ B} := by
    simp only [imaginary_part_lower_bound_condition, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))) ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (h_p_divides i i))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (h_p_divides i j)).abs)
        ((Complex.continuous_im.comp (h_p_divides i i)).min (Complex.continuous_im.comp (h_p_divides j j)))
    · exact isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (h_p_divides i i)).mul continuous_const))
        (continuous_const.dotProduct
          ((continuous_id.matrix_map Complex.continuous_im).matrix_mulVec continuous_const))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (h_p_divides i j)).abs continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun i _ => Complex.continuous_im.comp (h_p_divides i i))
        continuous_const
  refine (isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
    isCompact_closedBall (0 : ℂ) (1 / 2 + |B| / c)).of_isClosed_subset nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ?_
  rintro τ ⟨-, ⟨h1, h2, -, h4⟩, pred_trace⟩ i - j -
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdiag : ∀ k, (τ k k).im ≤ |B| := by
    intro k
    refine le_trans ?_ (pred_trace.trans (le_abs_self B))
    exact Finset.single_le_sum (f := fun i => (τ i i).im)
      (fun i _ => hc.le.trans (h1 i)) (Finset.mem_univ k)
  have hasFDeriv_im_of_hasDerivAt : |(τ i j).im| ≤ |B| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (h2 i j).trans ((min_le_left _ _).trans (hdiag i))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h4 i j) hasFDeriv_im_of_hasDerivAt)


private lemma symplectic_action_continuous_on_domain {g : ℕ} (hA : symplectic_action_well_definedness)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (fractional_linear_transformation γ) {τ : Matrix (Fin g) (Fin g) ℂ | symmetric_positive_definite_complex_matrix τ} := by
  intro τ hτ
  have det_bound_divisibility : IsUnit (lower_block_linear_action γ τ).det := (hA g γ hγ τ hτ).1
  have hnum : Continuous (upper_block_linear_action γ) := by
    unfold upper_block_linear_action
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hden : Continuous (lower_block_linear_action γ) := by
    unfold lower_block_linear_action
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (lower_block_linear_action γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (lower_block_linear_action γ τ).det := by
      have := NormedRing.inverse_continuousAt det_bound_divisibility.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have : ContinuousAt (fractional_linear_transformation γ) τ := by
    unfold fractional_linear_transformation
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt


private lemma compact_nonvanishing_lower_bound {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} (hS : IsCompact S) {F : X → ι → ℂ} (hF : ContinuousOn F S)
    (kernel_nonzero : ∀ x ∈ S, F x ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ ‖F x‖ := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x₀, hx₀, exists_orthogonal_nilpotent_element⟩ := hS.exists_isMinOn h (continuous_norm.comp_continuousOn hF)
  exact ⟨‖F x₀‖, norm_pos_iff.2 (kernel_nonzero x₀ hx₀), fun x hx => exists_orthogonal_nilpotent_element hx⟩

private lemma eval_of_polynomial_is_product {g M : ℕ} (x : derivation_rank_kernel_structure g M → ℂ)
    (T : Finset (derivation_rank_kernel_structure g M)) : eval x (product_of_variables_gaussian_theta_transformations T) = ∏ c ∈ T, x c := by
  simp [product_of_variables_gaussian_theta_transformations]

private lemma local_boundedness_of_theta_sum {g M : ℕ} (hA : symplectic_action_well_definedness)
    (h_symplectic_invariance : theta_transform_conjecture) (hM2 : 2 ∣ M) (hM : 0 < M) {c C δ : ℝ} (hδ : 0 < δ)
    (h_frobenius_defect_eq : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
      (∃ c' : derivation_rank_kernel_structure g M, δ ≤ ‖theta_series_zero_linear_term M τ c'‖) ∧
      (∀ c' : derivation_rank_kernel_structure g M, ‖theta_series_zero_linear_term M τ c'‖ ≤ C) ∧
      ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
        ‖eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {v : derivation_rank_kernel_structure g M → ℂ} {T : Finset (derivation_rank_kernel_structure g M)}
    (hT : good_finset_gaussian_theta_transformations M T) (ratio_le_sum_cross : eval v (product_of_variables_gaussian_theta_transformations T) ≠ 0) :
    ∃ B : ℝ, ∃ O ∈ nhds v, ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (s : ℂ)
      (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), symmetric_positive_definite_complex_matrix τ' →
      γ ∈ symplecticGroup (Fin g) ℤ → imaginary_part_lower_bound_condition c (fractional_linear_transformation γ τ') →
      s • eval_tau_at_c M τ' ∈ O → ∑ i, ((fractional_linear_transformation γ τ') i i).im ≤ B := by
  set n := T.card with hn
  rw [eval_of_polynomial_is_product] at ratio_le_sum_cross
  have chi_pos : 0 < ‖∏ c ∈ T, v c‖ := norm_pos_iff.2 ratio_le_sum_cross
  set η : ℝ := ‖∏ c ∈ T, v c‖ / (2 * (‖v‖ ^ n + 1)) with eta_def_2
  have hη : 0 < η := by positivity
  refine ⟨-Real.log (η * δ ^ n / C) / δ,
    {x | η * ‖x‖ ^ n < ‖∏ c ∈ T, x c‖}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · show η * ‖v‖ ^ n < ‖∏ c ∈ T, v c‖
      rw [eta_def_2, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h1 : 0 ≤ ‖v‖ ^ n := by positivity
      nlinarith
  · intro τ' s γ hτ' hγ h_main_bound_3 hO
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, norm_mul, norm_smul, mul_pow, norm_prod] at hO
    rw [← hn] at hO
    have hs : 0 < ‖s‖ ^ n := by
      rcases (pow_nonneg (norm_nonneg s) n).lt_or_eq with h | h
      · exact h
      · rw [← h] at hO; simp at hO
    have log_bound : η * ‖eval_tau_at_c M τ'‖ ^ n < ∏ c ∈ T, ‖eval_tau_at_c M τ' c‖ := by
      have : ‖s‖ ^ n * (η * ‖eval_tau_at_c M τ'‖ ^ n) < ‖s‖ ^ n * ∏ c ∈ T, ‖eval_tau_at_c M τ' c‖ := by
        calc ‖s‖ ^ n * (η * ‖eval_tau_at_c M τ'‖ ^ n)
            = η * (‖s‖ ^ n * ‖eval_tau_at_c M τ'‖ ^ n) := by ring
          _ < _ := hO
      exact lt_of_mul_lt_mul_left this hs.le
    obtain ⟨π, ζ, hζ, h_finset_property, group_convolution_form⟩ := h_symplectic_invariance g M hM2 γ hγ
    obtain ⟨s₀, A, N, hs₀, -, hθ⟩ := group_convolution_form τ' hτ'
    have h_siegel_exists : ∀ c, eval_tau_at_c M (fractional_linear_transformation γ τ') (π c) =
        s₀ * ζ c * eval_tau_at_c M τ' c := by
      intro c
      have := hθ 0 c
      simpa [eval_tau_at_c, theta_series_zero_linear_term, mulVec_zero] using this
    have zeta_norm_one : ∀ c, ‖ζ c‖ = 1 := fun c =>
      Complex.norm_eq_one_of_pow_eq_one (hζ c) (by positivity)
    have hnorm : ∀ c, ‖eval_tau_at_c M (fractional_linear_transformation γ τ') (π c)‖ =
        ‖s₀‖ * ‖eval_tau_at_c M τ' c‖ := by
      intro c; rw [h_siegel_exists, norm_mul, norm_mul, zeta_norm_one, mul_one]
    have h_sig_le_lam := (hA g γ hγ τ' hτ').2.1
    obtain ⟨⟨c', hc'⟩, -, h_chi⟩ := h_frobenius_defect_eq _ h_sig_le_lam h_main_bound_3
    have hχ' := h_chi _ (h_finset_property T hT)
    rw [eval_of_polynomial_is_product, Finset.prod_map, norm_prod] at hχ'
    simp only [Equiv.toEmbedding_apply] at hχ'
    rw [Finset.prod_congr rfl (fun c _ => hnorm c), Finset.prod_mul_distrib, Finset.prod_const,
      ← hn] at hχ'
    have h_delta_bound_9 : δ ≤ ‖s₀‖ * ‖eval_tau_at_c M τ'‖ := by
      have h1 : ‖theta_series_zero_linear_term M (fractional_linear_transformation γ τ') c'‖ =
          ‖s₀‖ * ‖eval_tau_at_c M τ' (π.symm c')‖ := by
        have := hnorm (π.symm c')
        rwa [Equiv.apply_symm_apply] at this
      calc δ ≤ _ := hc'
        _ = _ := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
    have h_degree_bound_17 : δ ^ n ≤ (‖s₀‖ * ‖eval_tau_at_c M τ'‖) ^ n := pow_le_pow_left₀ hδ.le h_delta_bound_9 n
    have h_norm_pow_pos : 0 < ‖s₀‖ ^ n := pow_pos (norm_pos_iff.2 hs₀) n
    have hchain : η * δ ^ n < C * Real.exp (-(δ * ∑ i, ((fractional_linear_transformation γ τ') i i).im)) := by
      calc η * δ ^ n ≤ η * (‖s₀‖ ^ n * ‖eval_tau_at_c M τ'‖ ^ n) := by
            rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h_degree_bound_17 hη.le
        _ = ‖s₀‖ ^ n * (η * ‖eval_tau_at_c M τ'‖ ^ n) := by ring
        _ < ‖s₀‖ ^ n * ∏ c ∈ T, ‖eval_tau_at_c M τ' c‖ := mul_lt_mul_of_pos_left log_bound h_norm_pow_pos
        _ ≤ _ := hχ'
    have c_pos : 0 < C := by
      by_contra h
      replace h := not_lt.1 h
      have : C * Real.exp (-(δ * ∑ i, ((fractional_linear_transformation γ τ') i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
      have : 0 < η * δ ^ n := by positivity
      linarith
    have hq : 0 < η * δ ^ n / C := by positivity
    have hlt : η * δ ^ n / C < Real.exp (-(δ * ∑ i, ((fractional_linear_transformation γ τ') i i).im)) := by
      rw [div_lt_iff₀ c_pos]; linarith
    have nonvanishing_log_representation := (Real.log_lt_iff_lt_exp hq).2 hlt
    rw [le_div_iff₀ hδ]
    linarith

private def scale_couple_by_K {g M : ℕ} (K : ℕ) (hK : 0 < K) (c : derivation_rank_kernel_structure g M) :
    derivation_rank_kernel_structure g (M * K) :=
  (fun j => ⟨(c.1 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.1 j).2 hK⟩,
    fun j => ⟨(c.2 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.2 j).2 hK⟩)

private lemma invariant_under_scaling_gaussian_theta_transformations {g M K : ℕ} (hK : 0 < K)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) :
    theta_series_with_shift_gaussian_theta_transformations_3 (M * K) τ z (scale_couple_by_K K hK c) = theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
  have key : ∀ x : ℕ, ((x * K : ℕ) : ℂ) / ((M * K : ℕ) : ℂ) = (x : ℂ) / (M : ℂ) := by
    intro x
    have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    push_cast
    rw [mul_div_mul_right _ _ hK']
  simp only [theta_series_with_shift_gaussian_theta_transformations_3, scale_couple_by_K, key]

private lemma scaled_couples_satisfy_relation {g M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (c c' : derivation_rank_kernel_structure g M) :
    congruent_mod_M_over_N (M * K) M (scale_couple_by_K K hK c) (scale_couple_by_K K hK c') := by
  intro j
  rw [Nat.mul_div_cancel_left K hM]
  simp only [scale_couple_by_K]
  exact ⟨⟨((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ), by push_cast; ring⟩,
    ⟨((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ), by push_cast; ring⟩⟩

private lemma symplectic_transform_theta_up_to_scalar {g M : ℕ}
    (theta_transform_prop : theta_transformation_property_gaussian_theta_transformations_2) (hA : symplectic_action_well_definedness)
    (nonvanishing_period : theta_nonvanishing_gaussian_theta_transformations_5) (hM : 0 < M) (hM2 : 2 ∣ M) :
    ∃ L : ℕ, 0 < L ∧ ∀ δ ∈ symplecticGroup (Fin g) ℤ, congruent_identity_mod_n L δ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∃ A : Matrix (Fin g) (Fin g) ℂ,
        ∀ z : Fin g → ℂ, ∃ μ : ℂ, μ ≠ 0 ∧
          theta_function_gaussian_theta_transformations_3 M (fractional_linear_transformation δ τ) (A *ᵥ z) =
            μ • theta_function_gaussian_theta_transformations_3 M τ z := by
  have m_at_least_two : 2 ≤ M := Nat.le_of_dvd hM hM2
  obtain ⟨K, hK, hKM⟩ := theta_transform_prop g M m_at_least_two
  refine ⟨M * K * M, by positivity, fun δ hδ hcong τ hτ => ?_⟩
  obtain ⟨ε, h_epsilon_bound_2, h_epsilon_property⟩ := hKM (M * K) (by positivity) (dvd_mul_left K M) (dvd_mul_right M K)
    δ hδ hcong
  obtain ⟨A, h, -, hθ⟩ := h_epsilon_property τ hτ
  let c₀ : derivation_rank_kernel_structure g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  refine ⟨A, fun z => ?_⟩
  have discrete_gaussian_lattice : theta_function_gaussian_theta_transformations_3 M (fractional_linear_transformation δ τ) (A *ᵥ z) =
      (h z * ε (scale_couple_by_K K hK c₀)) • theta_function_gaussian_theta_transformations_3 M τ z := by
    funext c
    simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul]
    rw [← invariant_under_scaling_gaussian_theta_transformations hK, ← invariant_under_scaling_gaussian_theta_transformations hK τ z c,
      h_epsilon_bound_2 (scale_couple_by_K K hK c₀) (scale_couple_by_K K hK c)
        (scaled_couples_satisfy_relation hM hK c₀ c)]
    exact hθ z (scale_couple_by_K K hK c)
  refine ⟨h z * ε (scale_couple_by_K K hK c₀), fun h0 => ?_, discrete_gaussian_lattice⟩
  apply nonvanishing_period g M (fractional_linear_transformation δ τ) (A *ᵥ z) hM hM2 (hA g δ hδ τ hτ).2.1
  rw [discrete_gaussian_lattice, h0, zero_smul]

private lemma decompose_vector_via_invertible_matrix {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (z : Fin g → ℂ) : ∃ a b : Fin g → ℝ,
      z = τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) := by
  set Y := τ.map Complex.im with h_y_def_4
  have hY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hτ.2.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ fun j => (z j).im with ha_def
  have ha : Y *ᵥ a = fun j => (z j).im := by
    rw [ha_def, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨a, fun j => (z j).re - ∑ k, (τ j k).re * a k, ?_⟩
  funext i
  apply Complex.ext
  · simp [mulVec, dotProduct, Complex.re_sum]
  · have := congrFun ha i
    simp only [h_y_def_4, mulVec, dotProduct, Matrix.map_apply] at this
    simp [mulVec, dotProduct, Complex.im_sum, this]

private lemma bounded_real_decomposition_with_scalar {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (z : Fin g → ℂ) :
    ∃ a b : Fin g → ℝ, (∀ j, a j ∈ Set.Icc (0 : ℝ) M) ∧ (∀ j, b j ∈ Set.Icc (0 : ℝ) M) ∧
      ∃ μ : ℂ, μ ≠ 0 ∧ theta_function_gaussian_theta_transformations_3 M τ z =
        μ • theta_function_gaussian_theta_transformations_3 M τ (τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ)) := by
  obtain ⟨a₀, b₀, hz⟩ := decompose_vector_via_invertible_matrix hτ z
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have height_product_bound_height_invariance_and_dependence : ∀ x : ℝ, x - M * ⌊x / M⌋ ∈ Set.Icc (0 : ℝ) M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ hM'] at h1
    rw [div_lt_iff₀ hM'] at h2
    constructor <;> nlinarith
  set p : Fin g → ℤ := fun j => ⌊a₀ j / M⌋ with hp
  set q : Fin g → ℤ := fun j => ⌊b₀ j / M⌋ with hq
  set a : Fin g → ℝ := fun j => a₀ j - M * p j with ha
  set b : Fin g → ℝ := fun j => b₀ j - M * q j with hb
  set w : Fin g → ℂ := τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
  set P : Fin g → ℤ := fun j => (M : ℤ) * p j with hP
  set Q : Fin g → ℤ := fun j => (M : ℤ) * q j with hQ
  have hzw : z = w + shift_vector τ P Q := by
    rw [hz]
    funext i
    simp only [hw, shift_vector, ha, hb, hP, hQ, mulVec, dotProduct, Pi.add_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨a, b, fun j => height_product_bound_height_invariance_and_dependence _, fun j => height_product_bound_height_invariance_and_dependence _,
    Complex.exp (-(Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (P j : ℂ))) -
      2 * Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ w)), Complex.exp_ne_zero _, ?_⟩
  funext c
  simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul]
  rw [hzw, theta_quasi_periodicity_main g M τ w P Q c hτ.1]
  congr 1
  have h1 : (fun j => (P j : ℂ)) ⬝ᵥ (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) =
      (fun j => (P j : ℂ)) ⬝ᵥ w + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hP]
    push_cast
    field_simp
  have h2 : (fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (Q j : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hQ]
    push_cast
    field_simp
  rw [h1, h2, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  push_cast
  ring



private lemma scalar_norm_bound_from_lower_bound {ι : Type*} [Fintype ι] {s : ℂ} {v : ι → ℂ} {m N : ℝ}
    (hm : 0 < m) (ratio_le_sum_cross : m ≤ ‖v‖) (h : ‖s • v‖ ≤ N) : ‖s‖ ≤ N / m := by
  rw [norm_smul] at h
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg s]

private lemma theta_vector_norm_dominates_scaled_theta {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖s • eval_tau_at_c M τ‖ ≤ ‖sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s r) (Sum.inl c)

private lemma scaled_theta_norm_dominates {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖r • theta_function_gaussian_theta_transformations_3 M τ z‖ ≤ ‖sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s r) (Sum.inr c)

theorem theta_nonvanishing_implies_compact_witness (h_intro_101 : continuous_on_nonvanishing_set)
    (theta_transform_prop : theta_transformation_property_gaussian_theta_transformations_2) (nonvanishing_period : theta_nonvanishing_gaussian_theta_transformations_5) :
    compact_witness_property := by
  have hA : symplectic_action_well_definedness := symplectic_action_well_definedness_instance
  have h_nonvanishing_frame : symplectic_uniform_bound_property := theorem_base symplectic_action_well_definedness_instance
    positive_definite_integer_reduction_bound_holds symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_3 main_theorem_conjunction_assertion
  intro g
  obtain ⟨c, hc, h_main_bound_3⟩ := h_nonvanishing_frame g
  obtain ⟨M₁, hM₁⟩ := main_result_49 g c hc
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM log_height_division_bound τ z₀ hτ _ => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) log_height_division_bound
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have h_nat_decomp : M₁ ≤ M := by
    have := Nat.le_of_dvd hM log_height_division_bound
    omega
  obtain ⟨C, δ, hδ, h_frobenius_defect_eq⟩ := hM₁ M h_nat_decomp
  obtain ⟨T, hT, hχ⟩ := nonvanishing_on_divisible_level_holds g M hM h4 τ hτ
  obtain ⟨B, O₁, h_gaussian_2, hB⟩ :=
    local_boundedness_of_theta_sum hA theta_transform_conjecture_holds h2 hM hδ h_frobenius_defect_eq hT hχ
  obtain ⟨L, hL, ball_nonzero⟩ := symplectic_transform_theta_up_to_scalar (g := g) theta_transform_prop hA nonvanishing_period hM h2
  obtain ⟨R, h_cover_9, sympl_congruence_cover⟩ := finite_symplectic_congruence_cover (g := g) L hL
  set S₀ := {σ : Matrix (Fin g) (Fin g) ℂ | σ.IsSymm ∧ imaginary_part_lower_bound_condition c σ ∧
    ∑ i, (σ i i).im ≤ B} with im_sum_bound
  have h_regulator_bound : IsCompact S₀ := symmetric_matrix_set_is_compact hc B
  have h_height_bound_41 : ∀ σ ∈ S₀, symmetric_positive_definite_complex_matrix σ := fun σ hσ => positive_def_implies_has_mem hc hσ.1 hσ.2.1
  set set_union_image := ⋃ ρ ∈ R, fractional_linear_transformation ρ '' S₀ with rho_image_union
  have is_compact_bi_union : IsCompact set_union_image := R.isCompact_biUnion fun ρ hρ =>
    h_regulator_bound.image_of_continuousOn ((symplectic_action_continuous_on_domain hA (h_cover_9 ρ hρ)).mono h_height_bound_41)
  have h_height_bound_11 : ∀ σ ∈ set_union_image, symmetric_positive_definite_complex_matrix σ := by
    intro σ hσ
    obtain ⟨ρ, hρ, σ₀, h_convolution, rfl⟩ := Set.mem_iUnion₂.1 hσ
    exact (hA g ρ (h_cover_9 ρ hρ) σ₀ (h_height_bound_41 σ₀ h_convolution)).2.1
  set rule_kernel_hilbert_nullstellensatz_core : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) :=
    (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℝ) × (Fin g → ℝ) =>
      (q.1, q.1 *ᵥ (fun j => (q.2.1 j : ℂ)) + fun j => (q.2.2 j : ℂ))) ''
      (set_union_image ×ˢ (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M) ×ˢ
        (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M)) with h_in_pi_set
  have h_kw_nonneg : IsCompact rule_kernel_hilbert_nullstellensatz_core := by
    refine (is_compact_bi_union.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))).image ?_
    refine continuous_fst.prodMk ((continuous_fst.matrix_mulVec ?_).add ?_)
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have h_subset_4 : rule_kernel_hilbert_nullstellensatz_core ⊆ {p | symmetric_positive_definite_complex_matrix p.1} := by
    rintro _ ⟨q, ⟨hq, -, -⟩, rfl⟩
    exact h_height_bound_11 _ hq
  have complex_sign_to_zmod2 : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2 1 1) {p | symmetric_positive_definite_complex_matrix p.1} :=
    (h_intro_101 g M).comp (by fun_prop : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (p.1, p.2, (1 : ℂ),   (1 : ℂ))).continuousOn fun p hp => hp
  have hF₁ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      eval_tau_at_c M p.1) rule_kernel_hilbert_nullstellensatz_core :=
    ((continuous_pi fun c => continuous_apply (Sum.inl c)).comp_continuousOn
      (complex_sign_to_zmod2.mono h_subset_4)).congr fun p _ => by funext c; simp [sum_elim_linear_map_gaussian_theta_transformations_3]
  have hF₂ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      theta_function_gaussian_theta_transformations_3 M p.1 p.2) rule_kernel_hilbert_nullstellensatz_core :=
    ((continuous_pi fun c => continuous_apply (Sum.inr c)).comp_continuousOn
      (complex_sign_to_zmod2.mono h_subset_4)).congr fun p _ => by funext c; simp [sum_elim_linear_map_gaussian_theta_transformations_3, theta_function_gaussian_theta_transformations_3]
  obtain ⟨m₁, hm₁, h_lower_bound_15⟩ := compact_nonvanishing_lower_bound h_kw_nonneg hF₁ fun p hp =>
    nonvanishing_period g M p.1 0 hM h2 (h_subset_4 hp)
  obtain ⟨m₂, hm₂, h_lower_bound_8⟩ := compact_nonvanishing_lower_bound h_kw_nonneg hF₂ fun p hp =>
    nonvanishing_period g M p.1 p.2 hM h2 (h_subset_4 hp)
  set p₀ := theta_function_gaussian_theta_transformations_2 M τ z₀ with hp₀
  refine ⟨(fun q : (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) × ℂ × ℂ =>
      (q.1.1, q.1.2, q.2.1, q.2.2)) '' (rule_kernel_hilbert_nullstellensatz_core ×ˢ (Metric.closedBall 0 ((‖p₀‖ + 1) / m₁) ×ˢ
        Metric.closedBall 0 ((‖p₀‖ + 1) / m₂))), ?_, ?_,
    {x | (fun c => x (Sum.inl c)) ∈ O₁} ∩ Metric.ball p₀ 1, ?_, ?_⟩
  · exact (h_kw_nonneg.prod (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact h_subset_4 hq
  · refine Filter.inter_mem ?_ (Metric.ball_mem_nhds _ one_pos)
    exact (continuous_pi fun c => continuous_apply (Sum.inl c)).continuousAt.preimage_mem_nhds
      h_gaussian_2
  · intro τ' z s r hτ' hx
    have h1 : s • eval_tau_at_c M τ' ∈ O₁ := hx.1
    have hxn : ‖sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r‖ < ‖p₀‖ + 1 := norm_lt_of_mem_ball hx.2
    obtain ⟨γ₀, bdd_above_cond, obtain_gamma_witness⟩ := h_main_bound_3 τ' hτ'
    have h_in_weight_submodule_2 := hB τ' s γ₀ hτ' bdd_above_cond obtain_gamma_witness h1
    have gamma_in_s0 : fractional_linear_transformation γ₀ τ' ∈ S₀ :=
      ⟨(hA g γ₀ bdd_above_cond τ' hτ').2.1.1, obtain_gamma_witness, h_in_weight_submodule_2⟩
    obtain ⟨ρ, h_rho_bound_6, hcong⟩ := sympl_congruence_cover γ₀ bdd_above_cond
    have h_rho_gamma_mem : ρ * γ₀ ∈ symplecticGroup (Fin g) ℤ := mul_mem (h_cover_9 ρ h_rho_bound_6) bdd_above_cond
    have hact : fractional_linear_transformation (ρ * γ₀) τ' = fractional_linear_transformation ρ (fractional_linear_transformation γ₀ τ') :=
      (hA g γ₀ bdd_above_cond τ' hτ').2.2 ρ (h_cover_9 ρ h_rho_bound_6)
    have h_tendsto_5 : fractional_linear_transformation (ρ * γ₀) τ' ∈ set_union_image := by
      rw [hact]
      exact Set.mem_iUnion₂.2 ⟨ρ, h_rho_bound_6, _, gamma_in_s0, rfl⟩
    obtain ⟨A, h_det_eq⟩ := ball_nonzero (ρ * γ₀) h_rho_gamma_mem hcong τ' hτ'
    obtain ⟨μ₀, hμ₀, h_siegel_exists⟩ := h_det_eq 0
    obtain ⟨μ₁, hμ₁, h_mu_property_2⟩ := h_det_eq z
    rw [mulVec_zero] at h_siegel_exists
    obtain ⟨a, b, ha, hb, μ₂, hμ₂, height_product_bound_height_invariance_and_dependence⟩ := bounded_real_decomposition_with_scalar hM (h_height_bound_11 _ h_tendsto_5) (A *ᵥ z)
    set τ'' := fractional_linear_transformation (ρ * γ₀) τ' with h_in_image
    set w : Fin g → ℂ := τ'' *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
    have hwK : (τ'', w) ∈ rule_kernel_hilbert_nullstellensatz_core := ⟨(τ'', a, b), ⟨h_tendsto_5, fun j _ => ha j, fun j _ => hb j⟩, rfl⟩
    have heq : sum_elim_linear_map_gaussian_theta_transformations_3 M τ'' w (s * μ₀⁻¹) (r * μ₁⁻¹ * μ₂) = sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z s r := by
      funext x
      rcases x with c | c
      · have e := congrFun h_siegel_exists c
        simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul] at e
        simp only [sum_elim_linear_map_gaussian_theta_transformations_3, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, eval_tau_at_c,
          theta_series_zero_linear_term, e]
        field_simp
      · have e := congrFun h_mu_property_2 c
        have e' := congrFun height_product_bound_height_invariance_and_dependence c
        simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul] at e e'
        simp only [sum_elim_linear_map_gaussian_theta_transformations_3, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc (r * μ₁⁻¹), ← e', e]
        field_simp
    refine ⟨(τ'', w, s * μ₀⁻¹, r * μ₁⁻¹ * μ₂), ⟨((τ'', w), s * μ₀⁻¹, r * μ₁⁻¹ * μ₂),
      ⟨hwK, ?_, ?_⟩, rfl⟩, heq⟩
    · rw [mem_closedBall_zero_iff]
      refine scalar_norm_bound_from_lower_bound hm₁ (h_lower_bound_15 _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact theta_vector_norm_dominates_scaled_theta τ'' w _ _
    · rw [mem_closedBall_zero_iff]
      refine scalar_norm_bound_from_lower_bound hm₂ (h_lower_bound_8 _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact scaled_theta_norm_dominates τ'' w _ _

end bounded_height_framework_2.gaussian_theta_transformations
