module
public import Proofs.mahler_measure_lattice_reduction

public import Proofs.symplectic_theta_conjecture

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

private theorem root_of_unity_subsequence_extraction {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = b := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber f
  have h : ∃ᶠ n in atTop, f n = b :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hb)
  obtain ⟨φ, hφ, h_orthogonality⟩ := extraction_of_frequently_atTop h
  exact ⟨b, φ, hφ, h_orthogonality⟩

private theorem matrix_op_one_is_identity {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    fractional_linear_transformation 1 τ = τ := by
  have hd_one_one : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have blocks_eq : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [fractional_linear_transformation, upper_block_linear_action, lower_block_linear_action, hd_one_one, h12, h21, blocks_eq]

private theorem limit_preserves_positive_semidefinite {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ}
    (hsymm : ∀ k, (τ k).IsSymm) (h_main_bound_3 : ∀ k, imaginary_part_lower_bound_condition c (τ k))
    (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j))) : symmetric_positive_definite_complex_matrix σ := by
  have hasFDeriv_im_of_hasDerivAt : ∀ i j, Tendsto (fun k => (τ k i j).im) atTop (𝓝 (σ i j).im) := fun i j =>
    (Complex.continuous_im.tendsto _).comp (hlim i j)
  have hsym : σ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((hlim j i).congr fun k => (hsymm k).apply i j) (hlim i j)
  have hdiag : ∀ i, c ≤ (σ i i).im := fun i => ge_of_tendsto' (hasFDeriv_im_of_hasDerivAt i i) fun k => (h_main_bound_3 k).1 i
  have vec_dot_prop : ∀ m : Fin g → ℝ,
      c * ∑ i, (σ i i).im * m i ^ 2 ≤ m ⬝ᵥ σ.map Complex.im *ᵥ m := by
    intro m
    refine le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (hasFDeriv_im_of_hasDerivAt i i).mul_const _)) ?_
      fun k => (h_main_bound_3 k).2.2.1 m
    simp only [dotProduct, mulVec, Matrix.map_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (hasFDeriv_im_of_hasDerivAt i j).mul tendsto_const_nhds)
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [hsym.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have hi' : m i ≠ 0 := hi
    have h1 : 0 < (σ i i).im * m i ^ 2 := mul_pos (hc.trans_le (hdiag i)) (by positivity)
    have h2 : (σ i i).im * m i ^ 2 ≤ ∑ j, (σ j j).im * m j ^ 2 :=
      Finset.single_le_sum (f := fun j => (σ j j).im * m j ^ 2)
        (fun j _ => mul_nonneg (hc.le.trans (hdiag j)) (sq_nonneg _)) (Finset.mem_univ i)
    rw [star_trivial]
    nlinarith [vec_dot_prop m]

private noncomputable def symmetric_matrix_pair_weight {g : ℕ} (Δ : Matrix (Fin g) (Fin g) ℂ)
    (p : upper_triangle_indices g) : ℂ :=
  if p.1.1 = p.1.2 then Δ p.1.1 p.1.2 / 2 else Δ p.1.1 p.1.2

private theorem symmetric_matrix_pair_decomposition {g : ℕ} {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, symmetric_matrix_pair_weight Δ p • symmetric_single_entry_matrix p = Δ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, symmetric_single_entry_matrix, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases le_or_gt i j with hij | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · by_cases h : i = j
      · subst h
        simp [symmetric_matrix_pair_weight]
        ring
      · simp [symmetric_matrix_pair_weight, h, Ne.symm h]
    · rintro ⟨⟨a, b⟩, hab⟩ _ kernel_nonzero
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact kernel_nonzero rfl
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        obtain rfl : a = b := le_antisymm hab hij
        exact kernel_nonzero rfl
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [symmetric_matrix_pair_weight, hij.ne, hij.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ kernel_nonzero
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (hab.trans_lt hij) (lt_irrefl _)
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact kernel_nonzero rfl
      simp [h1, h2]
    · simp

private theorem tendsto_matrix_polynomial_eval {g M : ℕ} (hsmooth : theta_local_analyticity)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : symmetric_positive_definite_complex_matrix σ)
    (hsymm : ∀ k, (τ k).IsSymm) (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j)))
    (c : derivation_rank_kernel_structure g M) :
    Tendsto (fun k => theta_series_zero_linear_term M (τ k) c) atTop (𝓝 (theta_series_zero_linear_term M σ c)) := by
  obtain ⟨ε, hε, -, hdiff⟩ := hsmooth g M σ hσ
  have hcont : ContinuousAt (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis σ t) c) 0 :=
    (hdiff c).continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
  have ht : Tendsto (fun k => symmetric_matrix_pair_weight (τ k - σ)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    have h0 : Tendsto (fun k => (τ k - σ) p.1.1 p.1.2) atTop (𝓝 0) := by
      simpa using (hlim p.1.1 p.1.2).sub_const (σ p.1.1 p.1.2)
    unfold symmetric_matrix_pair_weight
    split_ifs
    · simpa using h0.div_const 2
    · exact h0
  have h_sigma_exists_2 : tau_deformation_by_basis σ 0 = σ := by simp [tau_deformation_by_basis]
  have h := hcont.tendsto.comp ht
  simp only [Function.comp_def, h_sigma_exists_2] at h
  refine h.congr fun k => ?_
  rw [tau_deformation_by_basis, symmetric_matrix_pair_decomposition ((hsymm k).sub hσ.1), add_sub_cancel]

private def bounded_eval_condition (g M : ℕ) (c C δ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → imaginary_part_lower_bound_condition c τ →
    (∃ c' : derivation_rank_kernel_structure g M, δ ≤ ‖theta_series_zero_linear_term M τ c'‖) ∧
    (∀ c' : derivation_rank_kernel_structure g M, ‖theta_series_zero_linear_term M τ c'‖ ≤ C) ∧
    ∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
      ‖eval (eval_tau_at_c M τ) (product_of_variables_gaussian_theta_transformations T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

private theorem limit_factorization_preservation {g M : ℕ} {c C δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hsmooth : theta_local_analyticity) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : bounded_eval_condition g M c C δ)
    (π : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) {ζ : derivation_rank_kernel_structure g M → ℂ}
    (hζ : ∀ c', ‖ζ c'‖ = 1) {T : Finset (derivation_rank_kernel_structure g M)}
    (h_finset_property : good_finset_gaussian_theta_transformations M (T.map π.toEmbedding))
    {u : ℕ → derivation_rank_kernel_structure g M → ℂ} {x : derivation_rank_kernel_structure g M → ℂ}
    (h_tendsto_sum : Tendsto u atTop (𝓝 x)) (h_prod_ne_zero : eval x (product_of_variables_gaussian_theta_transformations T) ≠ 0)
    {σ : ℕ → Matrix (Fin g) (Fin g) ℂ} (hσ : ∀ n, symmetric_positive_definite_complex_matrix (σ n))
    (h_derivation_in : ∀ n, imaginary_part_lower_bound_condition c (σ n)) {μ : ℕ → ℂ}
    (hu : ∀ n c', u n c' = μ n * ((ζ c')⁻¹ * theta_series_zero_linear_term M (σ n) (π c'))) :
    ∃ σ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix σ' ∧ ∃ μ' : ℂ,
      ∀ c', x c' = μ' * ((ζ c')⁻¹ * theta_series_zero_linear_term M σ' (π c')) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u h_tendsto_sum)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  have h_polarization : ∀ n c', ‖u n c'‖ ≤ B := fun n c' => (norm_le_pi_norm (u n) c').trans (hB _ ⟨n, rfl⟩)
  have hnorm : ∀ n c', ‖u n c'‖ = ‖μ n‖ * ‖theta_series_zero_linear_term M (σ n) (π c')‖ := fun n c' => by
    rw [hu, norm_mul, norm_mul, norm_inv, hζ, inv_one, one_mul]
  have hμ : ∀ n, ‖μ n‖ ≤ B / δ := fun n => by
    obtain ⟨c1, hc1⟩ := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (hσ n) (h_derivation_in n)).1
    rw [le_div_iff₀ hδ]
    calc ‖μ n‖ * δ ≤ ‖μ n‖ * ‖theta_series_zero_linear_term M (σ n) c1‖ :=
          mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)
      _ = ‖u n (π.symm c1)‖ := by rw [hnorm, π.apply_symm_apply]
      _ ≤ B := h_polarization _ _
  have h_eval_product : ∀ n, ‖eval (u n) (product_of_variables_gaussian_theta_transformations T)‖ =
      ‖μ n‖ ^ T.card * ‖eval (eval_tau_at_c M (σ n)) (product_of_variables_gaussian_theta_transformations (T.map π.toEmbedding))‖ :=
    fun n => by
      simp only [product_of_variables_gaussian_theta_transformations, map_prod, eval_X, norm_prod, Finset.prod_map, hnorm,
        Finset.prod_mul_distrib, Finset.prod_const]
      rfl
  set η := ‖eval x (product_of_variables_gaussian_theta_transformations T)‖ / 2 with eta_def_2
  have hη : 0 < η := half_pos (norm_pos_iff.mpr h_prod_ne_zero)
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ n in atTop, η < ‖eval (u n) (product_of_variables_gaussian_theta_transformations T)‖ := by
    have h : Tendsto (fun n => ‖eval (u n) (product_of_variables_gaussian_theta_transformations T)‖) atTop
        (𝓝 ‖eval x (product_of_variables_gaussian_theta_transformations T)‖) :=
      (((MvPolynomial.continuous_eval _).tendsto x).comp h_tendsto_sum).norm
    exact h.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h_prod_ne_zero)))
  set K := (B / δ) ^ T.card * C with h_k_def_2
  set R := K / (η * δ) with r_def
  have pred_trace : ∀ n, η < ‖eval (u n) (product_of_variables_gaussian_theta_transformations T)‖ → ∑ i, (σ n i i).im ≤ R := fun n hn => by
    set t := ∑ i, (σ n i i).im
    have h1 := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (hσ n) (h_derivation_in n)).2.2 _ h_finset_property
    have hC : 0 ≤ C :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp ((norm_nonneg _).trans h1)
    have h2 : η < K * Real.exp (-(δ * t)) := calc
      η < ‖eval (u n) (product_of_variables_gaussian_theta_transformations T)‖ := hn
      _ = ‖μ n‖ ^ T.card * ‖eval (eval_tau_at_c M (σ n)) (product_of_variables_gaussian_theta_transformations (T.map π.toEmbedding))‖ :=
        h_eval_product n
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * t))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ n) _) h1 (norm_nonneg _)
          (by positivity)
      _ = K * Real.exp (-(δ * t)) := by rw [h_k_def_2, mul_assoc]
    have h3 : η * Real.exp (δ * t) < K := by
      have h := mul_lt_mul_of_pos_right h2 (Real.exp_pos (δ * t))
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
    have h4 : η * (δ * t + 1) ≤ η * Real.exp (δ * t) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hη.le
    rw [r_def, le_div_iff₀ (mul_pos hη hδ)]
    nlinarith
  set r := 1 / 2 + R / c with h_def_4
  have h_p_divides : ∀ n, ∑ i, (σ n i i).im ≤ R → ∀ i j, ‖σ n i j‖ ≤ r := fun n ht i j => by
    have hii : (σ n i i).im ≤ R :=
      (Finset.single_le_sum (f := fun k => (σ n k k).im)
        (fun k _ => hc.le.trans ((h_derivation_in n).1 k)) (Finset.mem_univ i)).trans ht
    have hasFDeriv_im_of_hasDerivAt : |(σ n i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((h_derivation_in n).2.1 i j).trans ((min_le_left _ _).trans hii)
    calc ‖σ n i j‖ ≤ |(σ n i j).re| + |(σ n i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ r := add_le_add ((h_derivation_in n).2.2.2 i j) hasFDeriv_im_of_hasDerivAt
  let w : ℕ → ℂ × (Fin g → Fin g → ℂ) := fun n => (μ n, fun i j => σ n i j)
  let S : Set (ℂ × (Fin g → Fin g → ℂ)) := Metric.closedBall (0 : ℂ) (B / δ) ×ˢ
    Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Metric.closedBall (0 : ℂ) r
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have delta_neighborhood : ∃ᶠ n in atTop, w n ∈ S := (aeval_homogeneous_scaling_independence_valuation.mono fun n hn =>
    ⟨mem_closedBall_zero_iff.mpr (hμ n), fun i _ j _ =>
      mem_closedBall_zero_iff.mpr (h_p_divides n (pred_trace n hn) i j)⟩).frequently
  obtain ⟨⟨μ', σ'⟩, -, ψ, hψ, hlim⟩ := hS.tendsto_subseq' delta_neighborhood
  have h_tendsto_mu_psi : Tendsto (fun k => μ (ψ k)) atTop (𝓝 μ') := (continuous_fst.tendsto _).comp hlim
  have h_tendsto_entries : ∀ i j, Tendsto (fun k => σ (ψ k) i j) atTop (𝓝 (σ' i j)) := fun i j => by
    have hcont : Continuous fun p : ℂ × (Fin g → Fin g → ℂ) => p.2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    exact (hcont.tendsto _).comp hlim
  have hσ' : symmetric_positive_definite_complex_matrix (σ' : Matrix (Fin g) (Fin g) ℂ) :=
    limit_preserves_positive_semidefinite hc (fun k => (hσ (ψ k)).1) (fun k => h_derivation_in (ψ k)) h_tendsto_entries
  refine ⟨σ', hσ', μ', fun c' => ?_⟩
  have h1 : Tendsto (fun k => u (ψ k) c') atTop (𝓝 (x c')) :=
    ((continuous_apply c').tendsto x).comp (h_tendsto_sum.comp hψ.tendsto_atTop)
  have h2 : Tendsto (fun k => u (ψ k) c') atTop
      (𝓝 (μ' * ((ζ c')⁻¹ * theta_series_zero_linear_term M σ' (π c')))) := by
    simp only [hu]
    exact h_tendsto_mu_psi.mul (tendsto_const_nhds.mul
      (tendsto_matrix_polynomial_eval hsmooth hσ' (fun k => (hσ (ψ k)).1) h_tendsto_entries _))
  exact tendsto_nhds_unique h1 h2

public theorem main_theorem_instance_gaussian_theta_transformations_3 : height_discriminant_degree_bounds.affine_nullstellensatz_bound_exists := by
  intro c₀ L hact h_main_bound_3 h_valuation_filtration hsmooth h_cont g
  obtain ⟨hc, h_exists_22⟩ := h_main_bound_3 g
  have hM₁ := h_cont g _ hc
  beta_reduce
  generalize L g (c₀ g) = M₁ at hM₁ ⊢
  generalize c₀ g = c at hc h_exists_22 hM₁
  refine ⟨by positivity, fun M hM hdvd x hx ⟨T, hT, h_prod_ne_zero⟩ => ?_⟩
  have hM2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have h_nat_decomp : M₁ ≤ M := (le_max_left _ _).trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_of_dvd hM hdvd))
  obtain ⟨C, δ, hδ, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hM₁ M h_nat_decomp
  obtain ⟨u, hu, h_tendsto_sum⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ lam is_homogeneous_5 using hu
  choose γ hγ h_gamma_prop_2 using fun n => h_exists_22 (τ n) (hτ n)
  choose π ζ hζ h_finset_property hspec using fun n => h_valuation_filtration g M hM2 (γ n) (hγ n)
  choose s A N hs hA heq using fun n => hspec n (τ n) (hτ n)
  have hθ : ∀ n c', theta_series_zero_linear_term M (fractional_linear_transformation (γ n) (τ n)) (π n c') =
      s n * ζ n c' * theta_series_zero_linear_term M (τ n) c' := fun n c' => by
    simpa [theta_series_zero_linear_term] using heq n 0 c'
  have hpos : 0 < 8 * M ^ 2 := by positivity
  let S : Set ℂ := {z | z ^ (8 * M ^ 2) = 1}
  have hS : S.Finite := (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset
    fun z hz =>
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hpos).mpr hz))
  have : Finite S := hS.to_subtype
  obtain ⟨⟨π₀, h_q_4⟩, φ, hφ, approx_implies_eq⟩ :=
    root_of_unity_subsequence_extraction fun n => (π n, fun c' => (⟨ζ n c', hζ n c'⟩ : S))
  have h_pi_comp : ∀ n, π (φ n) = π₀ := fun n => congrArg Prod.fst (approx_implies_eq n)
  have h_zeta_eq : ∀ n c', ζ (φ n) c' = h_q_4 c' := fun n c' =>
    congrArg (fun p : (derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) × (derivation_rank_kernel_structure g M → S) =>
      (p.2 c' : ℂ)) (approx_implies_eq n)
  have h_36 : ∀ c', ‖(h_q_4 c' : ℂ)‖ = 1 := fun c' => norm_eq_one_of_pow_eq_one (h_q_4 c').2 hpos.ne'
  have h_nonzero_7 : ∀ c', (h_q_4 c' : ℂ) ≠ 0 := fun c' h => by simpa [h] using h_36 c'
  have key : ∀ n c', u (φ n) c' = lam (φ n) * (s (φ n))⁻¹ *
      ((h_q_4 c' : ℂ)⁻¹ * theta_series_zero_linear_term M (fractional_linear_transformation (γ (φ n)) (τ (φ n))) (π₀ c')) :=
    fun n c' => by
      rw [is_homogeneous_5, ← h_pi_comp n, hθ, h_zeta_eq]
      have h1 := hs (φ n)
      have h2 := h_nonzero_7 c'
      simp only [Pi.smul_apply, smul_eq_mul, eval_tau_at_c]
      field_simp
  have good_finset_theta : good_finset_gaussian_theta_transformations M (T.map π₀.toEmbedding) := by
    simpa only [h_pi_comp 0] using h_finset_property (φ 0) T hT
  obtain ⟨σ', hσ', μ', hx'⟩ := limit_factorization_preservation hc hδ hsmooth homogeneous_poly_eval_bound_galois_valuation_analytic_structure π₀ h_36 good_finset_theta
    (h_tendsto_sum.comp hφ.tendsto_atTop) h_prod_ne_zero (fun n => (hact g _ (hγ (φ n)) _ (hτ (φ n))).2.1)
    (fun n => h_gamma_prop_2 (φ n)) key
  let G : symplecticGroup (Fin g) ℤ := ⟨γ (φ 0), hγ (φ 0)⟩
  obtain ⟨-, h_in_image, hcomp⟩ := hact g (G⁻¹).1 (G⁻¹).2 σ' hσ'
  have house_one_le_one_house_function_and_theta_polynomials : γ (φ 0) * (G⁻¹).1 = 1 := by
    change ((G * G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1
    rw [mul_inv_cancel]
    rfl
  have h_rk_apply : fractional_linear_transformation (γ (φ 0)) (fractional_linear_transformation (G⁻¹).1 σ') = σ' := by
    rw [← hcomp _ (hγ (φ 0)), house_one_le_one_house_function_and_theta_polynomials, matrix_op_one_is_identity]
  obtain ⟨s'', A'', N'', hs'', -, h_spec_result⟩ := hspec (φ 0) _ h_in_image
  refine ⟨_, h_in_image, μ' * s'', funext fun c' => ?_⟩
  have h := h_spec_result 0 c'
  simp only [mulVec_zero, zero_dotProduct, mul_zero, Complex.exp_zero, mul_one, h_rk_apply, h_pi_comp,
    h_zeta_eq] at h
  rw [hx' c']
  change μ' * ((h_q_4 c' : ℂ)⁻¹ * theta_series_with_shift_gaussian_theta_transformations_3 M σ' 0 (π₀ c')) =
    μ' * s'' * theta_series_with_shift_gaussian_theta_transformations_3 M (fractional_linear_transformation (G⁻¹).1 σ') 0 c'
  rw [h]
  have h2 := h_nonzero_7 c'
  field_simp

end bounded_height_framework_2.gaussian_theta_transformations
