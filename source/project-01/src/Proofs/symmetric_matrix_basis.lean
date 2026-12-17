module
public import Proofs.gaussian_theta_transformations_8

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex Filter Topology

variable {g : ℕ}

private def diagonal_factor (p : upper_triangle_indices g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def weighted_matrix_entry_gaussian_theta_transformations (p : upper_triangle_indices g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  diagonal_factor p * X p.1.1 p.1.2

private lemma weighted_entry_linear {ι : Type} (s : Finset ι) (p : upper_triangle_indices g) (c : ι → ℂ)
    (X : ι → Matrix (Fin g) (Fin g) ℂ) :
    weighted_matrix_entry_gaussian_theta_transformations p (∑ i ∈ s, c i • X i) = ∑ i ∈ s, c i * weighted_matrix_entry_gaussian_theta_transformations p (X i) := by
  simp only [weighted_matrix_entry_gaussian_theta_transformations, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma weighted_entry_orthogonality (p q : upper_triangle_indices g) :
    weighted_matrix_entry_gaussian_theta_transformations p (symmetric_single_entry_matrix q) = if p = q then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [weighted_matrix_entry_gaussian_theta_transformations, diagonal_factor, symmetric_single_entry_matrix, Matrix.add_apply, Matrix.single_apply,
    Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h1 : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h : c = d
    · subst h; norm_num
    · simp [h, Ne.symm h]
  · have h2 : ¬ (a = c ∧ b = d) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
    by_cases h3 : d = a ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h3
      have : c = d := le_antisymm hcd hab
      subst this; simp at h1
    · simp [h1, h2, h3]

private lemma sum_symm_basis_decomposition {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : upper_triangle_indices g, weighted_matrix_entry_gaussian_theta_transformations p X • symmetric_single_entry_matrix p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : upper_triangle_indices g)]
  · simp only [Matrix.smul_apply, symmetric_single_entry_matrix, Matrix.add_apply, Matrix.single_apply,
      weighted_matrix_entry_gaussian_theta_transformations, diagonal_factor, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ kernel_nonzero
    simp only [Matrix.smul_apply, symmetric_single_entry_matrix, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact kernel_nonzero (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact kernel_nonzero (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private def symm_square_rep (P : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (upper_triangle_indices g) (upper_triangle_indices g) ℂ :=
  Matrix.of fun p q => weighted_matrix_entry_gaussian_theta_transformations p (P * symmetric_single_entry_matrix q * Pᵀ)

private lemma symm_basis_is_symm (p : upper_triangle_indices g) : (symmetric_single_entry_matrix p).IsSymm := by
  simp [Matrix.IsSymm, symmetric_single_entry_matrix, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma conjugate_symm_is_symm (P : Matrix (Fin g) (Fin g) ℂ) {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : (P * X * Pᵀ).IsSymm := by
  simp [Matrix.IsSymm, Matrix.transpose_mul, hX.eq, Matrix.mul_assoc]

private lemma symm_square_rep_mul (P Q : Matrix (Fin g) (Fin g) ℂ) :
    symm_square_rep (P * Q) = symm_square_rep P * symm_square_rep Q := by
  ext p q
  have hQ := sum_symm_basis_decomposition (conjugate_symm_is_symm Q (symm_basis_is_symm q))
  have : P * Q * symmetric_single_entry_matrix q * (P * Q)ᵀ = P * (Q * symmetric_single_entry_matrix q * Qᵀ) * Pᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  simp only [symm_square_rep, Matrix.of_apply, Matrix.mul_apply]
  rw [this]
  calc weighted_matrix_entry_gaussian_theta_transformations p (P * (Q * symmetric_single_entry_matrix q * Qᵀ) * Pᵀ)
      = weighted_matrix_entry_gaussian_theta_transformations p (∑ r, weighted_matrix_entry_gaussian_theta_transformations r (Q * symmetric_single_entry_matrix q * Qᵀ) •
          (P * symmetric_single_entry_matrix r * Pᵀ)) := by
        congr 1
        conv_lhs => rw [← hQ]
        simp [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        rw [weighted_entry_linear]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma symm_square_rep_one : symm_square_rep (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext p q
  simp [symm_square_rep, weighted_entry_orthogonality, Matrix.one_apply]

private lemma symm_square_rep_diagonal (d : Fin g → ℂ) :
    symm_square_rep (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext p q
  have := weighted_entry_orthogonality p q
  simp only [weighted_matrix_entry_gaussian_theta_transformations] at this
  simp only [symm_square_rep, Matrix.of_apply, weighted_matrix_entry_gaussian_theta_transformations, Matrix.diagonal_transpose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
  calc diagonal_factor p * (d p.1.1 * symmetric_single_entry_matrix q p.1.1 p.1.2 * d p.1.2)
      = d p.1.1 * d p.1.2 * (diagonal_factor p * symmetric_single_entry_matrix q p.1.1 p.1.2) := by ring
    _ = _ := by rw [this]; split_ifs <;> simp_all

private lemma symm_square_transvection_det {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (symm_square_rep (transvection i j c)).det = 1 := by
  let D : ℂ → ℂ := fun c => (symm_square_rep (transvection i j c)).det
  let Λ : Matrix (Fin g) (Fin g) ℂ := diagonal fun k => if k = i then 2 else 1
  have hcomm : Λ * transvection i j c = transvection i j (2 * c) * Λ := by
    ext a b
    simp only [Λ, transvection, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hij, Ne.symm hij]
    · simp only [h1, ite_false, add_zero]
      by_cases hab : a = b
      · subst hab; simp [mul_comm]
      · simp [hab]
  have hΛ : (symm_square_rep Λ).det ≠ 0 := by
    rw [symm_square_rep_diagonal, det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero ?_ ?_ <;>
      · split_ifs <;> norm_num
  have h2 : D (2 * c) = D c := by
    have := congr_arg (fun M => (symm_square_rep M).det) hcomm
    simp only [symm_square_rep_mul, det_mul] at this
    exact (mul_left_cancel₀ hΛ (this.trans (mul_comm _ _))).symm
  have hsq : D (2 * c) = D c * D c := by
    simp only [D, ← det_mul, ← symm_square_rep_mul, transvection_mul_transvection_same i j hij, two_mul]
  have hinv : D c * D (-c) = 1 := by
    simp only [D, ← det_mul, ← symm_square_rep_mul, transvection_mul_transvection_same i j hij,
      add_neg_cancel, transvection_zero, symm_square_rep_one, det_one]
  have kernel_nonzero : D c ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have : D c * D c = D c * 1 := by rw [← hsq, h2, mul_one]
  exact mul_left_cancel₀ kernel_nonzero this

private lemma prod_pair_mul_pow (d : Fin g → ℂ) :
    ∏ p : upper_triangle_indices g, (d p.1.1 * d p.1.2) = (∏ i, d i) ^ (g + 1) := by
  rw [Finset.prod_mul_distrib]
  have hs : ∀ x : Fin g × Fin g, x ∈ Finset.univ.filter (fun x : Fin g × Fin g => x.1 ≤ x.2) ↔
      x.1 ≤ x.2 := by simp
  have h1 : ∏ p : upper_triangle_indices g, d p.1.1 = ∏ i, d i ^ (g - i : ℕ) := by
    rw [← Finset.prod_subtype _ hs (fun x => d x.1), Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k : Fin g => i ≤ k) = Finset.Ici i by ext; simp, Fin.card_Ici]
  have h2 : ∏ p : upper_triangle_indices g, d p.1.2 = ∏ i, d i ^ ((i : ℕ) + 1) := by
    rw [← Finset.prod_subtype _ hs (fun x => d x.2), Finset.prod_filter, Fintype.prod_prod_type,
      Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k : Fin g => k ≤ i) = Finset.Iic i by ext; simp, Fin.card_Iic]
  rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add]
  congr 1
  have := i.isLt
  omega

private lemma card_symm_pairs : Fintype.card (upper_triangle_indices g) = g * (g + 1) / 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := by
    intro b
    rw [← Finset.card_filter,
      show Finset.univ.filter (fun k : Fin g => k ≤ b) = Finset.Iic b by ext; simp,
      Fin.card_Iic]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) g]
  have := Finset.sum_range_succ' (fun i : ℕ => i) g
  rw [Finset.sum_range_id] at this
  simp only [add_zero, Nat.add_sub_cancel] at this
  rw [← this, mul_comm]

private lemma symm_square_rep_det (P : Matrix (Fin g) (Fin g) ℂ) :
    (symm_square_rep P).det = P.det ^ (g + 1) := by
  refine Matrix.diagonal_transvection_induction
    (fun M => (symm_square_rep M).det = M.det ^ (g + 1)) P ?_ ?_ ?_
  · intro d _
    rw [symm_square_rep_diagonal, det_diagonal, det_diagonal, prod_pair_mul_pow]
  · intro t
    show (symm_square_rep (transvection t.i t.j t.c)).det = (transvection t.i t.j t.c).det ^ (g + 1)
    rw [symm_square_transvection_det t.hij, det_transvection_of_ne _ _ t.hij, one_pow]
  · intro A B hA hB
    rw [symm_square_rep_mul, det_mul, det_mul, hA, hB, mul_pow]

private lemma posdef_neighborhood {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∀ᶠ Z in 𝓝 Y, ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Z *ᵥ x := by
  have hF : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hK := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := Y) (P := fun Z x => 0 < x ⬝ᵥ Z *ᵥ x) fun x hx => by
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      have : 0 < x ⬝ᵥ Y *ᵥ x := by simpa using hY.dotProduct_mulVec_pos hx0
      exact (hF.tendsto (Y, x)).eventually (lt_mem_nhds this)
  filter_upwards [hK] with Z morphism_evaluation_at_points x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h := morphism_evaluation_at_points _ hu
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
  rw [← mul_assoc] at h
  exact pos_of_mul_pos_right h (by positivity)

private lemma imag_symm_is_hermitian {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    (X.map Complex.im).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hX.apply i j]

private lemma unitary_of_special {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : symmetric_positive_definite_complex_matrix σ) :
    σ ∈ positive_definite_imaginary_set g := by
  have h : (σ + σᵀ).map Complex.im = (2 : ℝ) • σ.map Complex.im := by
    rw [hσ.1.eq]; ext i j; simp [two_mul]
  show ((σ + σᵀ).map Complex.im).PosDef
  rw [h]
  exact hσ.2.smul (by norm_num)

private lemma unitary_group_open {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ positive_definite_imaginary_set g) :
    {x : Fin g → Fin g → ℂ | Matrix.of x ∈ positive_definite_imaginary_set g} ∈ 𝓝 (Matrix.of.symm σ) := by
  let F : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℝ :=
    fun x => (Matrix.of x + (Matrix.of x)ᵀ).map Complex.im
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [F, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  have := (hF.tendsto (Matrix.of.symm σ)).eventually (posdef_neighborhood hσ)
  filter_upwards [this] with x hx
  exact Matrix.PosDef.of_dotProduct_mulVec_pos
    (imag_symm_is_hermitian (Matrix.isSymm_add_transpose_self _)) fun v ratio_le_sum_cross => by simpa using hx v ratio_le_sum_cross

private lemma unitary_perturbation {τ E : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (hE : E.IsSymm) : ∀ᶠ t : ℂ in 𝓝 0, symmetric_positive_definite_complex_matrix (τ + t • E) := by
  let F : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => (τ + t • E).map Complex.im
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [F, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : F 0 = τ.map Complex.im := by simp [F]
  have hT := hF.tendsto 0
  rw [h0] at hT
  filter_upwards [hT.eventually (posdef_neighborhood hτ.2)] with t ht
  have hS : (τ + t • E).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hτ.1.eq, hE.eq]
  exact ⟨hS, Matrix.PosDef.of_dotProduct_mulVec_pos (imag_symm_is_hermitian hS)
    fun v ratio_le_sum_cross => by simpa using ht v ratio_le_sum_cross⟩

private lemma differentiable_at_inverse_linear_perturbation {B₀ B₁ : Matrix (Fin g) (Fin g) ℂ} (h : B₀.det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun t : ℂ => (B₀ + t • B₁)⁻¹ i j) 0 := by
  let B : Matrix (Fin g) (Fin g) (Polynomial ℂ) :=
    B₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B₁.map Polynomial.C
  have hB : ∀ t : ℂ, (Polynomial.evalRingHom t).mapMatrix B = B₀ + t • B₁ := by
    intro t; ext a b; simp [B]; ring
  have det_bound_divisibility : ∀ t : ℂ, (B₀ + t • B₁).det = B.det.eval t := by
    intro t; rw [← hB t, ← RingHom.map_det]; rfl
  have hadj : ∀ t : ℂ, (B₀ + t • B₁).adjugate i j = (B.adjugate i j).eval t := by
    intro t; rw [← hB t, ← RingHom.map_adjugate]; rfl
  have : (fun t : ℂ => (B₀ + t • B₁)⁻¹ i j) =
      fun t => (B.det.eval t)⁻¹ * (B.adjugate i j).eval t := by
    funext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', det_bound_divisibility, hadj]
  rw [this]
  refine ((B.det.differentiableAt (x := (0 : ℂ))).inv ?_).mul
    ((B.adjugate i j).differentiableAt (x := (0 : ℂ)))
  rw [← det_bound_divisibility]
  simpa using h

private lemma has_deriv_at_matrix_product {F G : ℂ → Matrix (Fin g) (Fin g) ℂ}
    {F' G' : Matrix (Fin g) (Fin g) ℂ}
    (hF : HasDerivAt (fun t => Matrix.of.symm (F t)) (Matrix.of.symm F') 0)
    (hG : HasDerivAt (fun t => Matrix.of.symm (G t)) (Matrix.of.symm G') 0) :
    HasDerivAt (fun t => Matrix.of.symm (F t * G t)) (Matrix.of.symm (F' * G 0 + F 0 * G')) 0 := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.of_symm_apply, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hF i) k
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hG k) j
  simp only [Matrix.of_symm_apply] at h1 h2
  exact h1.mul h2

private lemma has_deriv_at_tau_times_inverse {τ C E A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hC : C.IsSymm) (ha_def_2 : A = C * τ + 1) (hA : A.det ≠ 0) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm ((τ + t • E) * (C * (τ + t • E) + 1)⁻¹))
      (Matrix.of.symm ((A⁻¹)ᵀ * E * A⁻¹)) 0 := by
  have lex_value_group : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hR : ∀ t : ℂ, C * (τ + t • E) + 1 = A + t • (C * E) := by
    intro t; rw [ha_def_2, Matrix.mul_add, Matrix.mul_smul]; abel
  let ψ : ℂ → Matrix (Fin g) (Fin g) ℂ := fun t => (τ + t • E) * (C * (τ + t • E) + 1)⁻¹
  have hdiff : DifferentiableAt ℂ (fun t => Matrix.of.symm (ψ t)) 0 := by
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    simp only [ψ, hR, Matrix.of_symm_apply, Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have h1 : DifferentiableAt ℂ (fun t : ℂ => (τ + t • E) i k) 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    exact h1.mul (differentiable_at_inverse_linear_perturbation hA k j)
  have hψ' : HasDerivAt (fun t => Matrix.of.symm (ψ t))
      (Matrix.of.symm (Matrix.of (deriv (fun t => Matrix.of.symm (ψ t)) 0))) 0 :=
    hdiff.hasDerivAt
  set X := Matrix.of (deriv (fun t => Matrix.of.symm (ψ t)) 0) with h_ratio_quantity_eq
  have h_has_fderiv_3 : HasDerivAt (fun t : ℂ => Matrix.of.symm (C * (τ + t • E) + 1))
      (Matrix.of.symm (C * E)) 0 := by
    simp only [hR]
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm (C * E))).const_add
      (Matrix.of.symm A)
    rw [one_smul] at this
    exact this
  have H_product_rule := has_deriv_at_matrix_product hψ' h_has_fderiv_3
  have hc : Continuous fun t : ℂ => (C * (τ + t • E) + 1).det := by
    simp only [hR]
    exact (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have aeval_homogeneous_scaling_independence_valuation : (fun t => Matrix.of.symm (ψ t * (C * (τ + t • E) + 1))) =ᶠ[𝓝 0]
      fun t => Matrix.of.symm (τ + t • E) := by
    filter_upwards [hc.continuousAt.eventually_ne (by simpa [← ha_def_2] using hA)] with t ht
    simp only [ψ, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 ht),
      Matrix.mul_one]
  have has_deriv_at_smul_single : HasDerivAt (fun t : ℂ => Matrix.of.symm (τ + t • E)) (Matrix.of.symm E) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm E)).const_add (Matrix.of.symm τ)
    rw [one_smul] at this
    exact this
  have v_le_bound_expr := H_product_rule.unique (has_deriv_at_smul_single.congr_of_eventuallyEq aeval_homogeneous_scaling_independence_valuation)
  have hX : X * A + τ * A⁻¹ * (C * E) = E := by
    have := Matrix.of.symm.injective v_le_bound_expr
    simpa [ψ, ← ha_def_2] using this
  have hT : (A⁻¹)ᵀ = 1 - τ * A⁻¹ * C := by
    rw [Matrix.transpose_nonsing_inv]
    have h_transpose_eq : Aᵀ = τ * C + 1 := by
      rw [ha_def_2]; simp [Matrix.transpose_add, Matrix.transpose_mul, hτ.eq, hC.eq]
    rw [h_transpose_eq]
    refine Matrix.inv_eq_left_inv ?_
    have key : τ * A⁻¹ * C * (τ * C + 1) = τ * C := by
      calc τ * A⁻¹ * C * (τ * C + 1) = τ * (A⁻¹ * (C * τ + 1)) * C := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_one]
        _ = τ * C := by rw [← ha_def_2, Matrix.nonsing_inv_mul _ lex_value_group, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.one_mul, key, add_sub_cancel_left]
  have x_eq_inverse_transpose : X = (A⁻¹)ᵀ * E * A⁻¹ := by
    calc X = X * A * A⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ lex_value_group, Matrix.mul_one]
      _ = (E - τ * A⁻¹ * (C * E)) * A⁻¹ := by rw [eq_sub_of_add_eq hX]
      _ = (A⁻¹)ᵀ * E * A⁻¹ := by
          rw [hT]; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [← x_eq_inverse_transpose]
  exact hψ'

private def embed_matrix_option {n : Type} (a : ℂ) (u : n → ℂ) (B : Matrix n n ℂ) :
    Matrix (Option n) (Option n) ℂ :=
  Matrix.of fun x y => x.elim (y.elim a u) fun p => y.elim 0 fun q => B p q

private lemma det_embed_matrix_option {n : Type} [Fintype n] [DecidableEq n] (a : ℂ) (u : n → ℂ)
    (B : Matrix n n ℂ) : (embed_matrix_option a u B).det = a * B.det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0} n)]
  have : Matrix.reindex (Equiv.optionEquivSumPUnit.{0} n) (Equiv.optionEquivSumPUnit.{0} n)
      (embed_matrix_option a u B) =
      Matrix.fromBlocks B 0 (Matrix.of fun _ q => u q) (Matrix.of fun _ _ => a) := by
    ext (x | x) (y | y) <;> simp [embed_matrix_option]
  rw [this, Matrix.det_fromBlocks_zero₁₂, mul_comm]
  congr 1
  rw [Matrix.det_unique]
  rfl

private def char_poly_eval_at_matrix (M : ℕ) (c : derivation_rank_kernel_structure g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  theta_series_zero_linear_term M (Matrix.of x) c

private lemma differentiable_at_matrix_polynomial (field_ext_intro : theta_series_analyticity_gaussian_theta_transformations_3)
    (h_theta_transform_3 : theta_series_special_values_gaussian_theta_transformations_3) {M : ℕ} (c : derivation_rank_kernel_structure g M) {σ : Matrix (Fin g) (Fin g) ℂ}
    (hσ : σ ∈ positive_definite_imaginary_set g) : DifferentiableAt ℂ (char_poly_eval_at_matrix M c) (Matrix.of.symm σ) := by
  have h : char_poly_eval_at_matrix M c = fun x => generalized_theta_series_gaussian_theta_transformations M 1 (Matrix.of x) c := by
    funext x; exact (h_theta_transform_3 g M (Matrix.of x) c).1
  rw [h]
  exact ((field_ext_intro g M 1 c).2.2.1).differentiableAt (unitary_group_open hσ)

private lemma has_deriv_at_directional (σ E : Matrix (Fin g) (Fin g) ℂ) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (σ + t • E)) (Matrix.of.symm E) 0 := by
  have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm E)).const_add (Matrix.of.symm σ)
  rw [one_smul] at this
  exact this

private lemma has_deriv_at_matrix_polynomial_perturbation (field_ext_intro : theta_series_analyticity_gaussian_theta_transformations_3) (h_theta_transform_3 : theta_series_special_values_gaussian_theta_transformations_3)
    {M : ℕ} (c : derivation_rank_kernel_structure g M) {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ positive_definite_imaginary_set g)
    (E : Matrix (Fin g) (Fin g) ℂ) :
    HasDerivAt (fun t : ℂ => theta_series_zero_linear_term M (σ + t • E) c)
      (fderiv ℂ (char_poly_eval_at_matrix M c) (Matrix.of.symm σ) (Matrix.of.symm E)) 0 :=
  (differentiable_at_matrix_polynomial field_ext_intro h_theta_transform_3 c hσ).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (has_deriv_at_directional σ E) (by ext; simp)

private lemma eisenstein_series_derivative_formula (field_ext_intro : theta_series_analyticity_gaussian_theta_transformations_3) (h_theta_transform_3 : theta_series_special_values_gaussian_theta_transformations_3)
    {M : ℕ} (c : derivation_rank_kernel_structure g M) {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ positive_definite_imaginary_set g)
    (p : upper_triangle_indices g) : theta_derivative_in_modular_direction M σ c p =
      fderiv ℂ (char_poly_eval_at_matrix M c) (Matrix.of.symm σ) (Matrix.of.symm (symmetric_single_entry_matrix p)) /
        (2 * Real.pi * I) := by
  unfold theta_derivative_in_modular_direction
  rw [(has_deriv_at_matrix_polynomial_perturbation field_ext_intro h_theta_transform_3 c hσ _).deriv]

private lemma linear_map_symmetric_matrix_decomposition (F : (Fin g → Fin g → ℂ) →L[ℂ] ℂ) {Y : Matrix (Fin g) (Fin g) ℂ}
    (hY : Y.IsSymm) : F (Matrix.of.symm Y) =
      ∑ p, weighted_matrix_entry_gaussian_theta_transformations p Y * F (Matrix.of.symm (symmetric_single_entry_matrix p)) := by
  conv_lhs => rw [← sum_symm_basis_decomposition hY]
  have : Matrix.of.symm (∑ p, weighted_matrix_entry_gaussian_theta_transformations p Y • symmetric_single_entry_matrix p) =
      ∑ p, weighted_matrix_entry_gaussian_theta_transformations p Y • Matrix.of.symm (symmetric_single_entry_matrix p) := by
    ext i j; simp [Matrix.sum_apply, Finset.sum_apply]
  rw [this, map_sum]
  simp [map_smul]

theorem main_theorem_implication_chain_5_holds : main_theorem_implication_chain_5 := by
  intro h_analyticity_3 field_ext_intro h_theta_transform_3 nonvanishing_period g M hM2 omega1_relation
  obtain ⟨L, hL, result_3⟩ := h_analyticity_3 g M hM2 omega1_relation
  refine ⟨L, hL, fun C hC orbit_separation τ hτ => ?_⟩
  obtain ⟨hunit, h_well_defined, κ, hκ, hθ⟩ := result_3 C hC orbit_separation τ hτ
  refine ⟨hunit, h_well_defined, κ, hκ, hθ, fun f => ?_⟩
  have hCs : (C.map (Int.cast : ℤ → ℂ)).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.transpose_map, hC.eq]
  generalize h_divisibility_4 : C.map (Int.cast : ℤ → ℂ) = integral_valuation_lift at hCs hunit h_well_defined hκ hθ ⊢
  have h_det_ne_zero_6 : (integral_valuation_lift * τ + 1).det ≠ 0 := hunit.ne_zero
  have h_nonneg_expression : κ ≠ 0 := by
    rintro rfl; apply h_det_ne_zero_6; rw [← hκ]; ring
  obtain ⟨c₀, hc₀⟩ := nonvanishing_period g M hM2 omega1_relation τ hτ
  have h_unitary := unitary_of_special hτ
  have unitary_from_special := unitary_of_special h_well_defined
  have h_two_pi_i_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  let P : Matrix (Fin g) (Fin g) ℂ := ((integral_valuation_lift * τ + 1)⁻¹)ᵀ
  let fderiv_char_poly_fn := fun c => fderiv ℂ (char_poly_eval_at_matrix M c) (Matrix.of.symm (τ * (integral_valuation_lift * τ + 1)⁻¹))
  let char_poly_fderiv := fun c => fderiv ℂ (char_poly_eval_at_matrix M c) (Matrix.of.symm τ)
  have key : ∀ q : upper_triangle_indices g, ∃ k : ℂ, ∀ c : derivation_rank_kernel_structure g M,
      fderiv_char_poly_fn c (Matrix.of.symm (P * symmetric_single_entry_matrix q * Pᵀ)) =
        k * theta_series_zero_linear_term M τ c + κ * char_poly_fderiv c (Matrix.of.symm (symmetric_single_entry_matrix q)) := by
    intro q
    have hψ : ∀ c : derivation_rank_kernel_structure g M, HasDerivAt (fun t : ℂ => theta_series_zero_linear_term M
        ((τ + t • symmetric_single_entry_matrix q) * (integral_valuation_lift * (τ + t • symmetric_single_entry_matrix q) + 1)⁻¹) c)
        (fderiv_char_poly_fn c (Matrix.of.symm (P * symmetric_single_entry_matrix q * Pᵀ))) 0 := by
      intro c
      have h := has_deriv_at_tau_times_inverse (E := symmetric_single_entry_matrix q) hτ.1 hCs rfl h_det_ne_zero_6
      have hP : P * symmetric_single_entry_matrix q * Pᵀ =
          ((integral_valuation_lift * τ + 1)⁻¹)ᵀ * symmetric_single_entry_matrix q * (integral_valuation_lift * τ + 1)⁻¹ := by
        simp only [P, Matrix.transpose_transpose]
      rw [hP]
      exact (differentiable_at_matrix_polynomial field_ext_intro h_theta_transform_3 c unitary_from_special).hasFDerivAt.comp_hasDerivAt_of_eq 0
        h (by rw [zero_smul, add_zero]; rfl)
    have hl : ∀ c : derivation_rank_kernel_structure g M, HasDerivAt
        (fun t : ℂ => theta_series_zero_linear_term M (τ + t • symmetric_single_entry_matrix q) c)
        (char_poly_fderiv c (Matrix.of.symm (symmetric_single_entry_matrix q))) 0 :=
      fun c => has_deriv_at_matrix_polynomial_perturbation field_ext_intro h_theta_transform_3 c h_unitary _
    have hden : theta_series_zero_linear_term M (τ + (0 : ℂ) • symmetric_single_entry_matrix q) c₀ ≠ 0 := by simpa using hc₀
    have hr := (hψ c₀).div (hl c₀) hden
    refine ⟨(fderiv_char_poly_fn c₀ (Matrix.of.symm (P * symmetric_single_entry_matrix q * Pᵀ)) *
        theta_series_zero_linear_term M τ c₀ - theta_series_zero_linear_term M (τ * (integral_valuation_lift * τ + 1)⁻¹) c₀ *
        char_poly_fderiv c₀ (Matrix.of.symm (symmetric_single_entry_matrix q))) / theta_series_zero_linear_term M τ c₀ ^ 2, fun c => ?_⟩
    have aeval_homogeneous_scaling_independence_valuation : (fun t : ℂ => theta_series_zero_linear_term M
        ((τ + t • symmetric_single_entry_matrix q) * (integral_valuation_lift * (τ + t • symmetric_single_entry_matrix q) + 1)⁻¹) c) =ᶠ[𝓝 0]
        fun t => theta_series_zero_linear_term M
          ((τ + t • symmetric_single_entry_matrix q) * (integral_valuation_lift * (τ + t • symmetric_single_entry_matrix q) + 1)⁻¹) c₀ /
          theta_series_zero_linear_term M (τ + t • symmetric_single_entry_matrix q) c₀ *
          theta_series_zero_linear_term M (τ + t • symmetric_single_entry_matrix q) c := by
      filter_upwards [unitary_perturbation hτ (symm_basis_is_symm q),
        (hl c₀).continuousAt.eventually_ne hden] with t hS kernel_nonzero
      obtain ⟨-, -, h_main_result_4, -, h_obtained_13⟩ := result_3 C hC orbit_separation _ hS
      rw [h_divisibility_4] at h_obtained_13
      rw [h_obtained_13 c, h_obtained_13 c₀]
      field_simp
    have h2 := (hψ c).unique ((hr.mul (hl c)).congr_of_eventuallyEq aeval_homogeneous_scaling_independence_valuation)
    rw [h2]
    simp only [Pi.div_apply, zero_smul, add_zero]
    rw [hθ c₀, mul_div_assoc, div_self hc₀, mul_one]
  choose k hk using key
  have height_bound_bilinear : ∀ (c : derivation_rank_kernel_structure g M) (q : upper_triangle_indices g),
      ∑ p, theta_derivative_in_modular_direction M (τ * (integral_valuation_lift * τ + 1)⁻¹) c p * symm_square_rep P p q =
        theta_series_zero_linear_term M τ c * (k q / (2 * Real.pi * I)) + theta_derivative_in_modular_direction M τ c q * κ := by
    intro c q
    have e1 := linear_map_symmetric_matrix_decomposition (fderiv_char_poly_fn c) (conjugate_symm_is_symm P (symm_basis_is_symm q))
    have h := hk q c
    rw [e1] at h
    simp only [eisenstein_series_derivative_formula field_ext_intro h_theta_transform_3 c unitary_from_special, eisenstein_series_derivative_formula field_ext_intro h_theta_transform_3 c h_unitary,
      symm_square_rep, Matrix.of_apply]
    have hs : ∑ p, fderiv ℂ (char_poly_eval_at_matrix M c) (Matrix.of.symm (τ * (integral_valuation_lift * τ + 1)⁻¹))
        (Matrix.of.symm (symmetric_single_entry_matrix p)) / (2 * Real.pi * I) *
          weighted_matrix_entry_gaussian_theta_transformations p (P * symmetric_single_entry_matrix q * Pᵀ) =
        (∑ p, weighted_matrix_entry_gaussian_theta_transformations p (P * symmetric_single_entry_matrix q * Pᵀ) *
          fderiv_char_poly_fn c (Matrix.of.symm (symmetric_single_entry_matrix p))) / (2 * Real.pi * I) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by simp only [fderiv_char_poly_fn]; ring
    rw [hs, h]
    simp only [char_poly_fderiv]
    ring
  let J : Matrix (Fin g) (Fin g) ℂ → Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ :=
    fun σ => Matrix.of fun s t => t.elim (theta_series_zero_linear_term M σ (f s)) fun p =>
      theta_derivative_in_modular_direction M σ (f s) p
  have left_kernel_of_one_minus_eps : J (τ * (integral_valuation_lift * τ + 1)⁻¹) * embed_matrix_option 1 (fun _ => 0) (symm_square_rep P) =
      J τ * embed_matrix_option κ (fun q => k q / (2 * Real.pi * I)) (diagonal fun _ => κ) := by
    ext s (_ | q)
    · simp [J, embed_matrix_option, Matrix.mul_apply, Fintype.sum_option, hθ, mul_comm]
    · simp only [J, embed_matrix_option, Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply,
        Option.elim_none, Option.elim_some, mul_zero, zero_add, Matrix.diagonal_apply]
      rw [height_bound_bilinear (f s) q]
      simp
  have det_bound_divisibility := congr_arg Matrix.det left_kernel_of_one_minus_eps
  rw [det_mul, det_mul, det_embed_matrix_option, det_embed_matrix_option, symm_square_rep_det, det_diagonal,
    Finset.prod_const, Finset.card_univ, card_symm_pairs] at det_bound_divisibility
  have hP : P.det = (integral_valuation_lift * τ + 1).det⁻¹ := by
    simp only [P, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hP, ← hκ, one_mul] at det_bound_divisibility
  have hW : extended_frame_determinant M (τ * (integral_valuation_lift * τ + 1)⁻¹) f =
      extended_frame_determinant M τ f * (κ * κ ^ (g * (g + 1) / 2)) * (κ ^ 2) ^ (g + 1) := by
    have : extended_frame_determinant M (τ * (integral_valuation_lift * τ + 1)⁻¹) f = (J (τ * (integral_valuation_lift * τ + 1)⁻¹)).det := rfl
    rw [this, show extended_frame_determinant M τ f = (J τ).det from rfl]
    rw [← det_bound_divisibility, mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero 2 h_nonneg_expression), one_pow, mul_one]
  rw [hW, dimension_formula_g]
  ring

end bounded_height_framework_2.gaussian_theta_transformations
