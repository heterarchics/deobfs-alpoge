module
public import Proofs.gaussian_theta_transformations_13
public import Proofs.gaussian_theta_summability_5

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private def rational_shift_by_fraction (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : Fin g → ℚ :=
  fun j => (n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M

private def additive_character (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ j, rational_shift_by_fraction c n j * ((c.2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

private def shifted_theta_term (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (x : derivation_index_type g M)
    (n : Fin g → ℤ) : ℂ :=
  ((Sum.elim (fun _ => (1 : ℚ))
      (fun p : derivation_rank_kernel_structure g M × Fin g => rational_shift_by_fraction (index_to_coefficient x) n p.2) x : ℚ) :
      ℂ) *
    additive_character (index_to_coefficient x) n *
    archimedean_factor (Matrix.of fun j k =>
        rational_shift_by_fraction (index_to_coefficient x) n j * rational_shift_by_fraction (index_to_coefficient x) n k)
      (if index_is_derivative_flag x then rational_shift_by_fraction (index_to_coefficient x) n else 0) τ z

private theorem gaussian_product_merge {ι : Type} (t : Finset ι)
    (A : ι → Matrix (Fin g) (Fin g) ℚ) (v : ι → Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    ∏ s ∈ t, archimedean_factor (A s) (v s) τ z =
      archimedean_factor (∑ s ∈ t, A s) (∑ s ∈ t, v s) τ z := by
  simp only [archimedean_factor, ← Complex.exp_sum]
  congr 1
  simp only [Matrix.sum_apply, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

private theorem theta_product_expansion_gaussian_theta_transformations (m : derivation_index_type g M →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) :
    ∏ s, shifted_theta_term τ z s.1 (n s) =
      (product_over_components n : ℂ) * exponential_phase_factor n *
        archimedean_factor (sum_outer_product_matrix n) (filtered_vector_sum n) τ z := by
  simp only [shifted_theta_term, Finset.prod_mul_distrib]
  rw [gaussian_product_merge]
  congr 2
  · rw [product_over_components, Rat.cast_prod]
    rfl
  · simp only [exponential_phase_factor, additive_character, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    push_cast
    rfl

private theorem eval_monomial_gaussian_theta_transformations (x : derivation_index_type g M → ℂ) (m : derivation_index_type g M →₀ ℕ) :
    eval x (monomial m 1) = ∏ s : indexed_finite_type_gaussian_theta_transformations m, x s.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  simp [Finset.prod_const]

private theorem has_sum_product_of_summable {X : Type} (k : ℕ) :
    ∀ (f : Fin k → X → ℂ) (a : Fin k → ℂ), (∀ i, Summable fun x => ‖f i x‖) →
      (∀ i, HasSum (f i) (a i)) →
      Summable (fun n : Fin k → X => ‖∏ i, f i (n i)‖) ∧
        HasSum (fun n : Fin k → X => ∏ i, f i (n i)) (∏ i, a i) := by
  induction k with
  | zero =>
    intro f a _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    intro f a hs ha
    obtain ⟨hs', ha'⟩ := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i => hs i.succ) (fun i => ha i.succ)
    set G : (Fin k → X) → ℂ := fun n => ∏ i, f i.succ (n i) with hG
    have he : ∀ p : X × (Fin k → X),
        ∏ i, f i (Fin.consEquiv (fun _ => X) p i) = f 0 p.1 * G p.2 := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    have hsn : Summable fun p : X × (Fin k → X) => ‖f 0 p.1 * G p.2‖ := (hs 0).mul_norm hs'
    have hm : HasSum (fun p : X × (Fin k → X) => f 0 p.1 * G p.2)
        (a 0 * ∏ i : Fin k, a i.succ) := by
      rw [← (ha 0).tsum_eq, ← ha'.tsum_eq, tsum_mul_tsum_of_summable_norm (hs 0) hs']
      exact hsn.of_norm.hasSum
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv fun _ => X).summable_iff]
      exact hsn.congr fun p => by simp only [Function.comp_apply, he]
    · rw [← (Fin.consEquiv fun _ => X).hasSum_iff, Fin.prod_univ_succ]
      exact hm.congr_fun fun p => by simp only [Function.comp_apply, he]

private theorem product_of_has_sum_fintype {ι X : Type} [Fintype ι] (f : ι → X → ℂ) (a : ι → ℂ)
    (hs : ∀ i, Summable fun x => ‖f i x‖) (ha : ∀ i, HasSum (f i) (a i)) :
    Summable (fun n : ι → X => ‖∏ i, f i (n i)‖) ∧
      HasSum (fun n : ι → X => ∏ i, f i (n i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  obtain ⟨hs', ha'⟩ := has_sum_product_of_summable (Fintype.card ι) (fun j => f (e.symm j))
    (fun j => a (e.symm j)) (fun j => hs _) (fun j => ha _)
  let φ : (Fin (Fintype.card ι) → X) ≃ (ι → X) := (e.arrowCongr (Equiv.refl X)).symm
  have hφ : ∀ p, ∏ i, f i (φ p i) = ∏ j, f (e.symm j) (p j) := by
    intro p
    exact Fintype.prod_equiv e _ _ fun i => by simp [φ, Equiv.arrowCongr]
  refine ⟨?_, ?_⟩
  · rw [← φ.summable_iff]
    exact hs'.congr fun p => by simp only [Function.comp_apply, hφ]
  · rw [← φ.hasSum_iff, ← Fintype.prod_equiv e.symm (fun j => a (e.symm j)) a fun _ => rfl]
    exact ha'.congr_fun fun p => by simp only [Function.comp_apply, hφ]

private theorem reindex_has_sum {X Y : Type} (F c : X → ℂ) (E : Y → ℂ) (fr : X → Y)
    (hF : ∀ x, F x = c x * E (fr x)) (hs : Summable fun x => ‖F x‖) {a : ℂ} (ha : HasSum F a) :
    Summable (fun y => ‖(∑' x : {x // fr x = y}, c x) * E y‖) ∧
      HasSum (fun y => (∑' x : {x // fr x = y}, c x) * E y) a := by
  let e := Equiv.sigmaFiberEquiv fr
  have last_component_3 : ∀ y, (∑' x : {x // fr x = y}, c x) * E y = ∑' x : {x // fr x = y}, F x := by
    intro y
    rw [← tsum_mul_right]
    exact tsum_congr fun x => by rw [hF, x.2]
  have hsF : Summable fun p => F (e p) := e.summable_iff.mpr hs.of_norm
  have hsN : Summable fun p => ‖F (e p)‖ := e.summable_iff.mpr hs
  refine ⟨?_, ?_⟩
  · have hN := (e.hasSum_iff.mpr hs.hasSum).sigma fun y => (hsN.sigma_factor y).hasSum
    refine hN.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    rw [last_component_3]
    exact norm_tsum_le_tsum_norm (hsN.sigma_factor y)
  · have hA := (e.hasSum_iff.mpr ha).sigma fun y => (hsF.sigma_factor y).hasSum
    refine hA.congr_fun fun y => ?_
    rw [last_component_3]
    rfl

private def coeff_to_real_normalized (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private def gaussian_shifted_exponential (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : derivation_rank_kernel_structure g M)
    (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  Complex.exp (Real.pi * Complex.I * dotProduct u (Matrix.mulVec τ u) +
    2 * Real.pi * Complex.I * dotProduct u fun j => w j + ((c.2 j : ℕ) : ℂ) / M)

private theorem rank_one_gaussian_identity (q : Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) :
    archimedean_factor (Matrix.of fun j k => q j * q k) q τ w =
      theta_function_kernel τ w (fun j => (q j : ℝ)) := by
  simp only [archimedean_factor, theta_function_kernel, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Complex.ofReal_ratCast, Rat.cast_mul]
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem gaussian_zero_vector_swap (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    archimedean_factor A 0 τ z = archimedean_factor A v τ 0 := by
  simp [archimedean_factor]

private theorem root_unity_gaussian_product (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    additive_character c n * archimedean_factor (Matrix.of fun j k => rational_shift_by_fraction c n j * rational_shift_by_fraction c n k)
      (rational_shift_by_fraction c n) τ w = gaussian_shifted_exponential τ w c n := by
  simp only [additive_character, archimedean_factor, gaussian_shifted_exponential, ← Complex.exp_add, dotProduct,
    Matrix.mulVec, Matrix.of_apply]
  congr 1
  push_cast [rational_shift_by_fraction]
  have h1 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) *
      ∑ y, τ x y * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) =
      ∑ x, ∑ y, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) *
        τ x y :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * (w x + ((c.2 x : ℕ) : ℂ) / M) =
      ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((c.2 x : ℕ) : ℂ) / M +
        ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * w x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  ring

private theorem root_of_unity_norm (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ‖additive_character c n‖ = 1 := by
  rw [additive_character, Complex.norm_exp]
  simp

private theorem gaussian_norm_identity (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    ‖gaussian_shifted_exponential τ w c n‖ = ‖theta_function_kernel τ w (coeff_to_real_normalized c n)‖ := by
  rw [← root_unity_gaussian_product, norm_mul, root_of_unity_norm, one_mul, rank_one_gaussian_identity]
  congr 3
  funext j
  simp [rational_shift_by_fraction, coeff_to_real_normalized]

private theorem gaussian_summability_gaussian_theta_transformations_2 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (s : Multiset (Fin g)) (w : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) :
    Summable fun n => ‖multiset_product_of_reals s (coeff_to_real_normalized c n) * gaussian_shifted_exponential τ w c n‖ := by
  refine (summable_product_norm_unit_shift s hτ (fun j => ((c.1 j : ℕ) : ℝ) / M) w).congr fun n => ?_
  rw [norm_mul, norm_mul, gaussian_norm_identity]
  rfl

section

open Matrix Real

private def dot_product_clm (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma dot_product_clm_apply_gaussian_summability_theta_differentiability (u v : Fin g → ℂ) : dot_product_clm u v = u ⬝ᵥ v := by
  simp [dot_product_clm, dotProduct]

private lemma dot_product_clm_norm_bound (u : Fin g → ℂ) : ‖dot_product_clm u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [dot_product_clm_apply_gaussian_summability_theta_differentiability, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def gauss_exponential (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma gauss_exponential_real_part (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma gauss_exponential_norm_bound (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖gauss_exponential τ u b z‖ ≤
      Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) := by
  rw [gauss_exponential, Complex.norm_exp, gauss_exponential_real_part]
  refine Real.exp_le_exp.mpr ?_
  have log_height_bound_2 : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => log_height_bound_2 j
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  nlinarith [pi_pos]

private lemma gauss_exponential_has_fderiv (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (gauss_exponential τ u b)
      (gauss_exponential τ u b z • ((2 * π * Complex.I) • dot_product_clm fun j => (u j : ℂ))) z := by
  have he : gauss_exponential τ u b = fun x => Complex.exp ((π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
        fun j => (b j : ℂ))) + ((2 * π * Complex.I) • dot_product_clm fun j => (u j : ℂ)) x) := by
    funext x
    simp only [gauss_exponential, _root_.smul_apply, dot_product_clm_apply_gaussian_summability_theta_differentiability, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * Complex.I) • dot_product_clm fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma abs_uj_le_exp_sum_abs (u : Fin g → ℝ) (j : Fin g) : |u j| ≤ Real.exp (∑ k, |u k|) := by
  have := Finset.single_le_sum (f := fun k => |u k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [Real.add_one_le_exp (∑ k, |u k|)]

private lemma gaussian_integral_norm_bound (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖gauss_exponential τ u b z • ((2 * π * Complex.I) • dot_product_clm fun j => (u j : ℂ))‖ ≤
      2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
  have hT := gauss_exponential_norm_bound τ hq u b z hz
  have hL : ‖dot_product_clm fun j => (u j : ℂ)‖ ≤ Real.exp (∑ j, |u j|) := by
    refine (dot_product_clm_norm_bound _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖gauss_exponential τ u b z‖ * (2 * π * ‖dot_product_clm fun j => (u j : ℂ)‖)
      ≤ Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) *
          (2 * π * Real.exp (∑ j, |u j|)) := by
        gcongr
    _ = 2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

private theorem theta_series_term_summable_and_has_sum {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) (j : Fin g) :
    Summable (fun n : Fin g → ℤ => ‖((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M))‖) ∧
      HasSum (fun n : Fin g → ℤ => ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M)))
        (derivative_component M τ z c j) := by
  obtain ⟨lam, is_homogeneous_5, hq⟩ := symmetric_positive_definite_complex_matrix.imaginary_part_positive_definite hτ
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have log_height_bound_2 : ∀ n w, Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => w j + ((c.2 j : ℕ) : ℂ) / M)) = gauss_exponential τ (idx n) shift w := by
    intro n w
    simp only [gauss_exponential, idx, shift]
    push_cast
    rfl
  have h_inv_weight_sq : ∀ n : Fin g → ℤ, ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (idx n j : ℂ) := by
    intro n
    simp only [idx]
    push_cast
    rfl
  simp only [log_height_bound_2, h_inv_weight_sq]
  have hθ : (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) =
      fun w => ∑' n, gauss_exponential τ (idx n) shift w := by
    funext w
    rw [theta_series_with_shift_gaussian_theta_transformations_3]
    exact tsum_congr fun n => log_height_bound_2 n w
  obtain ⟨R, r_def⟩ : ∃ R : ℝ, R = ‖z‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [r_def]; positivity
  have H_product_rule : Summable fun n : Fin g → ℤ =>
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    refine (summable_shifted_gaussian_product 0 (mul_pos pi_pos is_homogeneous_5) one_ne_zero (2 * π * R + 1)
      fun j => ((c.1 j : ℕ) : ℝ) / M).congr fun n => ?_
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, idx]
    congr 3 <;> exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hball : ∀ x ∈ Metric.ball z 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := Complex.abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z‖ + ‖x - z‖ := norm_le_norm_add_norm_sub' x z
      _ ≤ R := by rw [r_def]; linarith
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have hnorm : ∀ n, ‖gauss_exponential τ (idx n) shift z‖ ≤
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    intro n
    refine (gauss_exponential_norm_bound τ hq (idx n) shift z (hball z hz)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ ∑ j, |idx n j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    nlinarith
  have rational_in_zmultiples_implies_zero : Summable fun n => gauss_exponential τ (idx n) shift z :=
    (H_product_rule.of_nonneg_of_le (fun n => norm_nonneg _) hnorm).of_norm
  have hD := hasFDerivAt_tsum_of_isPreconnected (H_product_rule.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z 1).isPreconnected
    (fun n x _ => gauss_exponential_has_fderiv τ (idx n) shift x)
    (fun n x hx => gaussian_integral_norm_bound τ hq _ _ x (hball x hx)) hz rational_in_zmultiples_implies_zero hz
  have h_pow : Summable fun n =>
      gauss_exponential τ (idx n) shift z •
        ((2 * π * Complex.I) • dot_product_clm fun j => (idx n j : ℂ)) :=
    Summable.of_norm_bounded (H_product_rule.mul_left (2 * π))
      fun n => gaussian_integral_norm_bound τ hq _ _ z (hball z hz)
  have hA := (h_pow.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1))).div_const
    (2 * π * Complex.I)
  have h_two_pi_i_ne_zero_2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  refine ⟨?_, ?_⟩
  · refine (H_product_rule.mul_left 1).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc |idx n j| * ‖gauss_exponential τ (idx n) shift z‖
        ≤ Real.exp (∑ k, |idx n k|) *
          Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + 2 * π * R * ∑ j, |idx n j|) :=
          mul_le_mul (abs_uj_le_exp_sum_abs _ j) (gauss_exponential_norm_bound τ hq _ _ z (hball z hz))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
          rw [← Real.exp_add]
          ring_nf
  · rw [derivative_component, hθ, hD.fderiv]
    refine hA.congr_fun fun n => ?_
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul,
      dot_product_clm_apply_gaussian_summability_theta_differentiability, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp

end

private theorem theta_full_series_summable {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (z : Fin g → ℂ)
    (x : derivation_index_type g M) :
    Summable (fun n => ‖shifted_theta_term τ z x n‖) ∧ HasSum (shifted_theta_term τ z x) (evaluation_map_gaussian_theta_transformations_3 M τ z x) := by
  rcases x with (c | c) | ⟨c, j⟩
  · have ht : ∀ n, shifted_theta_term τ z (Sum.inl (Sum.inl c)) n = gaussian_shifted_exponential τ 0 c n := by
      intro n
      simp only [shifted_theta_term, index_is_derivative_flag, index_to_coefficient, Sum.elim_inl, id_eq,
        Rat.cast_one, one_mul, Bool.false_eq_true, ite_false]
      rw [gaussian_zero_vector_swap _ (rational_shift_by_fraction c n), root_unity_gaussian_product]
    have hs : Summable fun n => ‖gaussian_shifted_exponential τ 0 c n‖ := by
      simpa [multiset_product_of_reals] using gaussian_summability_gaussian_theta_transformations_2 hτ 0 0 c
    have ratio_le_sum_cross : evaluation_map_gaussian_theta_transformations_3 M τ z (Sum.inl (Sum.inl c)) = ∑' n, gaussian_shifted_exponential τ 0 c n := rfl
    rw [ratio_le_sum_cross, show shifted_theta_term τ z (Sum.inl (Sum.inl c)) = gaussian_shifted_exponential τ 0 c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, shifted_theta_term τ z (Sum.inl (Sum.inr c)) n = gaussian_shifted_exponential τ z c n := by
      intro n
      simp only [shifted_theta_term, index_is_derivative_flag, index_to_coefficient, Sum.elim_inl, Sum.elim_inr,
        id_eq, Rat.cast_one, one_mul, ite_true]
      rw [root_unity_gaussian_product]
    have hs : Summable fun n => ‖gaussian_shifted_exponential τ z c n‖ := by
      simpa [multiset_product_of_reals] using gaussian_summability_gaussian_theta_transformations_2 hτ 0 z c
    have ratio_le_sum_cross : evaluation_map_gaussian_theta_transformations_3 M τ z (Sum.inl (Sum.inr c)) = ∑' n, gaussian_shifted_exponential τ z c n := rfl
    rw [ratio_le_sum_cross, show shifted_theta_term τ z (Sum.inl (Sum.inr c)) = gaussian_shifted_exponential τ z c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, shifted_theta_term τ z (Sum.inr (c, j)) n =
        ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) * gaussian_shifted_exponential τ z c n := by
      intro n
      simp only [shifted_theta_term, index_is_derivative_flag, index_to_coefficient, Sum.elim_inr, ite_true]
      rw [mul_assoc, root_unity_gaussian_product]
      congr 1
      push_cast [rational_shift_by_fraction]
      rfl
    obtain ⟨h1, h2⟩ := theta_series_term_summable_and_has_sum hτ z c j
    show _ ∧ HasSum _ (derivative_component M τ z c j)
    refine ⟨h1.congr fun n => ?_, h2.congr_fun fun n => ?_⟩
    · rw [ht]
      rfl
    · rw [ht]
      rfl

private theorem theta_monomial_expansion_summable {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (z : Fin g → ℂ)
    (m : derivation_index_type g M →₀ ℕ) :
    Summable (fun n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ =>
        ‖(product_over_components n : ℂ) * exponential_phase_factor n *
          archimedean_factor (sum_outer_product_matrix n) (filtered_vector_sum n) τ z‖) ∧
      HasSum (fun n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ =>
          (product_over_components n : ℂ) * exponential_phase_factor n *
            archimedean_factor (sum_outer_product_matrix n) (filtered_vector_sum n) τ z)
        (eval (evaluation_map_gaussian_theta_transformations_3 M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := product_of_has_sum_fintype (fun s : indexed_finite_type_gaussian_theta_transformations m => shifted_theta_term τ z s.1)
    (fun s => evaluation_map_gaussian_theta_transformations_3 M τ z s.1) (fun s => (theta_full_series_summable hτ z s.1).1)
    (fun s => (theta_full_series_summable hτ z s.1).2)
  rw [eval_monomial_gaussian_theta_transformations]
  simp only [theta_product_expansion_gaussian_theta_transformations] at hs ha
  exact ⟨hs, ha⟩

private theorem theta_rational_matrix_expansion_summable {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (z : Fin g → ℂ)
    (m : derivation_index_type g M →₀ ℕ) :
    Summable (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖constrained_tsum_complex m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z‖) ∧
      HasSum (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          constrained_tsum_complex m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z)
        (eval (evaluation_map_gaussian_theta_transformations_3 M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := theta_monomial_expansion_summable hτ z m
  have hc : ∀ galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ), constrained_tsum_complex m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 =
      ∑' n : {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ // (sum_outer_product_matrix n, filtered_vector_sum n) = galois_representation_structure_sigma_decomposition_and_lattice},
        (product_over_components n.1 : ℂ) * exponential_phase_factor n.1 := by
    intro galois_representation_structure_sigma_decomposition_and_lattice
    rw [constrained_tsum_complex]
    exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun n => by
      rw [Prod.ext_iff]) (fun n => (product_over_components n.1 : ℂ) * exponential_phase_factor n.1)).symm
  have key := reindex_has_sum
    (fun n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ => (product_over_components n : ℂ) * exponential_phase_factor n *
      archimedean_factor (sum_outer_product_matrix n) (filtered_vector_sum n) τ z)
    (fun n => (product_over_components n : ℂ) * exponential_phase_factor n)
    (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) => archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z)
    (fun n => (sum_outer_product_matrix n, filtered_vector_sum n)) (fun _ => rfl) hs ha
  simp only [hc]
  exact key

theorem theta_main_result : summability_and_hassum_property g M := by
  intro _ Q τ z hτ
  have hQ : ∀ galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      polynomial_evaluation_via_tsum Q galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z =
        ∑ m ∈ Q.support, Q.coeff m *
          (constrained_tsum_complex m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z) := by
    intro galois_representation_structure_sigma_decomposition_and_lattice
    simp only [polynomial_evaluation_via_tsum, Finset.sum_mul, mul_assoc]
  have ratio_le_sum_cross : eval (evaluation_map_gaussian_theta_transformations_3 M τ z) Q =
      ∑ m ∈ Q.support, Q.coeff m * eval (evaluation_map_gaussian_theta_transformations_3 M τ z) (monomial m 1) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum, eval_monomial, one_mul]
  simp only [hQ, ratio_le_sum_cross]
  refine ⟨?_, hasSum_sum fun m _ => (theta_rational_matrix_expansion_summable hτ z m).2.mul_left _⟩
  refine (summable_sum (s := Q.support)
    fun m _ => ((theta_rational_matrix_expansion_summable hτ z m).1.mul_left ‖Q.coeff m‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun galois_representation_structure_sigma_decomposition_and_lattice => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end bounded_height_framework_2.gaussian_theta_transformations
