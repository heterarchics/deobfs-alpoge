module
public import Proofs.symplectic_theta_conjecture
public import Proofs.gauss_summability_theta

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Complex Matrix Real Filter Topology MeasureTheory

variable {g : ℕ}

private lemma summable_product_over_finite_index_gaussian_summability_theta_differentiability :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have h_prod_bound := summable_product_over_finite_index_gaussian_summability_theta_differentiability g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) h_prod_bound (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]
private lemma posdef_lower_bound_exists (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, exists_orthogonal_nilpotent_element⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := exists_orthogonal_nilpotent_element hxS
  have homogeneous_scaling_identity : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := homogeneous_scaling_identity.symm

private def int_to_complex_embedding_gaussian_theta_transformations_3 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private lemma int_to_complex_additive (m n : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_3 (m + n) = int_to_complex_embedding_gaussian_theta_transformations_3 m + int_to_complex_embedding_gaussian_theta_transformations_3 n := by
  funext j
  simp [int_to_complex_embedding_gaussian_theta_transformations_3]

private lemma int_to_complex_subtractive (m n : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_3 (m - n) = int_to_complex_embedding_gaussian_theta_transformations_3 m - int_to_complex_embedding_gaussian_theta_transformations_3 n := by
  funext j
  simp [int_to_complex_embedding_gaussian_theta_transformations_3]

private lemma int_to_complex_zero : int_to_complex_embedding_gaussian_theta_transformations_3 (0 : Fin g → ℤ) = 0 := by
  funext j
  simp [int_to_complex_embedding_gaussian_theta_transformations_3]

private def binary_to_half_complex (b : Fin g → Fin 2) : Fin g → ℂ := fun j => ((b j : ℕ) : ℂ) / 2

private lemma binary_to_half_complex_zero : binary_to_half_complex (0 : Fin g → Fin 2) = 0 := by
  funext j
  simp [binary_to_half_complex]

private def theta_exponential_factor (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  cexp (π * I * (int_to_complex_embedding_gaussian_theta_transformations_3 n ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_3 n) + 2 * π * I * (int_to_complex_embedding_gaussian_theta_transformations_3 n ⬝ᵥ w))

private def theta_series_gaussian_theta_transformations_3 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) : ℂ :=
  ∑' n, theta_exponential_factor τ w n

private lemma theta_shifted_by_binary (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : Fin g → Fin 2) : theta_series_with_shift_gaussian_theta_transformations_3 2 τ z (0, b) = theta_series_gaussian_theta_transformations_3 τ (z + binary_to_half_complex b) := by
  simp only [theta_series_with_shift_gaussian_theta_transformations_3, theta_series_gaussian_theta_transformations_3, theta_exponential_factor]
  refine tsum_congr fun n => ?_
  simp [int_to_complex_embedding_gaussian_theta_transformations_3, binary_to_half_complex, dotProduct, mul_add, Finset.sum_add_distrib]
  rfl

private lemma norm_gaussian_kernel_formula (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (n : Fin g → ℤ) :
    ‖theta_exponential_factor τ w n‖ = Real.exp (-π * ((fun j => (n j : ℝ)) ⬝ᵥ τ.map Complex.im *ᵥ
      fun j => (n j : ℝ)) - 2 * π * ∑ j, (n j : ℝ) * (w j).im) := by
  rw [theta_exponential_factor, Complex.norm_exp]
  congr 1
  simp [int_to_complex_embedding_gaussian_theta_transformations_3, dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma theta_term_summable_gaussian_theta_transformations {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) (w : Fin g → ℂ) :
    Summable fun n => ‖theta_exponential_factor τ w n‖ := by
  obtain ⟨lam, is_homogeneous_2, hq⟩ := posdef_lower_bound_exists _ hτ
  have house_one_le_one_house_function_and_theta_polynomials : ∀ j, Summable fun k : ℤ =>
      Real.exp (-π * (k : ℝ) ^ 2 * lam - 2 * π * (k : ℝ) * (w j).im) := by
    intro j
    have h := ((summable_jacobiTheta₂_term_iff (I * (w j).im) (I * lam)).mpr
      (by simpa using is_homogeneous_2)).norm
    refine h.congr fun k => ?_
    rw [norm_jacobiTheta₂_term]
    simp
  refine (summable_product_over_finite_index_gaussian_summability_theta_differentiability g _ (fun _ _ => (Real.exp_pos _).le) house_one_le_one_house_function_and_theta_polynomials).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_gaussian_kernel_formula, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_left (hq fun j => (n j : ℝ)) pi_pos.le
  have e1 : ∑ j, -π * ((n j : ℤ) : ℝ) ^ 2 * lam = -π * lam * ∑ j, ((n j : ℤ) : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, 2 * π * ((n j : ℤ) : ℝ) * (w j).im =
      2 * π * ∑ j, ((n j : ℤ) : ℝ) * (w j).im := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_sub_distrib, e1, e2]
  nlinarith

private lemma multiplicativity_in_degree (τ : Matrix (Fin g) (Fin g) ℂ) (w v : Fin g → ℂ) (n : Fin g → ℤ) :
    theta_exponential_factor τ (w + v) n = theta_exponential_factor τ w n * cexp (2 * π * I * (int_to_complex_embedding_gaussian_theta_transformations_3 n ⬝ᵥ v)) := by
  rw [theta_exponential_factor, theta_exponential_factor, ← Complex.exp_add, dotProduct_add]
  congr 1
  ring

private lemma geometric_sum_roots_of_unity_gaussian_theta_transformations_4 (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ t : Fin N, cexp (2 * π * I * (m * ((t : ℕ) : ℂ) / N)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have house_one_le_one_house_function_and_theta_polynomials : ∀ t : Fin N,
        cexp (2 * π * I * ((N : ℂ) * (k : ℂ) * ((t : ℕ) : ℂ) / N)) = 1 := by
      intro t
      rw [Complex.exp_eq_one_iff]
      exact ⟨k * t, by push_cast; field_simp⟩
    simp [house_one_le_one_house_function_and_theta_polynomials]
  · set ζ := cexp (2 * π * I * (m / N)) with h_zeta_def
    have house_pow_le_pow_house : ∀ t : ℕ, cexp (2 * π * I * (m * (t : ℂ) / N)) = ζ ^ t := by
      intro t
      rw [h_zeta_def, ← Complex.exp_nat_mul]
      congr 1
      ring
    have hζ : ζ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h3 : (m : ℂ) / N = k :=
        mul_right_cancel₀ Complex.two_pi_I_ne_zero (by rw [← hk]; ring)
      rw [div_eq_iff hN'] at h3
      exact h ⟨k, by exact_mod_cast h3.trans (mul_comm _ _)⟩
    have h_zeta_pow : ζ ^ N = 1 := by
      rw [h_zeta_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨m, by field_simp⟩
    simp only [house_pow_le_pow_house]
    rw [Fin.sum_univ_eq_sum_range (fun t => ζ ^ t) N, geom_sum_eq hζ, h_zeta_pow]
    simp

private lemma multidimensional_geometric_sum (N : ℕ) (hN : 0 < N) (s : Fin g → ℤ) :
    ∑ r : Fin g → Fin N, cexp (2 * π * I * (int_to_complex_embedding_gaussian_theta_transformations_3 s ⬝ᵥ fun j => ((r j : ℕ) : ℂ) / N)) =
      ∏ j, if (N : ℤ) ∣ s j then (N : ℂ) else 0 := by
  rw [Finset.prod_congr rfl fun j _ => (geometric_sum_roots_of_unity_gaussian_theta_transformations_4 N hN (s j)).symm, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Complex.exp_sum]
  congr 1
  simp only [int_to_complex_embedding_gaussian_theta_transformations_3, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def parity_product (s : Fin g → ℤ) : ℂ := ∏ j, if (2 : ℤ) ∣ s j then (2 : ℂ) else 0

private lemma binary_sum_equals_parity_product (s : Fin g → ℤ) :
    ∑ b : Fin g → Fin 2, cexp (2 * π * I * (int_to_complex_embedding_gaussian_theta_transformations_3 s ⬝ᵥ binary_to_half_complex b)) = parity_product s := by
  have h := multidimensional_geometric_sum 2 two_pos s
  simp only [Nat.cast_ofNat] at h
  exact h

private lemma parity_product_all_even {s : Fin g → ℤ} (hs : ∀ j, (2 : ℤ) ∣ s j) :
    parity_product s = 2 ^ g := by
  simp [parity_product, hs]

private def sum_diff_transform (q : (Fin g → ℤ) × (Fin g → ℤ)) : (Fin g → ℤ) × (Fin g → ℤ) :=
  (q.1 + q.2, q.1 - q.2)

private lemma sum_diff_transform_injective : Function.Injective (sum_diff_transform (g := g)) := by
  intro q q' h
  simp only [sum_diff_transform, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
  · have a := congrFun h1 j
    have b := congrFun h2 j
    simp only [Pi.add_apply, Pi.sub_apply] at a b
    omega

private lemma theta_product_identity_gaussian_theta_transformations (τ : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℂ)
    (k l : Fin g → ℤ) :
    theta_exponential_factor τ x (k + l) * theta_exponential_factor τ y (k - l) =
      theta_exponential_factor ((2 : ℂ) • τ) (x + y) k * theta_exponential_factor ((2 : ℂ) • τ) (x - y) l := by
  simp only [theta_exponential_factor, int_to_complex_additive, int_to_complex_subtractive, ← Complex.exp_add]
  congr 1
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, mulVec_add,
    mulVec_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma scaled_matrix_imag_posdef {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : (τ.map Complex.im).PosDef) :
    (((2 : ℂ) • τ).map Complex.im).PosDef := by
  have e : ((2 : ℂ) • τ).map Complex.im = (2 : ℝ) • τ.map Complex.im := by
    ext i j
    simp
  rw [e]
  exact hτ.smul two_pos

private lemma theta_sum_identity {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) (x y : Fin g → ℂ) :
    ∑ b : Fin g → Fin 2, theta_series_with_shift_gaussian_theta_transformations_3 2 τ x (0, b) * theta_series_with_shift_gaussian_theta_transformations_3 2 τ y (0, b) =
      2 ^ g * (theta_series_gaussian_theta_transformations_3 ((2 : ℂ) • τ) (x + y) * theta_series_gaussian_theta_transformations_3 ((2 : ℂ) • τ) (x - y)) := by
  have hτ2 := scaled_matrix_imag_posdef hτ
  have hL : ∑ b : Fin g → Fin 2, theta_series_with_shift_gaussian_theta_transformations_3 2 τ x (0, b) * theta_series_with_shift_gaussian_theta_transformations_3 2 τ y (0, b) =
      ∑' p : (Fin g → ℤ) × (Fin g → ℤ),
        theta_exponential_factor τ x p.1 * theta_exponential_factor τ y p.2 * parity_product (p.1 + p.2) := by
    simp only [theta_shifted_by_binary, theta_series_gaussian_theta_transformations_3]
    refine (Finset.sum_congr rfl fun b _ => tsum_mul_tsum_of_summable_norm
      (theta_term_summable_gaussian_theta_transformations hτ (x + binary_to_half_complex b))
      (theta_term_summable_gaussian_theta_transformations hτ (y + binary_to_half_complex b))).trans ?_
    rw [← Summable.tsum_finsetSum fun b _ => summable_mul_of_summable_norm
      (theta_term_summable_gaussian_theta_transformations hτ (x + binary_to_half_complex b))
      (theta_term_summable_gaussian_theta_transformations hτ (y + binary_to_half_complex b))]
    refine tsum_congr fun p => ?_
    simp only [multiplicativity_in_degree]
    rw [← binary_sum_equals_parity_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [int_to_complex_additive, add_dotProduct, mul_add, Complex.exp_add]
    ring
  have hR : 2 ^ g * (theta_series_gaussian_theta_transformations_3 ((2 : ℂ) • τ) (x + y) * theta_series_gaussian_theta_transformations_3 ((2 : ℂ) • τ) (x - y)) =
      ∑' q : (Fin g → ℤ) × (Fin g → ℤ), 2 ^ g *
        (theta_exponential_factor ((2 : ℂ) • τ) (x + y) q.1 * theta_exponential_factor ((2 : ℂ) • τ) (x - y) q.2) := by
    rw [theta_series_gaussian_theta_transformations_3, theta_series_gaussian_theta_transformations_3, tsum_mul_tsum_of_summable_norm
      (theta_term_summable_gaussian_theta_transformations hτ2 _) (theta_term_summable_gaussian_theta_transformations hτ2 _), tsum_mul_left]
  rw [hL, hR]
  refine (Function.Injective.tsum_eq sum_diff_transform_injective
    (f := fun p => theta_exponential_factor τ x p.1 * theta_exponential_factor τ y p.2 * parity_product (p.1 + p.2))
    ?_).symm.trans (tsum_congr fun q => ?_)
  · intro p hp
    have hp' : theta_exponential_factor τ x p.1 * theta_exponential_factor τ y p.2 * parity_product (p.1 + p.2) ≠ 0 := hp
    have hC := right_ne_zero_of_mul hp'
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ j, (2 : ℤ) ∣ p.1 j + p.2 j := fun j => by
      by_contra h
      exact hC (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h]))
    refine ⟨(fun j => (p.1 j + p.2 j) / 2, fun j => (p.1 j - p.2 j) / 2), ?_⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    · have := homogeneous_form_eval_diophantine_approximation_main_2 j
      simp only [sum_diff_transform, Pi.add_apply, Pi.sub_apply]
      omega
  · have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ j, (2 : ℤ) ∣ (q.1 + q.2 + (q.1 - q.2)) j := fun j =>
      ⟨q.1 j, by simp only [Pi.add_apply, Pi.sub_apply]; ring⟩
    simp only [sum_diff_transform]
    rw [parity_product_all_even homogeneous_form_eval_diophantine_approximation_main_2, theta_product_identity_gaussian_theta_transformations]
    ring

private lemma theta_nonvanishing_gaussian_theta_transformations_6 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) : ∃ s, theta_series_gaussian_theta_transformations_3 τ s ≠ 0 := by
  by_contra! h
  let f : ℕ → (Fin g → ℤ) → ℂ := fun N n =>
    if ∀ j, ((N + 1 : ℕ) : ℤ) ∣ n j then theta_exponential_factor τ 0 n else 0
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ N, ∑' n, f N n = 0 := by
    intro N
    have hN : 0 < N + 1 := N.succ_pos
    have key : ∑ r : Fin g → Fin (N + 1),
        theta_series_gaussian_theta_transformations_3 τ (fun j => ((r j : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) =
          ((N + 1 : ℕ) : ℂ) ^ g * ∑' n, f N n := by
      simp only [theta_series_gaussian_theta_transformations_3]
      rw [← Summable.tsum_finsetSum fun r _ => (theta_term_summable_gaussian_theta_transformations hτ _).of_norm,
        ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have bound_add_diophantine_approximation_bounds_7 : ∀ r : Fin g → Fin (N + 1),
          theta_exponential_factor τ (fun j => ((r j : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) n =
            theta_exponential_factor τ 0 n * cexp (2 * π * I *
              (int_to_complex_embedding_gaussian_theta_transformations_3 n ⬝ᵥ fun j => ((r j : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))) := fun r => by
        rw [← multiplicativity_in_degree, zero_add]
      rw [Finset.sum_congr rfl fun r _ => bound_add_diophantine_approximation_bounds_7 r, ← Finset.mul_sum, multidimensional_geometric_sum (N + 1) hN]
      simp only [f]
      split_ifs with eval_homogeneous_division_equivalence
      · have matrix_entry_decomp : ∀ j, (N : ℤ) + 1 ∣ n j := by exact_mod_cast eval_homogeneous_division_equivalence
        simp [matrix_entry_decomp, mul_comm]
      · obtain ⟨j, hj⟩ := not_forall.mp eval_homogeneous_division_equivalence
        have hj' : ¬ (N : ℤ) + 1 ∣ n j := by exact_mod_cast hj
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj'])]
        simp
    rw [Finset.sum_eq_zero fun r _ => h _] at key
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hN.ne'))
  have hlim : Tendsto (fun N => ∑' n, f N n) atTop
      (𝓝 (∑' n : Fin g → ℤ, if n = 0 then (1 : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (theta_term_summable_gaussian_theta_transformations hτ 0) (fun n => ?_)
      (Eventually.of_forall fun N n => ?_)
    · by_cases hn : n = 0
      · subst hn
        have hf : ∀ N, f N 0 = 1 := fun N => by simp [f, theta_exponential_factor, int_to_complex_zero]
        simp [hf]
      · obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
          by_contra! h'
          exact hn (funext h')
        simp only [hn, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (n j).natAbs] with N hN
        have hnd : ¬ ((N + 1 : ℕ) : ℤ) ∣ n j := fun hd => by
          have := Nat.le_of_dvd (Int.natAbs_pos.mpr hj) (Int.natAbs_dvd_natAbs.mpr hd)
          simp at this
          omega
        have hnot : ¬ ∀ j', ((N + 1 : ℕ) : ℤ) ∣ n j' := fun h' => hnd (h' j)
        simp only [f, hnot, ↓reduceIte]
    · simp only [f]
      split_ifs <;> simp
  rw [tsum_ite_eq] at hlim
  have hconst : Tendsto (fun N => ∑' n, f N n) atTop (𝓝 0) := by
    simp only [house_zero_eq_zero_house_function_and_theta_polynomials]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim hconst)

theorem level_two_nonvanishing_holds : level_two_nonvanishing_gaussian_theta_transformations := by
  intro g τ hτ z
  by_contra! h
  have hY : (τ.map Complex.im).PosDef := hτ.2
  have h_bound_plus_kappa := scaled_matrix_imag_posdef hY
  have hdiff : Differentiable ℂ fun s => theta_series_gaussian_theta_transformations_3 ((2 : ℂ) • τ) s := by
    have e : (fun s => theta_series_gaussian_theta_transformations_3 ((2 : ℂ) • τ) s) =
        fun s => theta_series_with_shift_gaussian_theta_transformations_3 2 ((2 : ℂ) • τ) s (0, 0) := by
      funext s
      rw [theta_shifted_by_binary, binary_to_half_complex_zero, add_zero]
    rw [e]
    exact gaussian_integral_analysis.differentiability_of_complex_matrix_function h_bound_plus_kappa (0, 0)
  have h_pderiv_zero : ∀ y,
      theta_series_gaussian_theta_transformations_3 ((2 : ℂ) • τ) (z + y) * theta_series_gaussian_theta_transformations_3 ((2 : ℂ) • τ) (z - y) = 0 := by
    intro y
    have hs := theta_sum_identity hY z y
    simp only [h, zero_mul, Finset.sum_const_zero] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero _ two_ne_zero)
  obtain ⟨s, hs⟩ := theta_nonvanishing_gaussian_theta_transformations_6 h_bound_plus_kappa
  have h1 := gaussian_integral_analysis.nonvanishing_differentiable_ae
    (hdiff.comp ((differentiable_const z).add differentiable_id)) ⟨s - z, by simpa using hs⟩
  have h2 := gaussian_integral_analysis.nonvanishing_differentiable_ae
    (hdiff.comp ((differentiable_const z).sub differentiable_id)) ⟨z - s, by simpa using hs⟩
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  exact mul_ne_zero hy1 hy2 (by simpa using h_pderiv_zero y)

end bounded_height_framework.gaussian_theta_transformations
