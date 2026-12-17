module
public import Proofs.theta_series_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial Matrix

variable {g M : ℕ}

private def theta_function_kernel (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  Complex.exp (Real.pi * Complex.I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * Complex.I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

private lemma theta_series_as_tsum_gaussian_theta_transformations_3 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) : theta_series_with_shift_gaussian_theta_transformations_3 M τ z c = ∑' n, theta_function_kernel M τ z c n :=
  rfl

private lemma has_sum_product_of_summable {α : Type*} (k : ℕ) :
    ∀ (f : Fin k → α → ℂ) (a : Fin k → ℂ), (∀ i, Summable fun x => ‖f i x‖) →
      (∀ i, HasSum (f i) (a i)) →
      Summable (fun n : Fin k → α => ‖∏ i, f i (n i)‖) ∧
        HasSum (fun n : Fin k → α => ∏ i, f i (n i)) (∏ i, a i) := by
  induction k with
  | zero =>
    intro f a _ _
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    intro f a hs ha
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) (fun i => a i.succ) (fun i => hs _) (fun i => ha _)
    let F : α → ℂ := f 0
    let G : (Fin k → α) → ℂ := fun n => ∏ i, f i.succ (n i)
    let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) := Fin.consEquiv fun _ => α
    have h_sum_elim_eq : ((fun n : Fin (k + 1) → α => ∏ i, f i (n i)) ∘ e) = fun p => F p.1 * G p.2 := by
      funext p
      simp [e, F, G, Fin.prod_univ_succ]
    have hG : Summable fun n => ‖G n‖ := h1
    have h_q_2 : HasSum G (∏ i : Fin k, a i.succ) := h2
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      have h3 : Summable fun p : α × (Fin k → α) => ‖F p.1 * G p.2‖ := (hs 0).mul_norm hG
      refine h3.congr fun p => ?_
      rw [Function.comp_apply]
      exact congrArg norm (congrFun h_sum_elim_eq p).symm
    · rw [← e.hasSum_iff, h_sum_elim_eq, Fin.prod_univ_succ]
      exact (ha 0).mul h_q_2 (summable_mul_of_summable_norm (hs 0) hG)

private lemma product_of_has_sum_fintype {ι α : Type*} [Fintype ι] (f : ι → α → ℂ) (a : ι → ℂ)
    (hs : ∀ i, Summable fun x => ‖f i x‖)
    (ha : ∀ i, HasSum (f i) (a i)) :
    Summable (fun n : ι → α => ‖∏ i, f i (n i)‖) ∧
      HasSum (fun n : ι → α => ∏ i, f i (n i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  obtain ⟨h1, h2⟩ := has_sum_product_of_summable (Fintype.card ι) (fun j => f (e.symm j))
    (fun j => a (e.symm j)) (fun j => hs _) (fun j => ha _)
  let E : (Fin (Fintype.card ι) → α) ≃ (ι → α) := Equiv.arrowCongr e.symm (Equiv.refl α)
  have key : ∀ n, ∏ i, f i (E n i) = ∏ j, f (e.symm j) (n j) := by
    intro n
    rw [← e.symm.prod_comp]
    simp [E]
  refine ⟨?_, ?_⟩
  · rw [← E.summable_iff]
    exact h1.congr fun n => by simp only [Function.comp_apply, key]
  · rw [← E.hasSum_iff, ← e.symm.prod_comp]
    convert h2 using 1
    funext n
    exact key n

private lemma gaussian_integer_summability {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (s : ℝ) :
    Summable fun k : ℤ => Real.exp (-a * ((k : ℝ) + s) ^ 2 + C * |(k : ℝ) + s|) := by
  have hpi := Real.pi_pos
  have hb := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * a * |s| + C) / (2 * Real.pi))
    (T := a / Real.pi) (by positivity) 0).mul_left (Real.exp (C * |s|))
  refine hb.of_nonneg_of_le (fun k => (Real.exp_pos _).le) fun k => ?_
  rw [pow_zero, one_mul, ← Real.exp_add, Real.exp_le_exp]
  have e1 : -Real.pi * (a / Real.pi * (k : ℝ) ^ 2 -
      2 * ((2 * a * |s| + C) / (2 * Real.pi)) * |(k : ℝ)|) =
      -(a * (k : ℝ) ^ 2) + (2 * a * |s| + C) * |(k : ℝ)| := by
    field_simp
    ring
  have h1 : |(k : ℝ) + s| ≤ |(k : ℝ)| + |s| := abs_add_le _ _
  have h2 : -(|(k : ℝ)| * |s|) ≤ k * s := by
    rw [← abs_mul]
    exact neg_abs_le _
  rw [Int.cast_abs, e1]
  nlinarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 ha.le,
    mul_nonneg ha.le (sq_nonneg s)]

private lemma posdef_matrix_eigenvalue_lower_bound {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ, c * ∑ j, v j ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
  have hQ : ∀ (t : ℝ) (v : Fin g → ℝ), (t • v) ⬝ᵥ Y *ᵥ (t • v) = t ^ 2 * (v ⬝ᵥ Y *ᵥ v) := by
    intro t v
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hcont : Continuous fun v : Fin g → ℝ => v ⬝ᵥ Y *ᵥ v := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hsq : ∀ v : Fin g → ℝ, ∑ j, v j ^ 2 ≤ (g + 1) * ‖v‖ ^ 2 := by
    intro v
    calc ∑ j, v j ^ 2 ≤ ∑ _j : Fin g, ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs, ← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
      _ = g * ‖v‖ ^ 2 := by simp
      _ ≤ (g + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hmem : ∀ v : Fin g → ℝ, v ≠ 0 → ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    intro v boolean_component_weight
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr boolean_component_weight).ne']
  by_cases hs : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty
  · obtain ⟨w, hw, exists_orthogonal_nilpotent_element⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn hs
      hcont.continuousOn
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    have hpos : 0 < w ⬝ᵥ Y *ᵥ w := hY.dotProduct_mulVec_pos hw0
    refine ⟨(w ⬝ᵥ Y *ᵥ w) / (g + 1), by positivity, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | boolean_component_weight
    · simp
    have norm_sq_le_bound : 0 < ‖v‖ := norm_pos_iff.mpr boolean_component_weight
    have hle := isMinOn_iff.mp exists_orthogonal_nilpotent_element _ (hmem v boolean_component_weight)
    have hv' : v ⬝ᵥ Y *ᵥ v = ‖v‖ ^ 2 * ((‖v‖⁻¹ • v) ⬝ᵥ Y *ᵥ (‖v‖⁻¹ • v)) := by
      rw [hQ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ norm_sq_le_bound.ne', one_pow, one_mul]
    calc (w ⬝ᵥ Y *ᵥ w) / (g + 1) * ∑ j, v j ^ 2
        ≤ (w ⬝ᵥ Y *ᵥ w) / (g + 1) * ((g + 1) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq v) (by positivity)
      _ = ‖v‖ ^ 2 * (w ⬝ᵥ Y *ᵥ w) := by field_simp
      _ ≤ ‖v‖ ^ 2 * ((‖v‖⁻¹ • v) ⬝ᵥ Y *ᵥ (‖v‖⁻¹ • v)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = v ⬝ᵥ Y *ᵥ v := hv'.symm
  · refine ⟨1, one_pos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | boolean_component_weight
    · simp
    · exact absurd ⟨_, hmem v boolean_component_weight⟩ hs

private lemma gaussian_summand_norm_bound {τ : Matrix (Fin g) (Fin g) ℂ} {c₀ : ℝ}
    (hc₀ : ∀ v : Fin g → ℝ, c₀ * ∑ j, v j ^ 2 ≤ v ⬝ᵥ τ.map Complex.im *ᵥ v) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    ‖theta_function_kernel M τ z c n‖ ≤ ∏ j, Real.exp (-(Real.pi * c₀) * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2
      + 2 * Real.pi * |(z j).im| * |(n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M|) := by
  set unit_valuation_one_implies_isometry : Fin g → ℝ := fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = fun j => ((unit_valuation_one_implies_isometry j : ℝ) : ℂ) := by
    funext j
    simp [unit_valuation_one_implies_isometry]
  have hQ : ((fun j => ((unit_valuation_one_implies_isometry j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((unit_valuation_one_implies_isometry j : ℝ) : ℂ)).im =
      unit_valuation_one_implies_isometry ⬝ᵥ τ.map Complex.im *ᵥ unit_valuation_one_implies_isometry := by
    simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  have hL : ((fun j => ((unit_valuation_one_implies_isometry j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M).im =
      ∑ j, unit_valuation_one_implies_isometry j * (z j).im := by
    simp [dotProduct, Complex.im_sum]
  rw [← Real.exp_sum]
  simp only [theta_function_kernel]
  rw [hu, Complex.norm_exp, Real.exp_le_exp]
  have hasFDeriv_re_of_hasDerivAt : ∀ Q L : ℂ, (Real.pi * Complex.I * Q + 2 * Real.pi * Complex.I * L).re =
      -(Real.pi * Q.im) - 2 * Real.pi * L.im := by
    intro Q L
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hasFDeriv_re_of_hasDerivAt, hQ, hL]
  have h1 : -(∑ j, unit_valuation_one_implies_isometry j * (z j).im) ≤ ∑ j, |(z j).im| * |unit_valuation_one_implies_isometry j| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← abs_mul, mul_comm]
    exact neg_le_abs _
  have hR : ∑ j, (-(Real.pi * c₀) * unit_valuation_one_implies_isometry j ^ 2 + 2 * Real.pi * |(z j).im| * |unit_valuation_one_implies_isometry j|) =
      -(Real.pi * c₀) * ∑ j, unit_valuation_one_implies_isometry j ^ 2 + 2 * Real.pi * ∑ j, |(z j).im| * |unit_valuation_one_implies_isometry j| := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hR]
  nlinarith [mul_le_mul_of_nonneg_left (hc₀ unit_valuation_one_implies_isometry) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]

private lemma summable_under_property {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) : Summable fun n => ‖theta_function_kernel M τ z c n‖ := by
  obtain ⟨c₀, hc₀, hb⟩ := posdef_matrix_eigenvalue_lower_bound hτ.2
  let f : Fin g → ℤ → ℂ := fun j k => (Real.exp (-(Real.pi * c₀) *
    ((k : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 +
      2 * Real.pi * |(z j).im| * |(k : ℝ) + ((c.1 j : ℕ) : ℝ) / M|) : ℂ)
  have hf : ∀ j, Summable fun k => ‖f j k‖ := by
    intro j
    simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact gaussian_integer_summability (by positivity) (by positivity) _
  have H_product_rule := (has_sum_product_of_summable g f (fun j => ∑' k, f j k) hf fun j => (hf j).of_norm.hasSum).1
  refine H_product_rule.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  refine (gaussian_summand_norm_bound hb z c n).trans (le_of_eq ?_)
  simp only [f, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma coeff_series_decomposition {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s : indexed_sigma_type m) :
    sum_elim_theta_map M τ z s.1 =
      ∑' n, theta_function_kernel M τ (if s.1.isRight then z else 0) (sigma_fst_extract s) n := by
  obtain ⟨x, i⟩ := s
  cases x with
  | inl c => rfl
  | inr c => rfl

private lemma product_coefficient_identity_gaussian_theta_transformations {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (n : indexed_sigma_type m → Fin g → ℤ) :
    ∏ s, theta_function_kernel M τ (if s.1.isRight then z else 0) (sigma_fst_extract s) (n s) =
      complex_exponential_phase n * archimedean_factor (outer_product_matrix_gaussian_theta_transformations n) (right_component_sum_gaussian_theta_transformations n) τ z := by
  set U : indexed_sigma_type m → Fin g → ℂ := fun s j => ((rational_vector_from_integer n s j : ℚ) : ℂ)
  have h_analytic_at_5 : ∀ s, (fun j => (n s j : ℂ) + (((sigma_fst_extract s).1 j : ℕ) : ℂ) / M) = U s := by
    intro s
    funext j
    simp [U, rational_vector_from_integer]
  have hA : ∀ j k, ((outer_product_matrix_gaussian_theta_transformations n j k : ℚ) : ℂ) = ∑ s, U s j * U s k := by
    intro j k
    simp [outer_product_matrix_gaussian_theta_transformations, Matrix.sum_apply, U]
  have boolean_component_weight : ∀ j, ((right_component_sum_gaussian_theta_transformations n j : ℚ) : ℂ) = ∑ s, if s.1.isRight then U s j else 0 := by
    intro j
    simp only [right_component_sum_gaussian_theta_transformations, Finset.sum_apply, U, Rat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have hP : ((∑ s, ∑ j, rational_vector_from_integer n s j * (((sigma_fst_extract s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ) =
      ∑ s, U s ⬝ᵥ fun j => (((sigma_fst_extract s).2 j : ℕ) : ℂ) / M := by
    simp [U, dotProduct, mul_div_assoc]
  have hQ : ∑ s, U s ⬝ᵥ τ *ᵥ U s = ∑ j, ∑ k, ((outer_product_matrix_gaussian_theta_transformations n j k : ℚ) : ℂ) * τ j k := by
    simp only [hA, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring
  have hL : ∑ s, U s ⬝ᵥ (if s.1.isRight then z else 0) =
      ∑ j, ((right_component_sum_gaussian_theta_transformations n j : ℚ) : ℂ) * z j := by
    simp only [boolean_component_weight, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [dotProduct]
  have hsplit : ∀ s, (U s ⬝ᵥ fun j => (if s.1.isRight then z else 0) j +
      (((sigma_fst_extract s).2 j : ℕ) : ℂ) / M) = U s ⬝ᵥ (if s.1.isRight then z else 0) +
        U s ⬝ᵥ fun j => (((sigma_fst_extract s).2 j : ℕ) : ℂ) / M := by
    intro s
    rw [← dotProduct_add]
    rfl
  simp only [theta_function_kernel, h_analytic_at_5]
  rw [← Complex.exp_sum, complex_exponential_phase, archimedean_factor, ← Complex.exp_add]
  congr 1
  simp only [hsplit, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hQ, hL, hP]
  ring

private lemma eval_monomial_product_gaussian_theta_transformations (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ)
    (p : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) :
    eval p (monomial m 1) = ∏ s : indexed_sigma_type m, p s.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sigma]
  simp

theorem main_result_gaussian_theta_transformations_18 (g M : ℕ) : monomial_summability g M := by
  intro _ m τ z hτ
  have key := product_of_has_sum_fintype
    (fun s : indexed_sigma_type m => theta_function_kernel M τ (if s.1.isRight then z else 0) (sigma_fst_extract s))
    (fun s => sum_elim_theta_map M τ z s.1) (fun s => summable_under_property hτ _ _)
    fun s => by
      rw [coeff_series_decomposition]
      exact (summable_under_property hτ _ _).of_norm.hasSum
  rw [eval_monomial_product_gaussian_theta_transformations]
  simpa only [product_coefficient_identity_gaussian_theta_transformations] using key

end bounded_height_framework.gaussian_theta_transformations
