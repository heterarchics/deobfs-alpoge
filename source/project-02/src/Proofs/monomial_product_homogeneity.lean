module
public import Proofs.system_height_dichotomy

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence

open elimination_height_bounds NumberField Height MvPolynomial Module

namespace monomial_product_weighted_homogeneity

variable {ι B F : Type} [Fintype B] [Field F]

def monomial_product_monomial_product_weighted_homogeneity (c : B → F) (k : B → ℕ) : F := ∏ b, c b ^ k b

theorem monomial_product_add_exponents (c : B → F) (k m : B → ℕ) : monomial_product_monomial_product_weighted_homogeneity c (k + m) = monomial_product_monomial_product_weighted_homogeneity c k * monomial_product_monomial_product_weighted_homogeneity c m := by
  simp [monomial_product_monomial_product_weighted_homogeneity, pow_add, Finset.prod_mul_distrib]

theorem monomial_product_zero_exponents_eq_one (c : B → F) : monomial_product_monomial_product_weighted_homogeneity c 0 = 1 := by
  simp [monomial_product_monomial_product_weighted_homogeneity]

theorem monomial_product_nsmul_monomial_product_weighted_homogeneity (c : B → F) (n : ℕ) (k : B → ℕ) : monomial_product_monomial_product_weighted_homogeneity c (n • k) = monomial_product_monomial_product_weighted_homogeneity c k ^ n := by
  simp only [monomial_product_monomial_product_weighted_homogeneity, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [mul_comm, pow_mul]

theorem monomial_product_sum {α : Type} (c : B → F) (s : Finset α) (f : α → B → ℕ) :
    monomial_product_monomial_product_weighted_homogeneity c (∑ i ∈ s, f i) = ∏ i ∈ s, monomial_product_monomial_product_weighted_homogeneity c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_product_zero_exponents_eq_one]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, monomial_product_add_exponents, ih]

theorem monomial_product_single [DecidableEq B] (c : B → F) (b : B) : monomial_product_monomial_product_weighted_homogeneity c (Pi.single b 1) = c b := by
  rw [monomial_product_monomial_product_weighted_homogeneity, Fintype.prod_eq_single b (fun b' hb' => by simp [hb'])]
  simp

theorem monomial_product_finsupp_weight [DecidableEq B] (c : B → F) (β : ι → B) (d : ι →₀ ℕ) :
    monomial_product_monomial_product_weighted_homogeneity c (Finsupp.weight (fun l => (Pi.single (β l) 1 : B → ℕ)) d) = ∏ i ∈ d.support, c (β i) ^ d i := by
  rw [Finsupp.weight_apply, Finsupp.sum, monomial_product_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [monomial_product_nsmul_monomial_product_weighted_homogeneity, monomial_product_single]

theorem aeval_weighted_homogeneous [DecidableEq B] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) :
    aeval (fun l => c (β l) * x l) p = monomial_product_monomial_product_weighted_homogeneity c k * aeval x p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hp (mem_support_iff.mp hd), monomial_product_finsupp_weight]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

omit [Fintype B] in
theorem weighted_homogeneous_partial_derivative [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (l : ι) :
    (pderiv l p).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (k - Pi.single (β l) 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h, add_tsub_cancel_right]

omit [Fintype B] in
theorem pderiv_weighted_homogeneous_degree_nonneg [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) {l : ι} (h0 : pderiv l p ≠ 0) :
    (Pi.single (β l) 1 : B → ℕ) ≤ k := by
  obtain ⟨d, hd⟩ := ne_zero_iff.mp h0
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h]
  exact le_add_self

theorem aeval_pderiv_weighted_homogeneous_scaling [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) (l : ι) :
    c (β l) * aeval (fun l => c (β l) * x l) (pderiv l p) = monomial_product_monomial_product_weighted_homogeneity c k * aeval x (pderiv l p) := by
  by_cases h0 : pderiv l p = 0
  · simp [h0]
  rw [aeval_weighted_homogeneous (weighted_homogeneous_partial_derivative hp l), ← mul_assoc, ← monomial_product_single c (β l), ← monomial_product_add_exponents,
    add_tsub_cancel_of_le (pderiv_weighted_homogeneous_degree_nonneg hp h0)]

theorem nonzero_monomial_product_weighted_homogeneity {c : B → F} (hc : ∀ b, c b ≠ 0) (k : B → ℕ) : monomial_product_monomial_product_weighted_homogeneity c k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (hc b)

end monomial_product_weighted_homogeneity

open monomial_product_weighted_homogeneity

theorem bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 {ι B : Type} [DecidableEq B] {β : ι → B} {e e' : ℕ} (h : e ≤ e') {H : MvPolynomial ι ℤ}
    (hH : MainHypothesis β e H) : MainHypothesis β e' H :=
  ⟨hH.1, hH.2.1.trans h, fun α => (hH.2.2 α).trans h⟩

theorem X_s {ι B : Type} [DecidableEq B] (β : ι → B) {e : ℕ} (he : 1 ≤ e) (s : ι) : MainHypothesis β e (X s) := by
  refine ⟨⟨_, isWeightedHomogeneous_X ℤ _ s⟩, (totalDegree_X s).trans_le he, fun α => ?_⟩
  classical
  rw [coeff_X]
  split_ifs <;> simp [he]

theorem main_result_module_statement : uniform_to_system := by
  intro S ε hε hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, fun _ => 0, fun F _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [System.rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, zero_mul, add_zero]
    exact mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.lead_is_section lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := hN lead hL
  refine ⟨max e 1, C, fun F _ _ x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, X_s _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with h_c_def
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have homogeneous_poly_deriv_at_zero : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (monomial_product_monomial_product_weighted_homogeneity c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (aeval_pderiv_weighted_homogeneous_scaling (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have valuation_quadratic_bounds : S.valid_induction_hypothesis (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [aeval_weighted_homogeneous (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => monomial_product_monomial_product_weighted_homogeneity c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, homogeneous_poly_deriv_at_zero]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => nonzero_monomial_product_weighted_homogeneity hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have log_height_bound : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * monomial_product_monomial_product_weighted_homogeneity c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [homogeneous_poly_deriv_at_zero]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => log_height_bound l, ← Finset.mul_sum, h4, mul_zero]
  have h_valuation_norm_2 : S.is_normalized_x lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_c_def]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F _ _ valuation_quadratic_bounds h_valuation_norm_2 with hE | hle
  ·
    obtain ⟨H, h_alg_indep_apply, hHs, h_coeff_degree_3⟩ := hE
    refine Or.inl ⟨H, h_alg_indep_apply, bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨scaled_k_pow8, scaled_k_pow8_eq⟩ := hHs.1
    have hs := aeval_weighted_homogeneous (β := S.β ∘ Sum.inl) scaled_k_pow8_eq c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = monomial_product_monomial_product_weighted_homogeneity c scaled_k_pow8 * aeval (x ∘ Sum.inl) H := hs
    rw [h_coeff_degree_3] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (nonzero_monomial_product_weighted_homogeneity hc _)
  · right
    have hP : S.tangent_determinant (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.tangent_determinant v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.tangent_determinant]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, log_height_by_label S.β (fun l => c (S.β l) * x l) b = log_height_by_label S.β x b := fun b => by
      simp only [log_height_by_label]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : S.rhs ε C (fun l => c (S.β l) * x l) = S.rhs ε C x := by
      simp only [System.rhs, hH]
    rw [← hP, ← hR]
    exact hle

end bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence
