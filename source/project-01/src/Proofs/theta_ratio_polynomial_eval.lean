module
public import Proofs.theta_quotient_local_ring
public import Proofs.complex_poly_evaluation
public import Proofs.analytic_zero_set_measure
public import Proofs.analytic_poly_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory Filter Topology complex_poly_evaluation

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}
  {hM : 0 < M} {b : derivation_rank_kernel_structure g M}

private abbrev ratio_of_partition_functions (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : derivation_rank_kernel_structure g M)
    (z : Fin g → ℂ) : derivation_rank_kernel_structure g M → ℂ :=
  fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b

private def adjoin_element_from_hom (hM : 0 < M) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (b c : derivation_rank_kernel_structure g M) : section_map_from_spec_open hM ρ b :=
  ⟨normalized_evaluation hM ρ c / normalized_evaluation hM ρ b, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩

private def evaluate_polynomial_at_adjoined_element (hM : 0 < M) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (b : derivation_rank_kernel_structure g M) (Q : MvPolynomial (derivation_rank_kernel_structure g M) L) : section_map_from_spec_open hM ρ b :=
  aeval (adjoin_element_from_hom hM ρ b) Q

private theorem homomorphism_nonvanishing_on_variables (hb : normalized_evaluation hM ρ b ≠ 0) :
    ρ (X b) ≠ 0 ∧ ρ (X (zero_cocycle hM)) ≠ 0 := by
  have h1 : ((normalized_evaluation hM ρ b : intermediate_field_from_ratio hM ρ) : F) ≠ 0 := fun h =>
    hb (Subtype.ext h)
  exact div_ne_zero_iff.mp h1

private theorem quotient_equals_ratio_of_images (hb : normalized_evaluation hM ρ b ≠ 0) (c : derivation_rank_kernel_structure g M) :
    ((normalized_evaluation hM ρ c / normalized_evaluation hM ρ b : intermediate_field_from_ratio hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  have h0 := (homomorphism_nonvanishing_on_variables hb).2
  change (ρ (X c) / ρ (X (zero_cocycle hM))) / (ρ (X b) / ρ (X (zero_cocycle hM))) = _
  exact div_div_div_cancel_right₀ h0 _ _

private theorem eventually_ratio_agrees_with_analytic (hS : torsion_valuation_setup i τ ρ) (hb : normalized_evaluation hM ρ b ≠ 0)
    (c : derivation_rank_kernel_structure g M) :
    ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ (normalized_evaluation hM ρ c / normalized_evaluation hM ρ b) z =
      theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b := by
  filter_upwards [rational_function_eval_eq hS (homomorphism_nonvanishing_on_variables hb).1 (quotient_equals_ratio_of_images hb c)]
    with z hz
  change alg_hom_eval_complex i τ ρ
    ((normalized_evaluation hM ρ c / normalized_evaluation hM ρ b : intermediate_field_from_ratio hM ρ) : F) z = _
  rw [hz.2]
  simp [poly_eval_complex, twisted_polynomial_eval]

private theorem eval_ring_hom_eq_eval_map_ae (hS : torsion_valuation_setup i τ ρ) (hb : normalized_evaluation hM ρ b ≠ 0)
    (Q : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    ∀ᶠ z in cozero_open_filter g,
      field_elem_eval i τ ((evaluate_polynomial_at_adjoined_element hM ρ b Q : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) z =
        eval (ratio_of_partition_functions M τ b z) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [field_elem_eval_algebra_map (hM := hM) hS a] with z hz
    simpa [evaluate_polynomial_at_adjoined_element] using hz
  | add p q hp hq =>
    filter_upwards [hp, hq, field_elem_eval_add hS (evaluate_polynomial_at_adjoined_element hM ρ b p : intermediate_field_from_ratio hM ρ)
      (evaluate_polynomial_at_adjoined_element hM ρ b q)] with z h1 h2 h3
    have : ((evaluate_polynomial_at_adjoined_element hM ρ b (p + q) : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) =
        (evaluate_polynomial_at_adjoined_element hM ρ b p : intermediate_field_from_ratio hM ρ) + evaluate_polynomial_at_adjoined_element hM ρ b q := by
      simp [evaluate_polynomial_at_adjoined_element]
    rw [this, h3, h1, h2, map_add, eval_add]
  | mul_X p c hp =>
    filter_upwards [hp, eventually_ratio_agrees_with_analytic hS hb c,
      field_elem_eval_mul hS (evaluate_polynomial_at_adjoined_element hM ρ b p : intermediate_field_from_ratio hM ρ)
        (normalized_evaluation hM ρ c / normalized_evaluation hM ρ b)] with z h1 h2 h3
    have : ((evaluate_polynomial_at_adjoined_element hM ρ b (p * X c) : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) =
        (evaluate_polynomial_at_adjoined_element hM ρ b p : intermediate_field_from_ratio hM ρ) *
          (normalized_evaluation hM ρ c / normalized_evaluation hM ρ b) := by
      simp [evaluate_polynomial_at_adjoined_element, adjoin_element_from_hom]
    rw [this, h3, h1, h2, map_mul, eval_mul, map_X, eval_X]

private theorem ring_hom_eval_eq_eval_map (φ : section_map_from_spec_open hM ρ b →+* ℂ) (z₀ : Fin g → ℂ)
    (h_phi_eq_i : ∀ a : L, φ (algebraMap L (section_map_from_spec_open hM ρ b) a) = i a)
    (h_adjoin_ratio : ∀ c, φ (adjoin_element_from_hom hM ρ b c) = theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ b)
    (Q : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    φ (evaluate_polynomial_at_adjoined_element hM ρ b Q) = eval (ratio_of_partition_functions M τ b z₀) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [evaluate_polynomial_at_adjoined_element, h_phi_eq_i]
  | add p q hp hq => simp only [evaluate_polynomial_at_adjoined_element, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p c hp =>
    simp only [evaluate_polynomial_at_adjoined_element, map_mul, aeval_X, map_X, eval_X] at hp ⊢
    rw [hp, h_adjoin_ratio]

private theorem exists_nonzero_denom_clearing (hb : normalized_evaluation hM ρ b ≠ 0) (r : intermediate_field_from_ratio hM ρ) :
    ∃ Qs nonzero_divisor_bounded_evaluation : MvPolynomial (derivation_rank_kernel_structure g M) L,
      ((evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) ≠ 0 ∧
      r * (evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation : section_map_from_spec_open hM ρ b) = evaluate_polynomial_at_adjoined_element hM ρ b Qs := by
  have h0 := (homomorphism_nonvanishing_on_variables hb).2
  have house_one_le_one_house_function_and_theta_polynomials : normalized_evaluation hM ρ (zero_cocycle hM) = 1 := Subtype.ext (div_self h0)
  obtain ⟨x, hx⟩ := r
  refine IntermediateField.adjoin_induction (F := L)
    (s := Set.range fun c => ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)))
    (p := fun x hx => ∃ Qs nonzero_divisor_bounded_evaluation : MvPolynomial (derivation_rank_kernel_structure g M) L,
      ((evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) ≠ 0 ∧
      (⟨x, hx⟩ : intermediate_field_from_ratio hM ρ) * (evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation : section_map_from_spec_open hM ρ b) =
        evaluate_polynomial_at_adjoined_element hM ρ b Qs) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨c, rfl⟩
    refine ⟨X c, X (zero_cocycle hM), ?_, ?_⟩
    · simp only [evaluate_polynomial_at_adjoined_element, aeval_X, adjoin_element_from_hom, house_one_le_one_house_function_and_theta_polynomials]
      exact div_ne_zero one_ne_zero hb
    · simp only [evaluate_polynomial_at_adjoined_element, aeval_X, adjoin_element_from_hom, house_one_le_one_house_function_and_theta_polynomials]
      change normalized_evaluation hM ρ c * (1 / normalized_evaluation hM ρ b) = normalized_evaluation hM ρ c / normalized_evaluation hM ρ b
      rw [mul_one_div]
  · intro a
    refine ⟨C a, 1, by simp [evaluate_polynomial_at_adjoined_element], ?_⟩
    simp only [evaluate_polynomial_at_adjoined_element, map_one, aeval_C, OneMemClass.coe_one, mul_one]
    rfl
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, ?_, ?_⟩
    · simp only [evaluate_polynomial_at_adjoined_element, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [evaluate_polynomial_at_adjoined_element, map_mul, map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
        at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : intermediate_field_from_ratio hM ρ) + ⟨y, hy⟩) * _ = _
      linear_combination
        (↑(aeval (adjoin_element_from_hom hM ρ b) t₂) : intermediate_field_from_ratio hM ρ) * h₁ +
        (↑(aeval (adjoin_element_from_hom hM ρ b) t₁) : intermediate_field_from_ratio hM ρ) * h₂
  · rintro x hx ⟨s₁, t₁, ht₁, h₁⟩
    by_cases hs : ((evaluate_polynomial_at_adjoined_element hM ρ b s₁ : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) = 0
    · refine ⟨0, 1, by simp [evaluate_polynomial_at_adjoined_element], ?_⟩
      have hx0 : (⟨x, hx⟩ : intermediate_field_from_ratio hM ρ) = 0 := by
        rw [hs] at h₁
        exact (mul_eq_zero.mp h₁).resolve_right ht₁
      change (⟨x, hx⟩ : intermediate_field_from_ratio hM ρ)⁻¹ * _ = _
      rw [hx0, inv_zero, zero_mul, evaluate_polynomial_at_adjoined_element, map_zero, ZeroMemClass.coe_zero]
    · refine ⟨t₁, s₁, hs, ?_⟩
      have hx0 : (⟨x, hx⟩ : intermediate_field_from_ratio hM ρ) ≠ 0 := by
        rintro h
        rw [h, zero_mul] at h₁
        exact hs h₁.symm
      change (⟨x, hx⟩ : intermediate_field_from_ratio hM ρ)⁻¹ * _ = _
      rw [← h₁, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * s₂, t₁ * t₂, ?_, ?_⟩
    · simp only [evaluate_polynomial_at_adjoined_element, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [evaluate_polynomial_at_adjoined_element, map_mul, MulMemClass.coe_mul] at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : intermediate_field_from_ratio hM ρ) * ⟨y, hy⟩) * _ = _
      linear_combination
        ((⟨y, hy⟩ : intermediate_field_from_ratio hM ρ) *
          (↑(aeval (adjoin_element_from_hom hM ρ b) t₂) : intermediate_field_from_ratio hM ρ)) * h₁ +
        (↑(aeval (adjoin_element_from_hom hM ρ b) s₁) : intermediate_field_from_ratio hM ρ) * h₂

private theorem algebraic_dependence_ratio_existence (hS : torsion_valuation_setup i τ ρ)
    (h_ae_linear : ∀ (n : ℕ) (r : Fin n → intermediate_field_from_ratio hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → intermediate_field_from_ratio hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : section_map_from_spec_open hM ρ b →+* ℂ)
    (hAlg : ∀ k : section_map_from_spec_open hM ρ b, IsAlgebraic L (k : intermediate_field_from_ratio hM ρ) →
      ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediate_field_from_ratio hM ρ)) : F) z = φ k)
    (s t : section_map_from_spec_open hM ρ b) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (x y : Fin n → section_map_from_spec_open hM ρ b),
      (∀ᵐ z, ∑ j, c j *
        field_elem_eval i τ ((s * x j - t * y j : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) z = 0) →
      ∑ j, c j * φ (x j) ≠ 0 → ∃ u v : section_map_from_spec_open hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  intro n
  induction n with
  | zero => intro c x y _ h; simp at h
  | succ n ih =>
    intro c x y hz kernel_nonzero
    set w : Fin (n + 1) → section_map_from_spec_open hM ρ b := fun k => s * x k - t * y k with hw
    have hc : c ≠ 0 := by rintro rfl; simp at kernel_nonzero
    obtain ⟨e, he, h_measure_bound, hsum⟩ := h_ae_linear (n + 1) (fun k => (w k : intermediate_field_from_ratio hM ρ)) c hc hz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h_measure_bound
    have halg : ∀ k, IsAlgebraic L (e k / e j) := fun k =>
      mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr (he k))
        (mem_algebraicClosure_iff.mpr (he j)))
    set a : Fin (n + 1) → section_map_from_spec_open hM ρ b :=
      fun k => ⟨e k / e j, Algebra.subset_adjoin (Or.inl (halg k))⟩ with ha
    have haj : a j = 1 := Subtype.ext (div_self hj)
    have hW : ((∑ k, a k * w k : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) = 0 := by
      have : ((∑ k, a k * w k : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) =
          (∑ k, e k * (w k : intermediate_field_from_ratio hM ρ)) / e j := by
        rw [Finset.sum_div]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        change e k / e j * _ = _
        ring
      rw [this, hsum, zero_div]
    set X' := ∑ k, a k * x k
    set Y' := ∑ k, a k * y k
    have hrel : s * X' = t * Y' := by
      have h1 : s * X' - t * Y' = ∑ k, a k * w k := by
        simp only [X', Y', hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [← sub_eq_zero, h1]
      exact Subtype.ext hW
    by_cases hX : φ X' = 0
    swap
    · exact ⟨X', Y', hX, hrel⟩
    have hX2 : φ (x j) + ∑ k, φ (a (j.succAbove k)) * φ (x (j.succAbove k)) = 0 := by
      have := hX
      simp only [X', map_sum, map_mul] at this
      rw [Fin.sum_univ_succAbove _ j, haj, map_one, one_mul] at this
      exact this
    have hA : ∀ᵐ z, ∑ k, φ (a k) * field_elem_eval i τ (w k : intermediate_field_from_ratio hM ρ) z = 0 := by
      have h0 : ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ (0 : intermediate_field_from_ratio hM ρ) z = 0 := by
        filter_upwards [field_elem_eval_algebra_map (hM := hM) hS 0] with z hz
        simpa using hz
      filter_upwards [cozero_filter_ae (field_elem_eval_finset_sum hS Finset.univ
          (fun k => (a k : intermediate_field_from_ratio hM ρ) * (w k : intermediate_field_from_ratio hM ρ))),
        cozero_filter_ae ((Filter.eventually_all (ι := Fin (n + 1))).2 fun k =>
          field_elem_eval_mul hS (a k : intermediate_field_from_ratio hM ρ) (w k)),
        ae_all_iff.2 fun k => hAlg (a k) (halg k), cozero_filter_ae h0] with z h1 h2 h3 h4
      have hW' : (∑ k, (a k : intermediate_field_from_ratio hM ρ) * (w k : intermediate_field_from_ratio hM ρ)) = 0 := by
        rw [← hW]
        push_cast
        rfl
      rw [hW', h4] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h2 k, show field_elem_eval i τ (a k : intermediate_field_from_ratio hM ρ) z = φ (a k) from h3 k]
    refine ih (fun k => c (j.succAbove k) - c j * φ (a (j.succAbove k)))
      (fun k => x (j.succAbove k)) (fun k => y (j.succAbove k)) ?_ ?_
    · filter_upwards [hz, hA] with z h1 h2
      rw [Fin.sum_univ_succAbove _ j] at h1 h2
      rw [haj, map_one, one_mul] at h2
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change c j * _ + ∑ k, c (j.succAbove k) * _ = 0 at h1
      linear_combination h1 - c j * h2
    · intro h
      apply kernel_nonzero
      rw [Fin.sum_univ_succAbove _ j]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
      linear_combination h + c j * hX2

private theorem algebraic_dependence_ratio_fintype (hS : torsion_valuation_setup i τ ρ)
    (h_ae_linear : ∀ (n : ℕ) (r : Fin n → intermediate_field_from_ratio hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → intermediate_field_from_ratio hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : section_map_from_spec_open hM ρ b →+* ℂ)
    (hAlg : ∀ k : section_map_from_spec_open hM ρ b, IsAlgebraic L (k : intermediate_field_from_ratio hM ρ) →
      ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediate_field_from_ratio hM ρ)) : F) z = φ k)
    (s t : section_map_from_spec_open hM ρ b) {ι : Type} [Fintype ι] (c : ι → ℂ) (x y : ι → section_map_from_spec_open hM ρ b)
    (hz : ∀ᵐ z, ∑ j, c j *
        field_elem_eval i τ ((s * x j - t * y j : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) z = 0)
    (kernel_nonzero : ∑ j, c j * φ (x j) ≠ 0) : ∃ u v : section_map_from_spec_open hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  set e := Fintype.equivFin ι
  refine algebraic_dependence_ratio_existence hS h_ae_linear φ hAlg s t (Fintype.card ι) (c ∘ e.symm) (x ∘ e.symm)
    (y ∘ e.symm) ?_ ?_
  · filter_upwards [hz] with z hz
    rw [← hz]
    exact e.symm.sum_comp (fun j => c j *
      field_elem_eval i τ ((s * x j - t * y j : section_map_from_spec_open hM ρ b) : intermediate_field_from_ratio hM ρ) z)
  · rwa [show ∑ k, (c ∘ e.symm) k * φ ((x ∘ e.symm) k) = ∑ j, c j * φ (x j) from
      e.symm.sum_comp (fun j => c j * φ (x j))]

private theorem eval_expand_support_gaussian_theta_transformations {σ : Type} (v : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval v P = ∑ d ∈ P.support, P.coeff d * eval v (monomial d 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, eval_monomial, one_mul]

private theorem aeval_eq_eval_ratio (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : derivation_rank_kernel_structure g M) (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) (w : nonvanishing_set M τ b) :
    aeval (quotient_function M τ b) P w = eval (ratio_of_partition_functions M τ b w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp => simp [hp, quotient_function, ratio_of_partition_functions]

theorem division_property_implies_main_result_gaussian_theta_transformations_2 : division_property_implies_main_result_gaussian_theta_transformations_3 := by
  intro hAn h_ae_linear hDiv g
  obtain ⟨M₁, hM₁, h_ae_linear⟩ := h_ae_linear g
  obtain ⟨M₂, hM₂, hDiv⟩ := hDiv g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ h_phi_eq_i hAlg hz₀ h_adjoin_ratio r hr
  obtain ⟨H, U, hU, h_open_condition, h_existence_2, hae⟩ := hr
  have h_bound_78 := h_ae_linear M hM ((Dvd.intro _ rfl).trans hdvd) τ hτ L i y hy F ρ hρ
  have hDiv' := hDiv M hM ((Dvd.intro_left _ rfl).trans hdvd) τ hτ b
  have hθ : ∀ c, Continuous fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := fun c =>
    (differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn).continuous
  have hS : torsion_valuation_setup i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn,
      fun Q hQ => lindemann_weierstrass_zero_set_and_aeval hAn zero_set_of_analytic_function_is_null g M τ hτ L i Q hQ⟩
  have h_phi_adjoin : ∀ c, φ (adjoin_element_from_hom hM ρ b c) =
      theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ b := h_adjoin_ratio
  have hb : normalized_evaluation hM ρ b ≠ 0 := by
    intro h0
    have h1 := h_phi_adjoin b
    have h2 : adjoin_element_from_hom hM ρ b b = 0 := Subtype.ext (by simp [adjoin_element_from_hom, h0])
    rw [h2, map_zero, div_self hz₀] at h1
    exact zero_ne_one h1
  obtain ⟨Qs, nonzero_divisor_bounded_evaluation, h_matrix_eq_5, monic_root_height_bound⟩ := exists_nonzero_denom_clearing hb r
  set Ps := map i Qs
  set valuation_ring_structure := map i nonzero_divisor_bounded_evaluation
  set V := U ∩ {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} with hV
  have hVo : IsOpen V := hU.inter (isOpen_ne_fun (hθ b) continuous_const)
  have hcont : ∀ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      ContinuousOn (fun z => eval (ratio_of_partition_functions M τ b z) P)
        {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} := fun P =>
    (continuous_eval P).comp_continuousOn
      (continuousOn_pi.2 fun c => (hθ c).continuousOn.div (hθ b).continuousOn fun _ hz => hz)
  have q_exists : Set.EqOn (fun z => eval (ratio_of_partition_functions M τ b z) Ps)
      (fun z => eval (ratio_of_partition_functions M τ b z) valuation_ring_structure * H z) V := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Fin g → ℂ))) ?_ hVo
      ((hcont Ps).mono Set.inter_subset_right)
      (((hcont valuation_ring_structure).mono Set.inter_subset_right).mul
        (h_existence_2.continuousOn.mono Set.inter_subset_left))
    have h1 : ∀ᵐ z ∂(volume.restrict V), field_elem_eval i τ r z = H z :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hae
    filter_upwards [h1, ae_restrict_of_ae (cozero_filter_ae (eval_ring_hom_eq_eval_map_ae hS hb Qs)),
      ae_restrict_of_ae (cozero_filter_ae (eval_ring_hom_eq_eval_map_ae hS hb nonzero_divisor_bounded_evaluation)),
      ae_restrict_of_ae (cozero_filter_ae (field_elem_eval_mul hS r
        (evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation : intermediate_field_from_ratio hM ρ)))] with z h1 h2 h3 h4
    rw [← h2, ← monic_root_height_bound, h4, h1, h3, mul_comm]
  have hmem : ∀ P, aeval (quotient_function M τ b) P ∈ quotient_adjoin_algebra M τ b := fun P => by
    rw [quotient_adjoin_algebra, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  obtain ⟨u, v, hu0, huv⟩ := hDiv' ⟨z₀, hz₀⟩ ⟨_, hmem Ps⟩ ⟨_, hmem valuation_ring_structure⟩ ⟨H, h_existence_2 z₀ h_open_condition, by
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds
      (show (⟨z₀, hz₀⟩ : nonvanishing_set M τ b) ∈ Subtype.val ⁻¹' U from h_open_condition)] with w hw
    rw [aeval_eq_eval_ratio, aeval_eq_eval_ratio]
    exact q_exists ⟨hw, w.2⟩⟩
  have hsurj : ∀ u : quotient_adjoin_algebra M τ b, ∃ P,
      (u : nonvanishing_set M τ b → ℂ) = aeval (quotient_function M τ b) P := fun u => by
    have : (u : nonvanishing_set M τ b → ℂ) ∈ Algebra.adjoin ℂ (Set.range (quotient_function M τ b)) :=
      u.2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  obtain ⟨theta_operator_algebra, surj_witness⟩ := hsurj u
  obtain ⟨generator_map_coefficient_valuation_bounds, h_matrix_identity⟩ := hsurj v
  have h_sum_elim_eq : ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 →
      eval (ratio_of_partition_functions M τ b z) Ps * eval (ratio_of_partition_functions M τ b z) theta_operator_algebra =
        eval (ratio_of_partition_functions M τ b z) valuation_ring_structure * eval (ratio_of_partition_functions M τ b z) generator_map_coefficient_valuation_bounds := by
    intro z hz
    have := congrFun (congrArg Subtype.val huv) ⟨z, hz⟩
    simp only [MulMemClass.coe_mul, Pi.mul_apply, surj_witness, h_matrix_identity] at this
    change aeval (quotient_function M τ b) Ps _ * _ = aeval (quotient_function M τ b) valuation_ring_structure _ * _
      at this
    simpa only [aeval_eq_eval_ratio] using this
  have h_eval_ne_zero_8 : eval (ratio_of_partition_functions M τ b z₀) theta_operator_algebra ≠ 0 := by
    have := hu0
    rw [surj_witness, aeval_eq_eval_ratio] at this
    exact this
  set ι := theta_operator_algebra.support ⊕ generator_map_coefficient_valuation_bounds.support
  set c : ι → ℂ := Sum.elim (fun d => theta_operator_algebra.coeff d) (fun d => generator_map_coefficient_valuation_bounds.coeff d)
  set restricted_subring_mem : ι → MvPolynomial (derivation_rank_kernel_structure g M) L :=
    Sum.elim (fun d => monomial (d : derivation_rank_kernel_structure g M →₀ ℕ) 1) (fun _ => 0)
  set mv_poly_def : ι → MvPolynomial (derivation_rank_kernel_structure g M) L :=
    Sum.elim (fun _ => 0) (fun d => monomial (d : derivation_rank_kernel_structure g M →₀ ℕ) 1)
  have theta_shift_ne_zero : ∀ᵐ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 := by
    have := zero_set_of_analytic_function_is_null g (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) (hAn g M τ hτ b)
      ⟨z₀, hz₀⟩
    exact ae_iff.2 (by simpa using this)
  refine (algebraic_dependence_ratio_fintype hS h_bound_78 φ hAlg (evaluate_polynomial_at_adjoined_element hM ρ b Qs)
    (evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation) c (fun k => evaluate_polynomial_at_adjoined_element hM ρ b (restricted_subring_mem k))
    (fun k => evaluate_polynomial_at_adjoined_element hM ρ b (mv_poly_def k)) ?_ ?_).elim fun u' huv' => ?_
  · filter_upwards [theta_shift_ne_zero, cozero_filter_ae (eval_ring_hom_eq_eval_map_ae hS hb Qs),
      cozero_filter_ae (eval_ring_hom_eq_eval_map_ae hS hb nonzero_divisor_bounded_evaluation),
      cozero_filter_ae ((Filter.eventually_all (ι := ι)).2 fun k =>
        eval_ring_hom_eq_eval_map_ae hS hb (restricted_subring_mem k)),
      cozero_filter_ae ((Filter.eventually_all (ι := ι)).2 fun k =>
        eval_ring_hom_eq_eval_map_ae hS hb (mv_poly_def k)),
      cozero_filter_ae ((Filter.eventually_all (ι := ι)).2 fun k =>
        field_elem_eval_add hS ((evaluate_polynomial_at_adjoined_element hM ρ b Qs : intermediate_field_from_ratio hM ρ) *
          (evaluate_polynomial_at_adjoined_element hM ρ b (restricted_subring_mem k) : intermediate_field_from_ratio hM ρ))
          (-((evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation : intermediate_field_from_ratio hM ρ) *
          (evaluate_polynomial_at_adjoined_element hM ρ b (mv_poly_def k) : intermediate_field_from_ratio hM ρ)))),
      cozero_filter_ae ((Filter.eventually_all (ι := ι)).2 fun k =>
        field_elem_eval_neg hS ((evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation : intermediate_field_from_ratio hM ρ) *
          (evaluate_polynomial_at_adjoined_element hM ρ b (mv_poly_def k) : intermediate_field_from_ratio hM ρ))),
      cozero_filter_ae ((Filter.eventually_all (ι := ι)).2 fun k =>
        field_elem_eval_mul hS (evaluate_polynomial_at_adjoined_element hM ρ b Qs : intermediate_field_from_ratio hM ρ)
          (evaluate_polynomial_at_adjoined_element hM ρ b (restricted_subring_mem k) : intermediate_field_from_ratio hM ρ)),
      cozero_filter_ae ((Filter.eventually_all (ι := ι)).2 fun k =>
        field_elem_eval_mul hS (evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation : intermediate_field_from_ratio hM ρ)
          (evaluate_polynomial_at_adjoined_element hM ρ b (mv_poly_def k) : intermediate_field_from_ratio hM ρ))]
      with z hz hs ht hx hy height_sum_bound_root_of_unity_height hneg hm1 exponential_inverse_for_level_two
    have hk : ∀ k, field_elem_eval i τ ((evaluate_polynomial_at_adjoined_element hM ρ b Qs * evaluate_polynomial_at_adjoined_element hM ρ b (restricted_subring_mem k) -
        evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation * evaluate_polynomial_at_adjoined_element hM ρ b (mv_poly_def k) : section_map_from_spec_open hM ρ b) :
          intermediate_field_from_ratio hM ρ) z =
        eval (ratio_of_partition_functions M τ b z) Ps * eval (ratio_of_partition_functions M τ b z) (map i (restricted_subring_mem k)) -
        eval (ratio_of_partition_functions M τ b z) valuation_ring_structure * eval (ratio_of_partition_functions M τ b z) (map i (mv_poly_def k)) := by
      intro k
      have : ((evaluate_polynomial_at_adjoined_element hM ρ b Qs * evaluate_polynomial_at_adjoined_element hM ρ b (restricted_subring_mem k) -
          evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation * evaluate_polynomial_at_adjoined_element hM ρ b (mv_poly_def k) : section_map_from_spec_open hM ρ b) :
            intermediate_field_from_ratio hM ρ) =
          (evaluate_polynomial_at_adjoined_element hM ρ b Qs : intermediate_field_from_ratio hM ρ) *
            (evaluate_polynomial_at_adjoined_element hM ρ b (restricted_subring_mem k) : intermediate_field_from_ratio hM ρ) +
          -((evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation : intermediate_field_from_ratio hM ρ) *
            (evaluate_polynomial_at_adjoined_element hM ρ b (mv_poly_def k) : intermediate_field_from_ratio hM ρ)) := by
        push_cast
        ring
      rw [this, height_sum_bound_root_of_unity_height k, hneg k, hm1 k, exponential_inverse_for_level_two k, hs, ht, hx k, hy k]
      ring
    simp only [hk]
    rw [Fintype.sum_sum_type]
    simp only [c, restricted_subring_mem, mv_poly_def, Sum.elim_inl, Sum.elim_inr, map_zero, mul_zero, zero_sub,
      sub_zero, map_monomial, map_one, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort theta_operator_algebra.support (fun d => theta_operator_algebra.coeff d * (eval (ratio_of_partition_functions M τ b z) Ps *
        eval (ratio_of_partition_functions M τ b z) (monomial d 1))),
      Finset.sum_coe_sort generator_map_coefficient_valuation_bounds.support (fun d => generator_map_coefficient_valuation_bounds.coeff d * (eval (ratio_of_partition_functions M τ b z) valuation_ring_structure *
        eval (ratio_of_partition_functions M τ b z) (monomial d 1)))]
    have e1 := eval_expand_support_gaussian_theta_transformations (ratio_of_partition_functions M τ b z) theta_operator_algebra
    have e2 := eval_expand_support_gaussian_theta_transformations (ratio_of_partition_functions M τ b z) generator_map_coefficient_valuation_bounds
    have h := h_sum_elim_eq z hz
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum] at h
    rw [← sub_eq_add_neg, sub_eq_zero]
    convert h using 2 <;> ring
  · rw [Fintype.sum_sum_type]
    simp only [c, restricted_subring_mem, Sum.elim_inl, Sum.elim_inr, ring_hom_eval_eq_eval_map φ z₀ h_phi_eq_i h_phi_adjoin, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero, map_monomial, map_one]
    rw [Finset.sum_coe_sort theta_operator_algebra.support (fun d => theta_operator_algebra.coeff d *
      eval (ratio_of_partition_functions M τ b z₀) (monomial d 1)), ← eval_expand_support_gaussian_theta_transformations]
    exact h_eval_ne_zero_8
  obtain ⟨v', hu', huv'⟩ := huv'
  refine ⟨v', u', hu', mul_left_cancel₀ h_matrix_eq_5 ?_⟩
  have h := congrArg Subtype.val huv'
  simp only [MulMemClass.coe_mul] at h
  calc _ = (r * (evaluate_polynomial_at_adjoined_element hM ρ b nonzero_divisor_bounded_evaluation : intermediate_field_from_ratio hM ρ)) * (u' : _) := by ring
    _ = _ := by rw [monic_root_height_bound, h]

end bounded_height_framework_2.gaussian_theta_transformations
