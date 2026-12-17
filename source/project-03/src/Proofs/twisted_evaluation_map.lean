module
public import Proofs.theta_function_analyticity
import Mathlib.Tactic.LinearCombination

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial MeasureTheory Matrix

section Realize

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}

private abbrev twisted_evaluation_at_unit_shift (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ k z

omit [Field F] [Algebra L F] in
private lemma ideal_membership_iff_vanishing_gaussian_theta_transformations_6 (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    P ∈ extended_vanishing_ideal L i τ M ↔
      ∀ z, MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0 := by
  rw [extended_vanishing_ideal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P
  have hi : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hi] at h
  exact Iff.of_eq (congrArg (· = (0 : ℂ)) h)

private lemma quotient_evaluation_almost_everywhere (hτ : symmetric_positive_definite_imag τ) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (P Q : MvPolynomial (derivation_rank_kernel_structure g M) L) (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q ≠ 0 ∧
      twisted_evaluation_at_unit_shift i τ ρ (ρ P / ρ Q) z =
        MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P /
          MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q := by
  have hnot : ∀ R, ρ R ≠ 0 → R ∉ extended_vanishing_ideal L i τ M := fun R hR hmem =>
    hR (RingHom.mem_ker.mp (hρ ▸ hmem))
  have hex : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨hQ', hPQ⟩ := hex.choose_spec
  have h_shift_degree_eq : P * hex.choose.2 - hex.choose.1 * Q ∈ extended_vanishing_ideal L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff hQ hQ').mp hPQ
  have existence_special_eigenvector := (ideal_membership_iff_vanishing_gaussian_theta_transformations_6 _).mp h_shift_degree_eq
  filter_upwards [h_aeval_nonzero g M τ hτ L i Q (hnot Q hQ),
    h_aeval_nonzero g M τ hτ L i hex.choose.2 (hnot _ hQ')] with z h₁ h₂
  refine ⟨h₁, ?_⟩
  have h₃ := existence_special_eigenvector z
  simp only [eval₂_sub, eval₂_mul] at h₃
  simp only [twisted_evaluation_at_unit_shift, twisted_rational_eval, hex, ↓reduceDIte, twisted_polynomial_eval, Equiv.refl_apply,
    one_mul]
  rw [div_eq_div_iff h₂ h₁]
  linear_combination -h₃

private lemma field_element_as_fraction {hM : 0 < M}
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M)) ≠ 0)
    (k : F) (hk : k ∈ intermediate_field_from_ratio hM ρ) :
    ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ Q ≠ 0 ∧ k = ρ P / ρ Q := by
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨X c, _, h₀, rfl⟩
  | algebraMap a =>
    refine ⟨C a, 1, by simp, ?_⟩
    rw [map_one, div_one, algHom_C]
  | add x y _ _ hx hy =>
    obtain ⟨P₁, Q₁, h₁, rfl⟩ := hx
    obtain ⟨P₂, Q₂, h₂, rfl⟩ := hy
    refine ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h₁ h₂]
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, inv_div _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P₁, Q₁, h₁, rfl⟩ := hx
    obtain ⟨P₂, Q₂, h₂, rfl⟩ := hy
    refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]

end Realize


section Ring

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}
  {hM : 0 < M}

private lemma evaluation_preserves_multiplication (hτ : symmetric_positive_definite_imag τ) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M)) ≠ 0)
    (k₁ k₂ : intermediate_field_from_ratio hM ρ) :
    ∀ᵐ z, twisted_evaluation_at_unit_shift i τ ρ ((k₁ * k₂ : intermediate_field_from_ratio hM ρ) : F) z =
      twisted_evaluation_at_unit_shift i τ ρ (k₁ : F) z * twisted_evaluation_at_unit_shift i τ ρ (k₂ : F) z := by
  obtain ⟨P₁, Q₁, h₁, e₁⟩ := field_element_as_fraction h₀ (k₁ : F) k₁.2
  obtain ⟨P₂, Q₂, h₂, e₂⟩ := field_element_as_fraction h₀ (k₂ : F) k₂.2
  have h₁₂ : ρ (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h₁ h₂
  filter_upwards [quotient_evaluation_almost_everywhere hτ h_aeval_nonzero hρ (P₁ * P₂) _ h₁₂,
    quotient_evaluation_almost_everywhere hτ h_aeval_nonzero hρ P₁ Q₁ h₁, quotient_evaluation_almost_everywhere hτ h_aeval_nonzero hρ P₂ Q₂ h₂]
    with z h h₁' h₂'
  have e : ((k₁ * k₂ : intermediate_field_from_ratio hM ρ) : F) = ρ (P₁ * P₂) / ρ (Q₁ * Q₂) := by
    rw [IntermediateField.coe_mul, e₁, e₂, map_mul, map_mul, div_mul_div_comm]
  rw [e, h.2, e₁, h₁'.2, e₂, h₂'.2, eval₂_mul, eval₂_mul, div_mul_div_comm]

private lemma eval_add_gaussian_theta_transformations (hτ : symmetric_positive_definite_imag τ) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M)) ≠ 0)
    (k₁ k₂ : intermediate_field_from_ratio hM ρ) :
    ∀ᵐ z, twisted_evaluation_at_unit_shift i τ ρ ((k₁ + k₂ : intermediate_field_from_ratio hM ρ) : F) z =
      twisted_evaluation_at_unit_shift i τ ρ (k₁ : F) z + twisted_evaluation_at_unit_shift i τ ρ (k₂ : F) z := by
  obtain ⟨P₁, Q₁, h₁, e₁⟩ := field_element_as_fraction h₀ (k₁ : F) k₁.2
  obtain ⟨P₂, Q₂, h₂, e₂⟩ := field_element_as_fraction h₀ (k₂ : F) k₂.2
  have h₁₂ : ρ (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h₁ h₂
  filter_upwards [quotient_evaluation_almost_everywhere hτ h_aeval_nonzero hρ (P₁ * Q₂ + Q₁ * P₂) _ h₁₂,
    quotient_evaluation_almost_everywhere hτ h_aeval_nonzero hρ P₁ Q₁ h₁, quotient_evaluation_almost_everywhere hτ h_aeval_nonzero hρ P₂ Q₂ h₂]
    with z h h₁' h₂'
  have e : ((k₁ + k₂ : intermediate_field_from_ratio hM ρ) : F) = ρ (P₁ * Q₂ + Q₁ * P₂) / ρ (Q₁ * Q₂) := by
    rw [IntermediateField.coe_add, e₁, e₂, map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ h₁ h₂]
  rw [e, h.2, e₁, h₁'.2, e₂, h₂'.2, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul,
    div_add_div _ _ h₁'.1 h₂'.1]

private lemma eval_zero_gaussian_theta_transformations (hτ : symmetric_positive_definite_imag τ) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) : ∀ᵐ z, twisted_evaluation_at_unit_shift i τ ρ (0 : F) z = 0 := by
  filter_upwards [quotient_evaluation_almost_everywhere hτ h_aeval_nonzero hρ 0 1 (by simp)] with z h
  rw [show (0 : F) = ρ 0 / ρ 1 by simp, h.2, eval₂_zero, zero_div]

private lemma eval_one_gaussian_theta_transformations (hτ : symmetric_positive_definite_imag τ) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) : ∀ᵐ z, twisted_evaluation_at_unit_shift i τ ρ (1 : F) z = 1 := by
  filter_upwards [quotient_evaluation_almost_everywhere hτ h_aeval_nonzero hρ 1 1 (by simp)] with z h
  rw [show (1 : F) = ρ 1 / ρ 1 by simp, h.2, eval₂_one, div_one]

private lemma eval_finset_sum_gaussian_theta_transformations_3 (hτ : symmetric_positive_definite_imag τ) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M)) ≠ 0)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (k : ι → intermediate_field_from_ratio hM ρ) :
    ∀ᵐ z, twisted_evaluation_at_unit_shift i τ ρ ((∑ j ∈ s, k j : intermediate_field_from_ratio hM ρ) : F) z =
      ∑ j ∈ s, twisted_evaluation_at_unit_shift i τ ρ (k j : F) z := by
  induction s using Finset.induction_on with
  | empty => simpa using eval_zero_gaussian_theta_transformations hτ h_aeval_nonzero hρ
  | insert j s hj ih =>
    filter_upwards [ih, eval_add_gaussian_theta_transformations hτ h_aeval_nonzero hρ h₀ (k j) (∑ j ∈ s, k j)] with z h₁ h₂
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h₂, h₁]

private lemma eval_finset_prod_gaussian_theta_transformations (hτ : symmetric_positive_definite_imag τ) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M)) ≠ 0)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (k : ι → intermediate_field_from_ratio hM ρ) :
    ∀ᵐ z, twisted_evaluation_at_unit_shift i τ ρ ((∏ j ∈ s, k j : intermediate_field_from_ratio hM ρ) : F) z =
      ∏ j ∈ s, twisted_evaluation_at_unit_shift i τ ρ (k j : F) z := by
  induction s using Finset.induction_on with
  | empty => simpa using eval_one_gaussian_theta_transformations hτ h_aeval_nonzero hρ
  | insert j s hj ih =>
    filter_upwards [ih, evaluation_preserves_multiplication hτ h_aeval_nonzero hρ h₀ (k j) (∏ j ∈ s, k j)] with z h₁ h₂
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h₂, h₁]

private lemma eval_pow_gaussian_theta_transformations (hτ : symmetric_positive_definite_imag τ) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M)) ≠ 0)
    (k : intermediate_field_from_ratio hM ρ) (n : ℕ) :
    ∀ᵐ z, twisted_evaluation_at_unit_shift i τ ρ ((k ^ n : intermediate_field_from_ratio hM ρ) : F) z =
      twisted_evaluation_at_unit_shift i τ ρ (k : F) z ^ n := by
  simpa [Finset.prod_const] using eval_finset_prod_gaussian_theta_transformations hτ h_aeval_nonzero hρ h₀ (Finset.range n) fun _ => k

end Ring

section Disjoint

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}

private lemma finset_sum_equiv_fin_gaussian_theta_transformations {ι X : Type} [Fintype ι] [AddCommMonoid X] (s : Finset ι)
    (f : ι → X) (hf : ∀ j ∉ s, f j = 0) :
    ∑ k : Fin s.card, f (s.equivFin.symm k) = ∑ j, f j := by
  rw [Fintype.sum_equiv s.equivFin.symm (fun k => f (s.equivFin.symm k)) (fun x : s => f x)
    (fun _ => rfl), Finset.sum_coe_sort s f]
  exact Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hf j hj)

private lemma eval_vanishing_implies_algebraic_relation (hM : 0 < M) (hτ : symmetric_positive_definite_imag τ) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ)
    (h_ae_linear : ∀ (n : ℕ) (r : Fin n → intermediate_field_from_ratio hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * twisted_evaluation_at_unit_shift i τ ρ ((r j : intermediate_field_from_ratio hM ρ) : F) z = 0) →
        ∃ e : Fin n → intermediate_field_from_ratio hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (h₀ : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M)) ≠ 0)
    (b : derivation_rank_kernel_structure g M) (φ : adjoin_algebraic_and_ratios hM ρ b →+* ℂ)
    (hφ : ∀ k : adjoin_algebraic_and_ratios hM ρ b, IsAlgebraic L (k : intermediate_field_from_ratio hM ρ) →
      ∀ᵐ z, twisted_evaluation_at_unit_shift i τ ρ (((k : intermediate_field_from_ratio hM ρ)) : F) z = φ k)
    {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → adjoin_algebraic_and_ratios hM ρ b) (s : Finset ι) :
    ∀ c : ι → ℂ, (∀ j ∉ s, c j = 0) →
      (∀ᵐ z, ∑ j, c j * twisted_evaluation_at_unit_shift i τ ρ ((r j : intermediate_field_from_ratio hM ρ) : F) z = 0) →
        ∑ j, c j * φ (r j) = 0 := by
  induction s using Finset.strongInduction with
  | H s ih =>
  intro c hcs hae
  by_cases hc : c = 0
  · simp [hc]
  have hc' : (fun k => c (s.equivFin.symm k)) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
    have hjs : j ∈ s := by by_contra h; exact hj (hcs j h)
    intro h
    apply hj
    have := congrFun h (s.equivFin ⟨j, hjs⟩)
    simpa using this
  have ae_prod_measure : ∀ᵐ z, ∑ k, c (s.equivFin.symm k) *
      twisted_evaluation_at_unit_shift i τ ρ ((r (s.equivFin.symm k) : intermediate_field_from_ratio hM ρ) : F) z = 0 := by
    filter_upwards [hae] with z hz
    rw [← hz]
    exact finset_sum_equiv_fin_gaussian_theta_transformations s
      (fun j => c j * twisted_evaluation_at_unit_shift i τ ρ ((r j : intermediate_field_from_ratio hM ρ) : F) z)
      (fun j hj => by simp [hcs j hj])
  obtain ⟨E, h_exists_21, h_e_eq_zero, h_extra_e⟩ :=
    h_ae_linear s.card (fun k => (r (s.equivFin.symm k) : intermediate_field_from_ratio hM ρ))
      (fun k => c (s.equivFin.symm k)) hc' ae_prod_measure
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp h_e_eq_zero
  set j₀ : ι := (s.equivFin.symm k₀ : ι)
  have sieve_bound : j₀ ∈ s := (s.equivFin.symm k₀).2
  let f : ι → intermediate_field_from_ratio hM ρ := fun j =>
    if h : j ∈ s then E (s.equivFin ⟨j, h⟩) / E k₀ else 0
  have hfe : ∀ k, f (s.equivFin.symm k) = E k / E k₀ := fun k => by
    simp [f]
  have hf₀ : f j₀ = 1 := by rw [hfe, div_self hk₀]
  have bilinear_form_sub_left : ∀ j ∉ s, f j = 0 := fun j hj => by simp [f, hj]
  have h_alg_f_j : ∀ j, IsAlgebraic L (f j) := by
    intro j
    by_cases hj : j ∈ s
    · have h₁ := (mem_algebraicClosure_iff (F := L)).mpr (h_exists_21 (s.equivFin ⟨j, hj⟩))
      have h₂ := (mem_algebraicClosure_iff (F := L)).mpr (h_exists_21 k₀)
      simpa [f, hj] using mem_algebraicClosure_iff.mp (div_mem h₁ h₂)
    · simpa [f, hj] using (isAlgebraic_zero : IsAlgebraic L (0 : intermediate_field_from_ratio hM ρ))
  let cubic_polynomial_derivation_existence_localization : ι → adjoin_algebraic_and_ratios hM ρ b := fun j =>
    ⟨f j, Algebra.subset_adjoin (Set.mem_union_left _ (h_alg_f_j j))⟩
  have h_vanishing_implies : ∑ j, f j * (r j : intermediate_field_from_ratio hM ρ) = 0 := by
    rw [← finset_sum_equiv_fin_gaussian_theta_transformations s (fun j => f j * (r j : intermediate_field_from_ratio hM ρ))
      (fun j hj => by simp [bilinear_form_sub_left j hj])]
    simp only [hfe, div_eq_inv_mul, mul_assoc]
    rw [← Finset.mul_sum, h_extra_e, mul_zero]
  have h_sum_eq_10 : ∑ j, cubic_polynomial_derivation_existence_localization j * r j = 0 := by
    apply Subtype.ext
    simpa [cubic_polynomial_derivation_existence_localization] using h_vanishing_implies
  have h_linear_map_3 : ∀ᵐ z, ∑ j, φ (cubic_polynomial_derivation_existence_localization j) *
      twisted_evaluation_at_unit_shift i τ ρ ((r j : intermediate_field_from_ratio hM ρ) : F) z = 0 := by
    have cubic_diophantine_bound_for_helper_fn : ∀ᵐ z, ∀ j, twisted_evaluation_at_unit_shift i τ ρ ((cubic_polynomial_derivation_existence_localization j : intermediate_field_from_ratio hM ρ) : F) z =
        φ (cubic_polynomial_derivation_existence_localization j) := ae_all_iff.mpr fun j => hφ (cubic_polynomial_derivation_existence_localization j) (h_alg_f_j j)
    have hmul : ∀ᵐ z, ∀ j, twisted_evaluation_at_unit_shift i τ ρ
        ((f j * (r j : intermediate_field_from_ratio hM ρ) : intermediate_field_from_ratio hM ρ) : F) z =
        twisted_evaluation_at_unit_shift i τ ρ (f j : F) z *
          twisted_evaluation_at_unit_shift i τ ρ ((r j : intermediate_field_from_ratio hM ρ) : F) z :=
      ae_all_iff.mpr fun j => evaluation_preserves_multiplication hτ h_aeval_nonzero hρ h₀ _ _
    filter_upwards [cubic_diophantine_bound_for_helper_fn, hmul, eval_finset_sum_gaussian_theta_transformations_3 hτ h_aeval_nonzero hρ h₀ Finset.univ
      (fun j => f j * (r j : intermediate_field_from_ratio hM ρ)), eval_zero_gaussian_theta_transformations hτ h_aeval_nonzero hρ]
      with z h₁ h₂ h₃ h₄
    rw [h_vanishing_implies, IntermediateField.coe_zero, h₄] at h₃
    rw [h₃]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h₂ j, ← h₁ j]
  set c' : ι → ℂ := fun j => c j - c j₀ * φ (cubic_polynomial_derivation_existence_localization j)
  have h_c_eq_zero : ∀ j ∉ s.erase j₀, c' j = 0 := by
    intro j hj
    by_cases j_eq_j_prime : j = j₀
    · subst j_eq_j_prime
      have : cubic_polynomial_derivation_existence_localization j₀ = 1 := Subtype.ext hf₀
      simp [c', this]
    · have hjs : j ∉ s := fun h => hj (Finset.mem_erase.mpr ⟨j_eq_j_prime, h⟩)
      have : cubic_polynomial_derivation_existence_localization j = 0 := Subtype.ext (bilinear_form_sub_left j hjs)
      simp [c', this, hcs j hjs]
  have ae_sum_bound : ∀ᵐ z, ∑ j, c' j *
      twisted_evaluation_at_unit_shift i τ ρ ((r j : intermediate_field_from_ratio hM ρ) : F) z = 0 := by
    filter_upwards [hae, h_linear_map_3] with z h₁ h₂
    simp only [c', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h₁, h₂,
      mul_zero, sub_zero]
  have ih_result_6 := ih (s.erase j₀) (Finset.erase_ssubset sieve_bound) c' h_c_eq_zero ae_sum_bound
  have phi_sum_formula : ∑ j, φ (cubic_polynomial_derivation_existence_localization j) * φ (r j) = 0 := by
    simpa [map_sum, map_mul] using congrArg φ h_sum_eq_10
  simp only [c', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, phi_sum_formula,
    mul_zero, sub_zero] at ih_result_6
  exact ih_result_6

end Disjoint

section Periodic

variable {g M : ℕ}

private lemma symmetric_matrix_dot_product_gaussian_theta_transformations {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  have h : x ᵥ* τ = τ *ᵥ x := by simpa [hτ.eq] using vecMul_transpose τ x
  rw [dotProduct_mulVec, h, dotProduct_comm]

private lemma gaussian_sum_shift_identity_gaussian_theta_transformations (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (v : Fin g → ℤ) (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ (z + τ *ᵥ fun j => ((M * v j : ℤ) : ℂ)) c =
      Complex.exp (-(Real.pi * Complex.I * ((fun j => ((M * v j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => ((M * v j : ℤ) : ℂ))) -
        2 * Real.pi * Complex.I * ((fun j => ((M * v j : ℤ) : ℂ)) ⬝ᵥ z)) *
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
  simp only [theta_series_with_shift_gaussian_theta_transformations_3]
  rw [← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight (fun j => (M : ℤ) * v j)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  set m : Fin g → ℂ := fun j => ((M * v j : ℤ) : ℂ) with hm
  set U : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hU
  set B : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with hB
  have h₁ : (fun j => (((Equiv.addRight fun j => (M : ℤ) * v j) n j : ℤ) : ℂ) +
      ((c.1 j : ℕ) : ℂ) / M) = U + m := by
    funext j
    simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add, U, m]
    ring
  have h₂ : (fun j => (z + τ *ᵥ m) j + ((c.2 j : ℕ) : ℂ) / M) = z + τ *ᵥ m + B := rfl
  have h₃ : (fun j => z j + ((c.2 j : ℕ) : ℂ) / M) = z + B := rfl
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_abs_m_bound : m ⬝ᵥ B = ((∑ j, v j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, m, B]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hsym := symmetric_matrix_dot_product_gaussian_theta_transformations hτ U m
  rw [h₁, h₂, h₃]
  refine ⟨-(∑ j, v j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  push_cast at h_abs_m_bound ⊢
  linear_combination (Real.pi * Complex.I) * hsym - (2 * Real.pi * Complex.I) * h_abs_m_bound

end Periodic

section grading_automorphism

variable {g M : ℕ}

private lemma theta_polynomial_vanishing (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ) (j₀ : Fin g) {P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ}
    (hP : P ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M) (z : Fin g → ℂ) (t : ℂ) :
    MvPolynomial.eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c * t) P = 0 := by
  set q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
    (fun c => Polynomial.C (theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) * Polynomial.X) P with hq_def
  have hq : ∀ t, q.eval t = MvPolynomial.eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c * t) P := by
    intro t
    have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C
      (fun c => Polynomial.C (theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) * Polynomial.X) P
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext; simp
    rw [hC] at h
    change Polynomial.evalRingHom t q = MvPolynomial.eval₂ (RingHom.id ℂ) _ P
    rw [hq_def, h]
    congr 1
    funext c
    simp
  let m : ℕ → Fin g → ℂ := fun k j => ((M * (Pi.single j₀ (k : ℤ) : Fin g → ℤ) j : ℤ) : ℂ)
  let e : ℕ → ℂ := fun k => Complex.exp (-(Real.pi * Complex.I * (m k ⬝ᵥ τ *ᵥ m k)) -
    2 * Real.pi * Complex.I * (m k ⬝ᵥ z))
  have bounded_integral_power_and_root : ∀ k, q.IsRoot (e k) := by
    intro k
    rw [Polynomial.IsRoot.def, hq]
    have hθ : (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c * e k) =
        fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z + τ *ᵥ m k) c := by
      funext c
      rw [gaussian_sum_shift_identity_gaussian_theta_transformations hM hτ.1, mul_comm]
    rw [hθ]
    exact (ideal_membership_iff_vanishing_gaussian_theta_transformations_6 P).mp hP _
  have hinf : (Set.range e).Infinite := by
    intro hfin
    obtain ⟨R, hR⟩ := (hfin.image (fun w : ℂ => ‖w‖)).bddAbove
    have hbound : ∀ k, ‖e k‖ ≤ R := fun k => hR ⟨e k, ⟨k, rfl⟩, rfl⟩
    have hs : 0 < (τ j₀ j₀).im := by simpa using hτ.2.diag_pos (i := j₀)
    have hm : ∀ k, m k = Pi.single j₀ (((M : ℝ) * k : ℝ) : ℂ) := by
      intro k
      funext j
      by_cases hj : j = j₀
      · subst hj; simp [m]
      · simp [m, hj]
    have hnorm : ∀ k, ‖e k‖ = Real.exp (Real.pi * ((M : ℝ) * k) ^ 2 * (τ j₀ j₀).im +
        2 * Real.pi * ((M : ℝ) * k) * (z j₀).im) := by
      intro k
      simp only [e, Complex.norm_exp, hm]
      congr 1
      simp [Complex.mul_re, Complex.mul_im]
      ring
    set s := (τ j₀ j₀).im
    set u := (z j₀).im
    have hπ := Real.pi_pos
    set A := (2 * Real.pi * |u| + |R| + 1) / (Real.pi * s)
    have hA : Real.pi * s * A = 2 * Real.pi * |u| + |R| + 1 := by
      simp only [A]
      field_simp
    set k : ℕ := ⌈A⌉₊ + 1
    have h_mul_le_mul_19 : A ≤ k := by
      have := Nat.le_ceil A
      simp only [k]
      push_cast
      linarith
    have from_membership : (1 : ℝ) ≤ k := by
      simp only [k]
      push_cast
      linarith [(Nat.cast_nonneg ⌈A⌉₊ : (0 : ℝ) ≤ ⌈A⌉₊)]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hx1 : (1 : ℝ) ≤ (M : ℝ) * k := by nlinarith
    have hxk : (k : ℝ) ≤ (M : ℝ) * k := by nlinarith
    have hxA : 2 * Real.pi * |u| + |R| + 1 ≤ Real.pi * s * ((M : ℝ) * k) := by
      rw [← hA]
      exact mul_le_mul_of_nonneg_left (h_mul_le_mul_19.trans hxk) (by positivity)
    have hle := (Real.add_one_le_exp _).trans ((hnorm k).symm.le.trans (hbound k))
    have hx0 : (0 : ℝ) ≤ (M : ℝ) * k := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxA hx0, mul_nonneg hx0
      (by linarith [neg_abs_le u] : (0 : ℝ) ≤ |u| + u), le_abs_self R, abs_nonneg R]
  have zero_character_bounded_denominator : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q
    (hinf.mono (by rintro _ ⟨k, rfl⟩; exact bounded_integral_power_and_root k))
  rw [← hq, zero_character_bounded_denominator, Polynomial.eval_zero]

end grading_automorphism

theorem main_result_gaussian_theta_transformations_20 : main_chain_to_gaussian_theta_transformations := by
  intro theta_nonvanishing _ h_aeval_nonzero poly_span_vanishing h_ae_linear g
  obtain ⟨M₁, hM₁, h_span_ideal⟩ := poly_span_vanishing g
  obtain ⟨M₂, hM₂, hIn⟩ := h_ae_linear g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ _ hφ => ?_⟩
  have hd₁ : M₁ ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hd₂ : M₂ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have hX : ∀ c, ρ (X c) ≠ 0 := by
    intro c h
    obtain ⟨z, hz⟩ := theta_nonvanishing g M τ hτ c
    have hmem : (X c : MvPolynomial (derivation_rank_kernel_structure g M) L) ∈ extended_vanishing_ideal L i τ M := by
      rw [← hρ]
      exact RingHom.mem_ker.mpr h
    exact hz (by simpa using (ideal_membership_iff_vanishing_gaussian_theta_transformations_6 _).mp hmem z)
  have h₀ := hX ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))
  have hypothesis_name : ∀ c, (normalized_evaluation hM ρ c : F) =
      ρ (X c) / ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))) := fun c => rfl
  have hxb : normalized_evaluation hM ρ b ≠ 0 := by
    intro h
    have h' := congrArg (fun k : intermediate_field_from_ratio hM ρ => (k : F)) h
    simp only [hypothesis_name, IntermediateField.coe_zero] at h'
    exact div_ne_zero (hX b) h₀ h'
  let T : derivation_rank_kernel_structure g M → adjoin_algebraic_and_ratios hM ρ b := fun c =>
    ⟨normalized_evaluation hM ρ c / normalized_evaluation hM ρ b,
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩
  have h_t_upper : φ (T b) = 1 := by
    rw [show T b = 1 from Subtype.ext (div_self hxb), map_one]
  have h_mem_t_3 : ∀ c, ((T c : intermediate_field_from_ratio hM ρ) : F) = ρ (X c) / ρ (X b) := by
    intro c
    simp only [T, IntermediateField.coe_div, hypothesis_name]
    rw [div_div_div_cancel_right₀ h₀]
  change ∃ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 ∧
    ∀ c, φ (T c) = theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b
  rcases isEmpty_or_nonempty (Fin g) with hg | hg
  · obtain ⟨z, hz⟩ := theta_nonvanishing g M τ hτ b
    refine ⟨z, hz, fun c => ?_⟩
    obtain rfl : c = b := Subsingleton.elim _ _
    rw [h_t_upper, div_self hz]
  obtain ⟨j₀⟩ := hg
  have hrel : ∀ P ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M,
      MvPolynomial.eval (fun c => φ (T c)) P = 0 := by
    intro P hP
    have h_nat_degree_bound_3 : ∀ α : derivation_rank_kernel_structure g M →₀ ℕ, ∏ c, φ (T c) ^ α c = φ (∏ c, T c ^ α c) := by
      intro α
      simp [map_prod, map_pow]
    rw [MvPolynomial.eval_eq']
    simp only [h_nat_degree_bound_3]
    rw [← Finset.sum_coe_sort P.support]
    refine eval_vanishing_implies_algebraic_relation hM hτ h_aeval_nonzero hρ (hIn M hM hd₂ τ hτ L i y hy F ρ hρ) h₀ b φ hφ
      (fun α : P.support => ∏ c, T c ^ (α : derivation_rank_kernel_structure g M →₀ ℕ) c) Finset.univ
      (fun α => P.coeff (α : derivation_rank_kernel_structure g M →₀ ℕ)) (by simp) ?_
    have hT : ∀ᵐ z, ∀ c, twisted_evaluation_at_unit_shift i τ ρ ((T c : intermediate_field_from_ratio hM ρ) : F) z =
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b := by
      rw [ae_all_iff]
      intro c
      filter_upwards [quotient_evaluation_almost_everywhere hτ h_aeval_nonzero hρ (X c) (X b) (hX b)] with z h
      rw [h_mem_t_3, h.2, eval₂_X, eval₂_X]
    have H_product_rule : ∀ᵐ z, ∀ α : P.support, twisted_evaluation_at_unit_shift i τ ρ
        (((∏ c, T c ^ (α : derivation_rank_kernel_structure g M →₀ ℕ) c : adjoin_algebraic_and_ratios hM ρ b) :
          intermediate_field_from_ratio hM ρ) : F) z =
        ∏ c, twisted_evaluation_at_unit_shift i τ ρ ((T c : intermediate_field_from_ratio hM ρ) : F) z ^
          (α : derivation_rank_kernel_structure g M →₀ ℕ) c := by
      rw [ae_all_iff]
      intro α
      have house_pow_le_pow_house : ∀ᵐ z, ∀ c, twisted_evaluation_at_unit_shift i τ ρ
          ((((T c : intermediate_field_from_ratio hM ρ)) ^ (α : derivation_rank_kernel_structure g M →₀ ℕ) c :
            intermediate_field_from_ratio hM ρ) : F) z =
          twisted_evaluation_at_unit_shift i τ ρ ((T c : intermediate_field_from_ratio hM ρ) : F) z ^
            (α : derivation_rank_kernel_structure g M →₀ ℕ) c :=
        ae_all_iff.mpr fun c => eval_pow_gaussian_theta_transformations hτ h_aeval_nonzero hρ h₀ _ _
      filter_upwards [eval_finset_prod_gaussian_theta_transformations hτ h_aeval_nonzero hρ h₀ Finset.univ
        (fun c => (T c : intermediate_field_from_ratio hM ρ) ^ (α : derivation_rank_kernel_structure g M →₀ ℕ) c), house_pow_le_pow_house]
        with z h₁ h₂
      have hc : ((∏ c, T c ^ (α : derivation_rank_kernel_structure g M →₀ ℕ) c : adjoin_algebraic_and_ratios hM ρ b) :
          intermediate_field_from_ratio hM ρ) =
          ∏ c, (T c : intermediate_field_from_ratio hM ρ) ^ (α : derivation_rank_kernel_structure g M →₀ ℕ) c := by
        push_cast
        rfl
      rw [hc, h₁]
      exact Finset.prod_congr rfl fun c _ => h₂ c
    filter_upwards [hT, H_product_rule] with z h₁ h₂
    have house_zero_eq_zero_house_function_and_theta_polynomials := theta_polynomial_vanishing hM hτ j₀ hP z (theta_series_with_shift_gaussian_theta_transformations_3 M τ z b)⁻¹
    rw [MvPolynomial.eval_eq', ← Finset.sum_coe_sort P.support] at house_zero_eq_zero_house_function_and_theta_polynomials
    rw [← house_zero_eq_zero_house_function_and_theta_polynomials]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [h₂ α]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [h₁ c, div_eq_mul_inv]
  have hp0 : (fun c => φ (T c)) ≠ 0 := fun h => by simpa [h_t_upper] using congrFun h b
  obtain ⟨z, κ, _, hz⟩ := h_span_ideal M hM hd₁ τ hτ _ hp0 hrel
  have hb : κ * theta_series_with_shift_gaussian_theta_transformations_3 M τ z b = 1 := by rw [← hz b, h_t_upper]
  have theta_shift_ne_zero : theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0 := right_ne_zero_of_mul_eq_one hb
  refine ⟨z, theta_shift_ne_zero, fun c => ?_⟩
  rw [hz c, eq_div_iff theta_shift_ne_zero, mul_right_comm, hb, one_mul]

end bounded_height_framework.gaussian_theta_transformations
