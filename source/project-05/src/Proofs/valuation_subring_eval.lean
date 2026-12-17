module
public import Proofs.alg_indep_conditions

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.adelic_transcendence_setup

variable {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}

private theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {L : Type} [Field L] {σ : Type} (O : ValuationSubring L) (y : σ → L)
    (hy : ∀ i, y i ∈ O) (p : MvPolynomial σ ℤ) : aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

private theorem valuation_one_implies_unit_in_subring {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (h : O.valuation c = 1) : c ≠ 0 ∧ c ∈ O ∧ c⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff c).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    rw [map_zero] at h
    exact zero_ne_one h
  · rw [map_inv₀, h, inv_one]

private theorem field_fraction_power_rewrite {L : Type} [Field L] (a x J J' : L) (hx : x ≠ 0) (left_kernel_of_one_minus_eps : J ≠ 0)
    (hJ' : J' ≠ 0) :
    a / (x ^ k * J ^ m) = a / (x ^ k * J' ^ m) * (J' / J) ^ m := by
  rw [div_pow]
  field_simp

theorem valuation_ge_one_if_inverse_in_subring_valuation_approximation_bounds_3 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

theorem valuation_eq_one_if_unit_in_subring {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c ∈ O) (h' : c⁻¹ ∈ O) : O.valuation c = 1 :=
  le_antisymm ((O.valuation_le_one_iff c).2 h) (valuation_ge_one_if_inverse_in_subring_valuation_approximation_bounds_3 O hc h')

theorem exists_nonvanishing_composition_valuation_approximation_bounds_3 (hF : valuation_subring_divisibility_condition P m k u f) :
    ∃ I : Fin P.n → Fin t, P.determinant_ratio (u ∘ I) ≠ 0 := by
  obtain ⟨I, hI, -⟩ :=
    hF ⊤ 0 (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
  exact ⟨I, hI⟩

theorem ratio_in_valuation_subring_valuation_approximation_bounds_3 (hF : valuation_subring_divisibility_condition P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O)
    (I : Fin P.n → Fin t) (hI0 : P.determinant_ratio (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, P.determinant_ratio (u ∘ I') ≠ 0 →
      P.determinant_ratio (u ∘ I') / P.determinant_ratio (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m) ∈ O := by
  obtain ⟨I', hI', hf, -⟩ := hF O b hQ hb
  rw [field_fraction_power_rewrite _ _ _ _ (P.x_ne b) hI0 hI']
  exact mul_mem (hf i) (pow_mem (hI I' hI') m)

theorem ratio_in_subring_or_unit_exists (hF : valuation_subring_divisibility_condition P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (I : Fin P.n → Fin t) (hI0 : P.determinant_ratio (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.determinant_ratio (u ∘ I') ≠ 0 →
      P.determinant_ratio (u ∘ I') / P.determinant_ratio (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m) ∈ O ∨
      ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', hf, hu⟩ := hF O b hQ hb
  have boolean_component_weight := hu ⟨j, valuation_eq_one_if_unit_in_subring O hj0 (aeval_in_valuation_subring_mv_poly_coefficient_bounds O _ hb _) hj⟩
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ l, I' l ∈ U
  · left
    rw [field_fraction_power_rewrite _ _ _ _ (P.x_ne b) hI0 hI']
    exact mul_mem (hf i) (pow_mem (hI I' cubic_diophantine_bound_for_helper_fn hI') m)
  · push Not at cubic_diophantine_bound_for_helper_fn
    obtain ⟨l, hl⟩ := cubic_diophantine_bound_for_helper_fn
    exact Or.inr ⟨I' l, hl, valuation_one_implies_unit_in_subring O (boolean_component_weight l)⟩

theorem unit_exists_outside_set (hF : valuation_subring_divisibility_condition P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.determinant_ratio (u ∘ I) = 0) :
    ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', -, hu⟩ := hF O b hQ hb
  have boolean_component_weight := hu ⟨j, valuation_eq_one_if_unit_in_subring O hj0 (aeval_in_valuation_subring_mv_poly_coefficient_bounds O _ hb _) hj⟩
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ l, I' l ∈ U
  · exact absurd (hU I' cubic_diophantine_bound_for_helper_fn) hI'
  · push Not at cubic_diophantine_bound_for_helper_fn
    obtain ⟨l, hl⟩ := cubic_diophantine_bound_for_helper_fn
    exact ⟨I' l, hl, valuation_one_implies_unit_in_subring O (boolean_component_weight l)⟩

end bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
