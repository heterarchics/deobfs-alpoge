import Proofs.transcendence_valuation_lift
import Proofs.kaehler_differential_jacobian

noncomputable section

namespace bounded_height_framework.transcendence_schanuel

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds

namespace transcendental_element_properties

theorem exists_B_matching_F : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (t : K),
    Transcendental ℚ t ∧ IntermediateField.adjoin ℚ {t} = ⊤ := by
  have key : ∀ {K : Type} [Field K] [CharZero K] (inst : Algebra ℚ K) (t : K),
      @Transcendental ℚ K _ _ inst t → @IntermediateField.adjoin ℚ _ K _ inst {t} = ⊤ →
      ∃ (L : Type) (_ : Field L) (_ : CharZero L) (s : L),
        Transcendental ℚ s ∧ IntermediateField.adjoin ℚ {s} = ⊤ := by
    intro K _ _ inst t h₁ h₂
    obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    exact ⟨K, _, _, t, h₁, h₂⟩
  exact key (K := RatFunc ℚ) _ RatFunc.X RatFunc.transcendental_X RatFunc.adjoin_X

def mv_poly_complexity {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs

theorem mono_algebraic_independence_bounding_2 {σ : Type} {g : ℕ} (P : MvPolynomial σ ℤ) (h : mv_poly_complexity P ≤ g) : main_estimates_and_descent g P :=
  ⟨(Nat.le_add_right _ _).trans h,
    (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos h))⟩

theorem aeval_two_var_decomposition_transcendental_element_properties {R : Type} [CommRing R] (f : MvPolynomial (Fin 2) ℤ) (r : R) :
    aeval (![1, r] : Fin 2 → R) f = Polynomial.aeval r (aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℤ) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

variable {K : Type} [Field K] [CharZero K] {t : K}

theorem evaluation_ratio_identity (ht : Transcendental ℚ t) (F : Type) [Field F] (s : F) :
    val_in_adjoin (![1, t] : Fin 2 → K) ![1, s] := by
  intro f hf
  have t_le_z : Transcendental ℤ t := fun h => ht (h.extendScalars (algebraMap ℤ ℚ).injective_int)
  have h₀ : aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℤ) f = 0 := by
    by_contra kernel_nonzero
    exact t_le_z ⟨_, kernel_nonzero, (aeval_two_var_decomposition_transcendental_element_properties f t).symm.trans hf⟩
  rw [aeval_two_var_decomposition_transcendental_element_properties f s, h₀, map_zero]

theorem transcendental_ne_zero_rational_function_field_basics (ht : Transcendental ℚ t) : t ≠ 0 :=
  fun h => ht (h ▸ isAlgebraic_zero)

theorem transcendental_minus_one_ne_zero (ht : Transcendental ℚ t) : t - 1 ≠ 0 :=
  fun h => ht (by rw [sub_eq_zero.1 h]; exact isAlgebraic_one)

theorem transcendental_t_div_t_minus_one (ht : Transcendental ℚ t) : Transcendental ℚ (t / (t - 1)) := by
  intro h
  have h₁ := transcendental_minus_one_ne_zero ht
  have hu : t / (t - 1) - 1 = (t - 1)⁻¹ := by field_simp; ring
  have e : t = t / (t - 1) / (t / (t - 1) - 1) := by rw [hu, div_inv_eq_mul, div_mul_cancel₀ _ h₁]
  exact ht (by rw [e, div_eq_mul_inv]; exact h.mul (h.sub isAlgebraic_one).inv)

theorem pair_gives_transcendence_basis (ht : Transcendental ℚ t) (top : IntermediateField.adjoin ℚ {t} = ⊤) :
    IsTranscendenceBasis ℚ (fun _ : Fin 1 => t) := by
  have hind : AlgebraicIndependent ℚ (fun _ : Fin 1 => t) := algebraicIndependent_unique_type_iff.2 ht
  rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top,
    Set.range_const, top]
  infer_instance

theorem adjoin_pair_is_top (top : IntermediateField.adjoin ℚ {t} = ⊤) :
    IntermediateField.adjoin ℚ (Set.range (![1, t] : Fin 2 → K)) = ⊤ := by
  rw [eq_top_iff, ← top]
  exact IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩)

theorem unit_has_valuation_one_genericity_wronskian_valuation (O : ValuationSubring K) (ht₀ : t ≠ 0)
    (h : main_multivariable_approximation.cone_bound_implication_chain.bounded_evaluation_condition_cone_bound_implication_chain (fun j : Fin 1 => map (algebraMap ℤ ℚ)
      ((![X 0 * X 1 * (X 1 - X 0)] : Fin 1 → MvPolynomial (Fin 2) ℤ) j)) 3 (![1, t] : Fin 2 → K) O) :
    O.valuation t = 1 ∧ O.valuation (t - 1) = 1 := by
  by_cases hmem : t ∈ O
  · obtain ⟨l, hl⟩ := h 0 (by simp) fun i => by fin_cases i <;> simp [hmem]
    have hl' : 1 ≤ O.valuation t * O.valuation (t - 1) := by
      rw [← map_mul]
      convert hl using 2
      simp
    have a := (O.valuation_le_one_iff t).2 hmem
    have b := (O.valuation_le_one_iff (t - 1)).2 (O.sub_mem hmem O.one_mem)
    exact ⟨le_antisymm a (hl'.trans (mul_le_of_le_one_right' b)),
      le_antisymm b (hl'.trans (mul_le_of_le_one_left' a))⟩
  · have fatou_component : 1 < O.valuation t := lt_of_not_ge fun h' => hmem ((O.valuation_le_one_iff t).1 h')
    have hinv : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left hmem
    obtain ⟨l, hl⟩ := h 1 (by simpa using ht₀) fun i => by
      fin_cases i
      · simpa using hinv
      · simp [ht₀]
    have hl' : 1 ≤ O.valuation (t⁻¹ * (1 - t⁻¹)) := by
      convert hl using 2
      simp
      field_simp
    have hs : O.valuation t⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hinv) fun he => ?_
      have e := map_mul O.valuation t⁻¹ t
      rw [inv_mul_cancel₀ ht₀, map_one, he, one_mul] at e
      exact fatou_component.ne e
    have hb := (O.valuation_le_one_iff (1 - t⁻¹)).2 (O.sub_mem O.one_mem hinv)
    rw [map_mul] at hl'
    exact absurd (hl'.trans (mul_le_of_le_one_right' hb)) (not_le.2 hs)

end transcendental_element_properties

open transcendental_element_properties in
theorem lift_preserves_bounded_linear_property_transcendence_schanuel : lift_preserves_target_property := by
  intro dual
  obtain ⟨K, _, _, t, ht, top⟩ := exists_B_matching_F
  have basis := pair_gives_transcendence_basis ht top
  obtain ⟨δ, hδ⟩ := (dual K 1 _ basis).1
  have ht₀ := transcendental_ne_zero_rational_function_field_basics ht
  have ht₁ := transcendental_minus_one_ne_zero ht
  let z : Fin 2 → K := ![t, t - 1]
  let ω : Fin 2 → tensor_exterior_power ℚ K 1 1 := fun i => ∑ _a : Fin 1, ((1 : K) / ∏ _e : Fin 1, ∏ _l : Fin 1, z i) •
    PiTensorProduct.tprod K (fun _ : Fin 1 => kaehler_differential_wedge ℚ 1 (fun _ : Fin 1 => z i))
  let W : tensor_exterior_power ℚ K 1 1 := PiTensorProduct.tprod K (fun _ : Fin 1 => kaehler_differential_wedge ℚ 1 (fun _ : Fin 1 => t))
  have hD : kaehler_differential_wedge ℚ 1 (fun _ : Fin 1 => t - 1) = kaehler_differential_wedge ℚ 1 (fun _ : Fin 1 => t) := by simp [kaehler_differential_wedge]
  have h_extra_60 : ω 0 = (1 / t) • W := by simp [ω, z, W]
  have hω₁ : ω 1 = (1 / (t - 1)) • W := by simp [ω, z, W, hD]
  have h₀₀ : δ 0 t = 1 := by simpa using hδ 0 0
  have hW : schneider_transcendence_height.kahler_diff_algebraic_independence.apply_derivations_map 1 (fun _ : Fin 1 => δ 0) W = 1 := by
    simp [W, schneider_transcendence_height.kahler_diff_algebraic_independence.derivation_wedge_tprod_eval, schneider_transcendence_height.kahler_diff_algebraic_independence.det_lifted_derivations_eval, Matrix.det_unique, h₀₀]
  have kernel_nonzero : ω 0 ≠ 0 := fun h => by
    have e := congrArg (schneider_transcendence_height.kahler_diff_algebraic_independence.apply_derivations_map 1 (fun _ : Fin 1 => δ 0)) h
    rw [h_extra_60, map_smul, hW, map_zero, smul_eq_mul, mul_one] at e
    simp [ht₀] at e
  refine ⟨2 + mv_poly_complexity (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) ℤ)
      + mv_poly_complexity (X none - 1 : MvPolynomial (Option (Fin 1)) ℤ)
      + mv_poly_complexity (X none - X (some 0) : MvPolynomial (Option (Fin 1)) ℤ),
    ⟨K, 1, ![1, t], fun _ => 1, δ, rfl, adjoin_pair_is_top top, basis, fun i j => hδ i j⟩, rfl,
    ⟨by omega, fun j => ?_, fun i => i.elim0⟩, fun b => ?_, ?_, ⟨⟨_, basis⟩, 1, ω, ⟨kernel_nonzero, fun _ => t / (t - 1),
      algebraicIndependent_unique_type_iff.2 (transcendental_t_div_t_minus_one ht), fun i => ?_⟩, fun i O _ => ?_⟩,
    evaluation_ratio_identity ht⟩
  · fin_cases j
    refine ⟨?_, mono_algebraic_independence_bounding_2 _ (by simp only [Matrix.cons_val_fin_one]; omega)⟩
    exact ((isHomogeneous_X (R := ℤ) (0 : Fin 2)).mul (isHomogeneous_X (R := ℤ) 1)).mul
      ((isHomogeneous_X (R := ℤ) 1).sub (isHomogeneous_X (R := ℤ) 0))
  · fin_cases b
    · refine ⟨X none - 1, fun h => ?_, mono_algebraic_independence_bounding_2 _ (by omega), by simp⟩
      simpa using congrArg (aeval fun _ : Option (Fin 1) => (0 : ℚ)) h
    · refine ⟨X none - X (some 0), fun h => ?_, mono_algebraic_independence_bounding_2 _ (by omega), by simp⟩
      simpa using congrArg (aeval fun o : Option (Fin 1) => o.elim (1 : ℚ) fun _ => 0) h
  · show aeval (![1, t] : Fin 2 → K) (X 0 * X 1 * (X 1 - X 0)) ≠ 0
    simpa [sub_eq_zero] using mul_ne_zero ht₀ ht₁
  · fin_cases i
    show ω 1 = (t / (t - 1)) • ω 0
    rw [hω₁, h_extra_60, smul_smul]
    congr 1
    field_simp
  · have hz : z i ≠ 0 := by fin_cases i <;> simpa [z]
    refine ⟨1, fun _ => 1, fun _ _ _ => z i, fun _ => O.one_mem, fun _ _ _ => ⟨hz, fun hb => ?_⟩, rfl⟩
    obtain ⟨h₀, h₁⟩ := unit_has_valuation_one_genericity_wronskian_valuation O ht₀ hb
    fin_cases i
    exacts [h₀, h₁]

end bounded_height_framework.transcendence_schanuel
