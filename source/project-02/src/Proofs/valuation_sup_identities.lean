import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree.finset_size_valuation_identities

open reduced_basis_valuation IntermediateField
open scoped NNReal Pointwise Classical

variable {K : Type} [Field K]

theorem sup_mul_distributes (w : K → ℝ≥0) (hmul : ∀ x y, w (x * y) = w x * w y) (A B : Finset K) :
    (A * B).sup w = A.sup w * B.sup w := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    rw [hmul]
    exact mul_le_mul' (Finset.le_sup ha) (Finset.le_sup hb)
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    obtain ⟨a, ha, idempotent_commutes_with_a⟩ := Finset.exists_mem_eq_sup A hA w
    obtain ⟨b, hb, matrix_dim⟩ := Finset.exists_mem_eq_sup B hB w
    rw [idempotent_commutes_with_a, matrix_dim, ← hmul]
    exact Finset.le_sup (Finset.mul_mem_mul ha hb)

theorem sup_pow_eq_sup_pow (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) (A : Finset K) :
    ∀ n : ℕ, (A ^ n).sup w = A.sup w ^ n
  | 0 => by simp [h1]
  | n + 1 => by rw [pow_succ, sup_mul_distributes w hmul, sup_pow_eq_sup_pow w h1 hmul A n, pow_succ]

omit [Field K] in
theorem size_eq_sup_when_ge_one (w : K → ℝ≥0) (A : Finset K) (h : 1 ≤ A.sup w) : definable_field_height_frame.size w A = A.sup w :=
  sup_eq_right.mpr h

theorem sup_det_at_least_one (w : K → ℝ≥0) (h1 : w 1 = 1) {A : Finset K} (h : (1 : K) ∈ A) : 1 ≤ A.sup w :=
  h1 ▸ Finset.le_sup h

theorem inverse_mul_contains_one {S : Finset K} {s : K} (hs : s ∈ S) (h0 : s ≠ 0) : (1 : K) ∈ {s⁻¹} * S := by
  simpa [inv_mul_cancel₀ h0] using Finset.mul_mem_mul (Finset.mem_singleton_self s⁻¹) hs

theorem admissible_value_eq_sup {Ω : Type} [Field Ω] (i : K →+* Ω) (b : Valuation Ω ℝ≥0) (A : Finset K)
    (hA : A.Nonempty) : valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b⟩ A = ((A.sup fun a => b (i a) : ℝ≥0) : ℝ) := by
  obtain ⟨y, hy, eval_mv_poly_map⟩ := Finset.exists_mem_eq_sup A hA fun a => b (i a)
  have : Nonempty A := ⟨⟨y, hy⟩⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    show ((b (i a) : ℝ≥0) : ℝ) ≤ _
    exact_mod_cast Finset.le_sup (f := fun a => b (i a)) a.2
  · rw [eval_mv_poly_map]
    exact le_ciSup (f := fun a : A => (valuation_to_absolute_value_valuation_norm_height_bounds b) (i a)) (Set.finite_range _).bddAbove ⟨y, hy⟩

theorem valuation_trivial_on_rationals_finset_size_valuation_identities [CharZero K] {β : Valuation K ℝ≥0} (hβ : valuation_trivial_on_base_valuation_implication_chain_2 β) (c : ℚ) (hc : c ≠ 0) :
    β (algebraMap ℚ K c) = 1 := by
  have hint : ∀ z : ℤ, z ≠ 0 → β (z : K) = 1 := by
    intro z hz
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · rw [Int.cast_natCast]
      exact hβ k (by exact_mod_cast hz)
    · rw [Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
      exact hβ k (by rintro rfl; simp at hz)
  rw [eq_ratCast, Rat.cast_def, map_div₀, hint _ (Rat.num_ne_zero.mpr hc), hβ _ c.den_nz, div_one]

theorem size_pow_bound (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) {A : Finset K}
    (hA : (1 : K) ∈ A) (m : ℕ) : definable_field_height_frame.size w (A ^ m) = definable_field_height_frame.size w A ^ m := by
  have a1 := sup_det_at_least_one w h1 hA
  have hP : 1 ≤ (A ^ m).sup w := by
    rw [sup_pow_eq_sup_pow w h1 hmul]
    exact one_le_pow₀ a1
  rw [size_eq_sup_when_ge_one w _ hP, size_eq_sup_when_ge_one w A a1, sup_pow_eq_sup_pow w h1 hmul]

theorem size_mul_pow_eq_size_mul (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    definable_field_height_frame.size w (A ^ m * B) = definable_field_height_frame.size w A ^ m * definable_field_height_frame.size w B := by
  have a1 := sup_det_at_least_one w h1 hA
  have exponential_size_bound := sup_det_at_least_one w h1 hB
  have hP : 1 ≤ (A ^ m * B).sup w := by
    rw [sup_mul_distributes w hmul, sup_pow_eq_sup_pow w h1 hmul]
    exact one_le_mul (one_le_pow₀ a1) exponential_size_bound
  rw [size_eq_sup_when_ge_one w _ hP, size_eq_sup_when_ge_one w A a1, size_eq_sup_when_ge_one w B exponential_size_bound, sup_mul_distributes w hmul, sup_pow_eq_sup_pow w h1 hmul]

omit [Field K] in
theorem sz_pos (w : K → ℝ≥0) (A : Finset K) : 0 < (definable_field_height_frame.size w A : ℝ) := by
  have : (1 : ℝ≥0) ≤ definable_field_height_frame.size w A := le_sup_left
  exact_mod_cast zero_lt_one.trans_le this

theorem log_size_pow_eq_mul_log (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A : Finset K} (hA : (1 : K) ∈ A) (m : ℕ) :
    Real.log (definable_field_height_frame.size w (A ^ m)) = m * Real.log (definable_field_height_frame.size w A) := by
  rw [size_pow_bound w h1 hmul hA m, NNReal.coe_pow, Real.log_pow]

theorem log_size_mul_pow_eq_add (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    Real.log (definable_field_height_frame.size w (A ^ m * B)) =
      m * Real.log (definable_field_height_frame.size w A) + Real.log (definable_field_height_frame.size w B) := by
  rw [size_mul_pow_eq_size_mul w h1 hmul hA hB m, NNReal.coe_mul, NNReal.coe_pow,
    Real.log_mul (pow_ne_zero _ (sz_pos w A).ne') (sz_pos w B).ne', Real.log_pow]

section Base

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem log_size_is_admissible (hM : local_existence_statement) (hB : transcendental_extension_setup L τ) (i : K →+* Ω) {A : Finset K} (hA : (1 : K) ∈ A) :
    finite_dg_structure fun b : ring_hom_data L τ => Real.log (definable_field_height_frame.size (fun a => b.1 (i a)) A) := by
  have hs := ((hM K L Ω τ hB i).2 A 1 hA one_ne_zero).1
  have e : (fun b : ring_hom_data L τ => Real.log (definable_field_height_frame.size (fun a => b.1 (i a)) A)) =
      fun b : ring_hom_data L τ => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ A) := by
    funext b
    rw [admissible_value_eq_sup i b.1 A ⟨1, hA⟩, size_eq_sup_when_ge_one _ A (sup_det_at_least_one _ (by simp) hA)]
  rw [e]
  exact hs

theorem integral_affine_linearity (hA : combined_axioms_bundle) (hB : transcendental_extension_setup L τ) (c : ℝ) {φ ψ : ring_hom_data L τ → ℝ} (hφ : finite_dg_structure φ)
    (hψ : finite_dg_structure ψ) : step_mean (fun b => c * φ b + ψ b) = c * step_mean φ + step_mean ψ := by
  have diophantine_approximation_property_matrix_quadratic_form_bounds := hA.mean L Ω τ hB
  have hs : finite_dg_structure (c • φ) := diophantine_approximation_property_matrix_quadratic_form_bounds.map₂ (fun x _ => c * x) φ φ (by simp) hφ hφ
  have e : (fun b => c * φ b + ψ b) = c • φ + ψ := rfl
  rw [e, diophantine_approximation_property_matrix_quadratic_form_bounds.integral_axioms_2.add _ _ hs hψ, diophantine_approximation_property_matrix_quadratic_form_bounds.integral_axioms_2.smul c φ hφ]

theorem mass_smul (hA : combined_axioms_bundle) (hB : transcendental_extension_setup L τ) (c : ℝ) {φ : ring_hom_data L τ → ℝ} (hφ : finite_dg_structure φ) :
    step_mean (fun b => c * φ b) = c * step_mean φ :=
  (hA.mean L Ω τ hB).integral_axioms_2.smul c φ hφ

end Base

end bounded_height_framework.scheme_height_bounds.binary_tree.finset_size_valuation_identities

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open reduced_basis_valuation IntermediateField finset_size_valuation_identities
open scoped NNReal Pointwise Classical

theorem three_hypotheses_imply_opaque_result : three_hypotheses_dual_height_result := by
  rintro hA hD - hM K _ _ _ S T H m identity_in_h ⟨s, hs, hs0⟩ ⟨t, ht, height_of_finite_family_nonneg⟩ halg h_sieve_weight
  refine (fun hex => ?_) (hD ℚ K ((({s⁻¹} : Finset K) * S) ^ m * H) ((({t⁻¹} : Finset K) * T) ^ m) H
    ({t⁻¹} * T) 1 one_pos halg ?_)
  · obtain ⟨n, f, hf, hdom⟩ := hex
    refine ⟨f * s ^ (m * n) / t ^ (m * n + 1), n,
      div_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs0)) (pow_ne_zero _ height_of_finite_family_nonneg), ?_⟩
    intro β hβ x hx
    have key := hdom β (valuation_trivial_on_rationals_finset_size_valuation_identities hβ)
    have period_matrix_col0 : β 1 = 1 := map_one β
    have equiv_gamma_in_lie_algebra : ∀ x y, β (x * y) = β x * β y := map_mul β
    have ha : β s ≠ 0 := (Valuation.ne_zero_iff β).mpr hs0
    have C_times_plus_T_pow : (({s⁻¹} : Finset K) * S).sup β = (β s)⁻¹ * S.sup β := by
      rw [sup_mul_distributes _ equiv_gamma_in_lie_algebra, Finset.sup_singleton, map_inv₀]
    have eT : (({t⁻¹} : Finset K) * T).sup β = (β t)⁻¹ * T.sup β := by
      rw [sup_mul_distributes _ equiv_gamma_in_lie_algebra, Finset.sup_singleton, map_inv₀]
    have hS1 : 1 ≤ (({s⁻¹} : Finset K) * S).sup β := sup_det_at_least_one _ period_matrix_col0 (inverse_mul_contains_one hs hs0)
    have one_le_h : 1 ≤ H.sup β := sup_det_at_least_one _ period_matrix_col0 identity_in_h
    have F_a_relation : β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β) ≤
        (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by
      have nonvanishing_product_lambda_action_and_filtration : definable_field_height_frame.size β ((({s⁻¹} : Finset K) * S) ^ m * H) =
          ((β s)⁻¹ * S.sup β) ^ m * H.sup β := by
        rw [size_eq_sup_when_ge_one _ _ (by rw [sup_mul_distributes _ equiv_gamma_in_lie_algebra, sup_pow_eq_sup_pow _ period_matrix_col0 equiv_gamma_in_lie_algebra]; exact one_le_mul (one_le_pow₀ hS1) one_le_h),
          sup_mul_distributes _ equiv_gamma_in_lie_algebra, sup_pow_eq_sup_pow _ period_matrix_col0 equiv_gamma_in_lie_algebra, C_times_plus_T_pow]
      have s_eq_lam : ((β t)⁻¹ * T.sup β) ^ m ≤ definable_field_height_frame.size β ((({t⁻¹} : Finset K) * T) ^ m) := by
        rw [← eT, ← sup_pow_eq_sup_pow _ period_matrix_col0 equiv_gamma_in_lie_algebra]
        exact le_sup_right
      have zmod_q_independence : (β t)⁻¹ * T.sup β ≤ definable_field_height_frame.size β (({t⁻¹} : Finset K) * T) := by
        rw [← eT]
        exact le_sup_right
      rw [← nonvanishing_product_lambda_action_and_filtration]
      refine le_trans ?_ key
      gcongr
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    rw [Finset.mem_singleton.mp hu]
    have kernel_nonzero : (S ^ (m * n) * H ^ n).Nonempty :=
      (Finset.Nonempty.pow ⟨s, hs⟩).mul (Finset.Nonempty.pow ⟨1, identity_in_h⟩)
    obtain ⟨z, hz, int_mv_polynomial_eval⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero β
    refine ⟨z, hz, ?_⟩
    rw [← int_mv_polynomial_eval, sup_mul_distributes _ equiv_gamma_in_lie_algebra, sup_pow_eq_sup_pow _ period_matrix_col0 equiv_gamma_in_lie_algebra, sup_pow_eq_sup_pow _ period_matrix_col0 equiv_gamma_in_lie_algebra]
    have hy' : β y ≤ T.sup β ^ (m * n + 1) := by
      rw [← sup_pow_eq_sup_pow _ period_matrix_col0 equiv_gamma_in_lie_algebra]
      exact Finset.le_sup hy
    rw [map_mul, map_div₀, map_mul, map_pow, map_pow]
    calc β f * β s ^ (m * n) / β t ^ (m * n + 1) * β y
        ≤ β f * β s ^ (m * n) / β t ^ (m * n + 1) * T.sup β ^ (m * n + 1) := by gcongr
      _ = β s ^ (m * n) * (β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β)) := by
          rw [← pow_mul, div_eq_mul_inv, ← inv_pow]
          ring
      _ ≤ β s ^ (m * n) * (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by gcongr
      _ = S.sup β ^ (m * n) * H.sup β ^ n := by
          rw [mul_pow, ← pow_mul, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha,
            one_pow, one_mul]
  · intro L Ω _ _ _ τ hB i _
    have period_matrix_col0 : ∀ b : ring_hom_data L τ, b.1 (i 1) = 1 := fun b => by simp
    have equiv_gamma_in_lie_algebra : ∀ (b : ring_hom_data L τ) x y, b.1 (i (x * y)) = b.1 (i x) * b.1 (i y) := fun b x y => by simp
    have hS' := inverse_mul_contains_one hs hs0
    have hT' := inverse_mul_contains_one ht height_of_finite_family_nonneg
    have C_times_plus_T_pow := ((hM K L Ω τ hB i).2 S s hs hs0).2
    have eT := ((hM K L Ω τ hB i).2 T t ht height_of_finite_family_nonneg).2
    have hcmp := h_sieve_weight L Ω τ hB i
    rw [C_times_plus_T_pow, eT] at hcmp
    have nonvanishing_product_lambda_action_and_filtration : definable_field_height_frame.ht L τ i ((({s⁻¹} : Finset K) * S) ^ m * H) =
        m * definable_field_height_frame.ht L τ i ({s⁻¹} * S) + definable_field_height_frame.ht L τ i H := by
      unfold definable_field_height_frame.ht
      rw [← integral_affine_linearity hA hB _ (log_size_is_admissible hM hB i hS') (log_size_is_admissible hM hB i identity_in_h)]
      congr 1
      funext b
      exact log_size_mul_pow_eq_add _ (period_matrix_col0 b) (equiv_gamma_in_lie_algebra b) hS' identity_in_h m
    have denominator_bound_bound_expression_positivity : definable_field_height_frame.ht L τ i ((({t⁻¹} : Finset K) * T) ^ m) = m * definable_field_height_frame.ht L τ i ({t⁻¹} * T) := by
      unfold definable_field_height_frame.ht
      rw [← mass_smul hA hB _ (log_size_is_admissible hM hB i hT')]
      congr 1
      funext b
      exact log_size_pow_eq_mul_log _ (period_matrix_col0 b) (equiv_gamma_in_lie_algebra b) hT' m
    rw [nonvanishing_product_lambda_action_and_filtration, denominator_bound_bound_expression_positivity]
    nlinarith [mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg (α := ℝ) m)]

end bounded_height_framework.scheme_height_bounds.binary_tree
