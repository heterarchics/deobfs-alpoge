module
public import Proofs.valuation_module_bounded_set_eval
public import Proofs.adjoin_valuation_char_p
public import Proofs.valuation_aeval_bounds

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

open Classical in
def indicator_threshold_function (t f : F) : place_type_measure_minkowski_constructions k F → F := fun P => if P.1 t ≤ 1 then 0 else f

theorem indicator_threshold_membership (t f : F) : (indicator_threshold_function t f : place_type_measure_minkowski_constructions k F → F) ∈ valuation_module k F := by
  refine bounded_set_finite_exceedance ?_
  rcases eq_or_ne t 0 with rfl | ht
  · exact Set.finite_empty.subset fun P hP => hP (by simp [indicator_threshold_function])
  · exact (polys_coeff_ne_one_finite (k := k) ht).subset fun P hP h1 => hP (by simp [indicator_threshold_function, h1])

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem indicator_threshold_smul (h t f : F) : h • (indicator_threshold_function t f : place_type_measure_minkowski_constructions k F → F) = indicator_threshold_function t (h * f) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [indicator_threshold_function, hP]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem indicator_threshold_pow (t f : F) {n : ℕ} (hn : n ≠ 0) :
    (indicator_threshold_function t f : place_type_measure_minkowski_constructions k F → F) ^ n = indicator_threshold_function t (f ^ n) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [indicator_threshold_function, hP, hn]

theorem trace_to_remainder_coefficient {t : F} (ht : dual_separation_condition k t) {f : F} {N B : k[X]}
    (hB : B.Monic) (hf : Algebra.trace k⟮t⟯ F f =
      aeval (AdjoinSimple.gen k t) N / aeval (AdjoinSimple.gen k t) B) :
    eval_finite_support_sum k t (indicator_threshold_function t f) = -(N %ₘ B).coeff (B.natDegree - 1) := by
  classical
  let _ : transcendental_extension_class_valuation_derivation_degree k k⟮t⟯ := transcendental_restrict_scalars_finite_dim_applied ht
  set ξ := AdjoinSimple.gen k t with hξ
  have top : k⟮ξ⟯ = ⊤ := (lift_inj _ _).1 (by rw [lift_adjoin_simple, lift_top]; rfl)
  obtain ⟨e, e1, e2⟩ := algebraically_closed_val_divisor_equiv top
  have pole : ∀ b : place_type_measure_minkowski_constructions k k⟮t⟯, ¬ b.1 ξ ≤ 1 ↔ b = e none := by
    intro b
    obtain ⟨o, rfl⟩ := e.surjective b
    cases o with
    | none => simp only [iff_true]; rw [← place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg, e1]; omega
    | some a =>
      have kernel_nonzero : e (some a) ≠ e none := by simp
      have h0 := congrArg (fun D : derivation_structure_standard_etale_charts k k⟮t⟯ => D (e (some a))) (e2 0)
      simp [valuation_of_element] at h0
      simp only [kernel_nonzero, iff_false, not_not]
      rw [← place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg, h0, Finsupp.single_apply]
      split_ifs <;> omega
  have over_field : ∀ Q : place_type_measure_minkowski_constructions k F, (adjoin_simple_to_algebraic_closure t).project_x Q = e none ↔ ¬ Q.1 t ≤ 1 := by
    intro Q
    rw [← pole, ← (over_pullback_exists (adjoin_simple_to_algebraic_closure t) Q ξ)]
    rfl
  have hsum := trivial_instance_under_hypothesis ht f (e none)
  rw [hf, valuation_quotient_coefficient (adjoin_simple_gen_transcendental_separable ht) e1 N hB] at hsum
  rw [← hsum, eval_finite_support_sum]
  refine finsum_congr fun Q => ?_
  rw [finsum_eq_if, indicator_threshold_function]
  by_cases h : Q.1 t ≤ 1
  · have h' : ¬ (adjoin_simple_to_algebraic_closure t).project_x Q = e none := fun e => (over_field Q).1 e h
    simp only [h, h', ↓reduceIte]
    simpa using smul_linear_char_p_frobenius_coefficients ht Q 0 0
  · simp only [h, (over_field Q).2 h, ↓reduceIte]

theorem trace_coefficient_identity {x t : F} (hx : dual_separation_condition k x) (ht : dual_separation_condition k t) {f : F} {Q : k[X]}
    (hf : Algebra.trace k⟮t⟯ F f = aeval (AdjoinSimple.gen k t) Q) (n : ℕ) :
    eval_finite_support_sum k x (indicator_threshold_function t (f * (t ^ (n + 1))⁻¹ * dual_derivation k x t)) = -Q.coeff n := by
  have e1 : (indicator_threshold_function t (f * (t ^ (n + 1))⁻¹ * dual_derivation k x t) : place_type_measure_minkowski_constructions k F → F) =
      dual_derivation k x t • (indicator_threshold_function t (f * (t ^ (n + 1))⁻¹) : place_type_measure_minkowski_constructions k F → F) := by
    rw [indicator_threshold_smul, mul_comm (dual_derivation k x t)]
  rw [e1, ← derivation_change_base_point hx ht]
  have hB : ((X : k[X]) ^ (n + 1)).Monic := monic_X_pow _
  have tr : Algebra.trace k⟮t⟯ F (f * (t ^ (n + 1))⁻¹) =
      aeval (AdjoinSimple.gen k t) Q / aeval (AdjoinSimple.gen k t) ((X : k[X]) ^ (n + 1)) := by
    have h1 : (t ^ (n + 1))⁻¹ = algebraMap k⟮t⟯ F ((AdjoinSimple.gen k t ^ (n + 1))⁻¹) := by
      rw [map_inv₀, map_pow, AdjoinSimple.algebraMap_gen]
    rw [h1, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, hf, smul_eq_mul, aeval_X_pow,
      div_eq_inv_mul]
  rw [trace_to_remainder_coefficient ht hB tr, natDegree_X_pow, Nat.add_sub_cancel]
  congr 1
  conv_rhs => rw [← modByMonic_add_div Q ((X : k[X]) ^ (n + 1))]
  rw [coeff_add, coeff_X_pow_mul']
  simp

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
