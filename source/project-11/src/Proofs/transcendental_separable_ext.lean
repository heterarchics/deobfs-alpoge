import Proofs.adjoin_valuation_extension

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem adjoin_simple_gen_top (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

open Classical in
private theorem transcendental_separable_intermediate_claim_1 {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) :
    have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
    ∃ e : Option k ≃ place_type_measure_minkowski_constructions k k⟮x⟯, ∀ (c : k) (b : place_type_measure_minkowski_constructions k k⟮x⟯),
      b.to_fin_conversion (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
        (if e (some c) = b then 1 else 0) - (if e none = b then 1 else 0) := by
  have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
  obtain ⟨e, -, he⟩ := algebraically_closed_val_divisor_equiv (adjoin_simple_gen_top (k := k) x)
  refine ⟨e, fun c b => ?_⟩
  rw [← valuation_of_element, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]

private theorem transcendental_separable_intermediate_claim_2 {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) :
    have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
    ∃ e : Option k ≃ place_type_measure_minkowski_constructions k k⟮x⟯, ∀ (c : k) (b : place_type_measure_minkowski_constructions k k⟮x⟯),
      (b.to_fin_conversion (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) < 0 ↔ b = e none) ∧
      (0 < b.to_fin_conversion (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ↔ b = e (some c)) ∧
      (b = e none → b.to_fin_conversion (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = -1) ∧
      (b = e (some c) → b.to_fin_conversion (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1) := by
  have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
  obtain ⟨e, he⟩ := transcendental_separable_intermediate_claim_1 hx
  refine ⟨e, fun c b => ?_⟩
  have ne : e (some c) ≠ e none := fun h => by simpa using e.injective h
  rw [he c b]
  by_cases h1 : e none = b
  · subst h1
    simp [ne]
  · by_cases h2 : e (some c) = b
    · subst h2
      simp [ne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x)
include hx

theorem private_main_claim_field_extensions :
    have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
    ∃! b : place_type_measure_minkowski_constructions k k⟮x⟯, b.to_fin_conversion (AdjoinSimple.gen k x) < 0 ∧ b.to_fin_conversion (AdjoinSimple.gen k x) = -1 := by
  have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
  obtain ⟨e, he⟩ := transcendental_separable_intermediate_claim_2 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  refine ⟨e none, ⟨(h _).1.2 rfl, (h _).2.2.1 rfl⟩, fun b hb => (h b).1.1 hb.1⟩

theorem property_of_valuation_subring (Q : place_type_measure_minkowski_constructions k F) :
    have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
    haveI : Nonempty (place_type_measure_minkowski_constructions k k⟮x⟯) := inferInstance
    ∀ b : place_type_measure_minkowski_constructions k k⟮x⟯, b.to_fin_conversion (AdjoinSimple.gen k x) < 0 →
      ((adjoin_simple_to_algebraic_closure x).project_x Q = b ↔ Q.to_fin_conversion x < 0) := by
  intro _ b hb
  obtain ⟨e, he⟩ := transcendental_separable_intermediate_claim_2 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  have hm := (adjoin_simple_to_algebraic_closure x).valuation_of_map_formula Q (AdjoinSimple.gen k x)
  have hp := (adjoin_simple_to_algebraic_closure x).e_positive Q
  change Q.to_fin_conversion x = _ at hm
  rw [(h b).1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.1 rfl]
    omega
  · intro hQ
    refine (h _).1.1 ?_
    rw [hm] at hQ
    nlinarith

theorem property_of_element_c (c : k) :
    have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
    ∃! b : place_type_measure_minkowski_constructions k k⟮x⟯, 0 < b.to_fin_conversion (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.to_fin_conversion (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1 := by
  have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
  obtain ⟨e, he⟩ := transcendental_separable_intermediate_claim_2 hx
  have h := he c
  refine ⟨e (some c), ⟨(h _).2.1.2 rfl, (h _).2.2.2 rfl⟩, fun b hb => (h b).2.1.1 hb.1⟩

theorem truncated_statement_placeholder (c : k) (Q : place_type_measure_minkowski_constructions k F) :
    have := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
    haveI : Nonempty (place_type_measure_minkowski_constructions k k⟮x⟯) := inferInstance
    ∀ b : place_type_measure_minkowski_constructions k k⟮x⟯, 0 < b.to_fin_conversion (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) →
      ((adjoin_simple_to_algebraic_closure x).project_x Q = b ↔ 0 < Q.to_fin_conversion (x - algebraMap k F c)) := by
  intro _ b hb
  obtain ⟨e, he⟩ := transcendental_separable_intermediate_claim_2 hx
  have h := he c
  have hm := (adjoin_simple_to_algebraic_closure x).valuation_of_map_formula Q (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c)
  have hp := (adjoin_simple_to_algebraic_closure x).e_positive Q
  have hφ : (adjoin_simple_to_algebraic_closure x).φ (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
      x - algebraMap k F c := by
    rw [map_sub]
    rfl
  rw [hφ] at hm
  rw [(h b).2.1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.2 rfl]
    omega
  · intro hQ
    refine (h _).2.1.1 ?_
    rw [hm] at hQ
    nlinarith

end multivariate_polynomial_homogeneous.valuation_trace_derivations
