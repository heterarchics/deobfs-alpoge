import Proofs.hahn_series_valuation_5

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)

variable {k : Type} [Field k] {g : ℕ} {A : Subalgebra k k⸨X⸩}

theorem valuation_scalar_reduction {a b : A} (hb : b ≠ 0) (h : a.1.order = b.1.order) :
    ∃ c : k, a = c • b ∨ a.1.order < (a - c • b).1.order := by
  have hb' : b.1.coeff b.1.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 (by simpa using hb)
  refine ⟨a.1.coeff b.1.order / b.1.coeff b.1.order, or_iff_not_imp_left.2 fun n => ?_⟩
  refine (HahnSeries.le_order_iff_forall (i := a.1.order + 1) fun z => n (sub_eq_zero.1 (Subtype.ext z))).2
    fun i hi => ?_
  rw [Algebra.smul_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ← smul_eq_algebraMap_mul,
    HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
  obtain e | rfl : i < a.1.order ∨ i = b.1.order := by omega
  · rw [HahnSeries.coeff_eq_zero_of_lt_order e, HahnSeries.coeff_eq_zero_of_lt_order (e.trans_eq h), mul_zero, sub_zero]
  · rw [div_mul_cancel₀ _ hb', sub_self]

theorem ideal_sup_degree_top (c : pair_with_step_bound) (h : order_gap_property g A) {I : Ideal A} {f : A} (hf : f ∈ I) (h0 : f ≠ 0) {d : ℕ}
    (hd : 2 * g - f.1.order ≤ d) : I.restrictScalars k ⊔ step_three A d = ⊤ := by
  refine eq_top_iff.2 fun a ha => ?_
  clear ha
  induction hn : (-a.1.order).toNat using Nat.strong_induction_on generalizing a with | _ n ih => ?_
  by_cases ha : -(d : ℤ) ≤ a.1.order
  · exact Submodule.mem_sup_right ha
  obtain ⟨u, hu, e⟩ := order_witnessed_in_subalgebra c h (e := (f.1.order - a.1.order).toNat) (by omega)
  have o : (u * f).1.order = u.1.order + f.1.order := HahnSeries.order_mul (by simpa using hu) (by simpa using h0)
  obtain ⟨t, ht⟩ := valuation_scalar_reduction (a := a) (mul_ne_zero hu h0) (by omega)
  have m : t • (u * f) ∈ I.restrictScalars k ⊔ step_three A d :=
    Submodule.mem_sup_left (Submodule.smul_mem _ t (I.mul_mem_left u hf))
  obtain ht | ht := ht
  · exact ht ▸ m
  · simpa using add_mem (ih _ (by omega) (a - t • (u * f)) rfl) m

private def scaled_j (I : Ideal A) (d : ℕ) : step_three A d →ₗ[k] A ⧸ I :=
  (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict (step_three A d)

private theorem quotient_map_surjective_herbrand_dimension_formula {I : Ideal A} {d : ℕ} (h : I.restrictScalars k ⊔ step_three A d = ⊤) :
    LinearMap.range (scaled_j I d) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h.ge (Submodule.mem_top (x := a)))
  exact ⟨⟨z, hz⟩, by simp [scaled_j, Ideal.Quotient.eq_zero_iff_mem.2 hy]⟩

theorem quotient_finite_dimensional (c : pair_with_step_bound) (h : order_gap_property g A) {I : Ideal A} (hI : I ≠ ⊥) :
    FiniteDimensional k (A ⧸ I) := by
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff I).1 hI
  have := (val_submodule_finite_dimensional c h (2 * g - f.1.order).toNat).1
  exact Module.Finite.of_surjective _ (LinearMap.range_eq_top.1
    (quotient_map_surjective_herbrand_dimension_formula (ideal_sup_degree_top c h hf h0 (Int.self_le_toNat _))))

theorem main_hypothesis_implies_dimension_formula : main_implies_dimension_formula := by
  intro c k _ g d A I W h hI hW hd
  have := quotient_finite_dimensional c h hI
  have := fun d => (val_submodule_finite_dimensional c h d).1
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := scaled_j I (finrank k (A ⧸ I) + g)) (by have := (val_submodule_finite_dimensional c h (finrank k (A ⧸ I) + g)).2.2.1; omega))
  have key := (scaled_j I d).finrank_range_add_finrank_ker
  have e : W = (LinearMap.ker (scaled_j I d)).map (step_three A d).subtype := by
    ext x
    rw [hW]
    exact ⟨fun hx => ⟨⟨x, hx.2⟩, Ideal.Quotient.eq_zero_iff_mem.2 hx.1, rfl⟩,
      fun ⟨y, hy, e⟩ => e ▸ ⟨Ideal.Quotient.eq_zero_iff_mem.1 hy, y.2⟩⟩
  rw [quotient_map_surjective_herbrand_dimension_formula (ideal_sup_degree_top c h (f := f.1) (Ideal.Quotient.eq_zero_iff_mem.1 hf) (by simpa using h0)
    (by have := mem_val_order_iff.1 f.2; omega)), finrank_top, ← Submodule.finrank_map_subtype_eq, ← e] at key
  have := (val_submodule_finite_dimensional c h d).2.2.2 (by omega)
  omega

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
