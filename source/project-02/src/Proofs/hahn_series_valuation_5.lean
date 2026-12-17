import Proofs.subalgebra_dimension_formula
import Proofs.submodule_dim_finiteness

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)

variable {k : Type} [Field k] {g : ℕ} {A : Subalgebra k k⸨X⸩}

private theorem hahn_series_order_lower_bound_iff (d : ℕ) (x : k⸨X⸩) : -(d : ℤ) ≤ x.order ↔ ∀ i < -(d : ℤ), x.coeff i = 0 := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  · exact HahnSeries.le_order_iff_forall h

private theorem hahn_series_smul_fst (a : k) (f : A) : (a • f).1 = a • f.1 := by
  rw [Algebra.smul_def, smul_eq_algebraMap_mul]; rfl

variable (A) in
def step_three (d : ℕ) : Submodule k A where
  carrier := {f | -(d : ℤ) ≤ f.1.order}
  add_mem' ha hb := (hahn_series_order_lower_bound_iff _ _).2 fun i hi => by
    simp [(hahn_series_order_lower_bound_iff _ _).1 ha i hi, (hahn_series_order_lower_bound_iff _ _).1 hb i hi]
  zero_mem' := by simp
  smul_mem' a f hf := (hahn_series_order_lower_bound_iff _ _).2 fun i hi => by
    rw [hahn_series_smul_fst, HahnSeries.coeff_smul, (hahn_series_order_lower_bound_iff _ _).1 hf i hi, smul_zero]

theorem mem_val_order_iff {d : ℕ} {f : A} : f ∈ step_three A d ↔ -(d : ℤ) ≤ f.1.order := Iff.rfl

theorem order_witnessed_in_subalgebra (c : pair_with_step_bound) (h : order_gap_property g A) {e : ℕ} (he : 2 * g ≤ e) :
    ∃ f : A, f ≠ 0 ∧ f.1.order = -e := by
  obtain ⟨C, hC, -, rfl⟩ := (c.height_with_iff.h_order_valuation k g A).1 h.1 h.2
  obtain ⟨h1, h2⟩ := (c.height_with_iff.ring_span_char k g C hC).2.1 e he
  have h0 : (C.f e).coeff (-(e : ℤ)) ≠ 0 := h1 ▸ one_ne_zero
  exact ⟨⟨C.f e, Algebra.subset_adjoin ⟨e, rfl⟩⟩, fun z => h0 (by rw [show C.f e = 0 from Subtype.ext_iff.1 z]; rfl),
    (HahnSeries.order_le_of_coeff_ne_zero h0).antisymm ((hahn_series_order_lower_bound_iff _ _).2 h2)⟩

theorem val_submodule_finite_dimensional (c : pair_with_step_bound) (h : order_gap_property g A) (d : ℕ) : FiniteDimensional k (step_three A d) ∧
    finrank k (step_three A d) ≤ d + 1 ∧ d + 1 ≤ finrank k (step_three A d) + g ∧
      (2 * g ≤ d → finrank k (step_three A d) + g = d + 1) := by
  obtain ⟨h1, h2⟩ := id h
  set G := {k : ℕ | ∀ f ∈ A, f.order ≠ -k} with hG
  have hf := Set.finite_of_encard_eq_coe h2
  have hg : G.ncard = g := by simp [Set.ncard, h2]
  have e : {n : ℤ | ∃ v ∈ step_three A d, v ≠ 0 ∧ (A.val.toAddMonoidHom v).order = n} =
      (fun e : ℕ => -(e : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, frame_derivative_formula, -, rfl⟩
      have := h1 _ v.2
      have frame_derivative_formula := mem_val_order_iff.1 frame_derivative_formula
      have e : -((-v.1.order).toNat : ℤ) = v.1.order := by omega
      exact ⟨_, ⟨Set.mem_Iic.2 (by omega), fun H => H _ v.2 e.symm⟩, e⟩
    · rintro ⟨n, ⟨hn, H⟩, rfl⟩
      obtain ⟨f, hf, e⟩ : ∃ f ∈ A, f.order = -n := by simpa [hG] using H
      obtain rfl | h0 := eq_or_ne f 0
      · exact ⟨1, by simp [mem_val_order_iff], one_ne_zero, by simpa using e⟩
      · exact ⟨⟨f, hf⟩, mem_val_order_iff.2 (e ▸ by simpa using hn), fun z => h0 (Subtype.ext_iff.1 z), e⟩
  obtain ⟨fin, key⟩ := submodule_dim_equals_order_set_cardinality A.val.toAddMonoidHom Subtype.val_injective hahn_series_smul_fst (step_three A d)
    (e ▸ ((Set.finite_Iic d).sdiff).image _)
  rw [e, Set.ncard_image_of_injective _ fun a b => by simp] at key
  have s := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iic d) G (Set.finite_Iic d)
  have := Set.ncard_le_ncard (Set.inter_subset_right (s := Set.Iic d)) hf
  rw [Set.ncard_Iic_nat] at s
  refine ⟨fin, by omega, by omega, fun hd => ?_⟩
  rw [Set.inter_eq_right.2 fun i (hi : i ∈ G) => Set.mem_Iic.2 (le_of_not_ge fun hi' =>
    (order_witnessed_in_subalgebra c h (hd.trans hi')).elim fun f H => hi _ f.2 H.2)] at s
  omega

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
