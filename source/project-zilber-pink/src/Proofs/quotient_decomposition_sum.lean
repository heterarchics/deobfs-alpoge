import Mathlib

namespace invariant_function_structure.mellin_transform_zeta.mf_from_embedding_finsupp

open Complex MeasureTheory

private lemma quotient_representative_minus_element_in_subgroup {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    ((a - Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) ∈ M := by
  have h1 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ)) :
      Λ ⧸ M.addSubgroupOf Λ) = QuotientAddGroup.mk a := Quotient.out_eq _
  rw [QuotientAddGroup.eq] at h1
  rw [← AddSubgroup.mem_addSubgroupOf]
  convert h1 using 1
  abel

private lemma quotient_out_add_subgroup_element_eq_original {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (m_le_lambda : M ≤ Λ)
    (r : Λ ⧸ M.addSubgroupOf Λ) (m : M) :
    (QuotientAddGroup.mk (Quotient.out r + ⟨(m : G), m_le_lambda m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) = r := by
  rw [QuotientAddGroup.mk_add]
  have h0 : (QuotientAddGroup.mk (⟨(m : G), m_le_lambda m.2⟩ : Λ) : Λ ⧸ M.addSubgroupOf Λ) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact m.2
  rw [h0, add_zero]
  exact Quotient.out_eq r

private noncomputable def quotient_decomposition_map {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M :=
  (QuotientAddGroup.mk a, ⟨_, quotient_representative_minus_element_in_subgroup Λ M a⟩)

private noncomputable def quotient_decomposition_equiv {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (m_le_lambda : M ≤ Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M ≃ Λ where
  toFun p := Quotient.out p.1 + ⟨(p.2 : G), m_le_lambda p.2.2⟩
  invFun := quotient_decomposition_map Λ M
  left_inv := by
    rintro ⟨r, m⟩
    refine Prod.ext (quotient_out_add_subgroup_element_eq_original Λ M m_le_lambda r m) ?_
    apply Subtype.ext
    show ((Quotient.out r + ⟨(m : G), m_le_lambda m.2⟩ - Quotient.out (QuotientAddGroup.mk
      (Quotient.out r + ⟨(m : G), m_le_lambda m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) = (m : G)
    rw [quotient_out_add_subgroup_element_eq_original Λ M m_le_lambda r m, add_sub_cancel_left]
  right_inv a := add_sub_cancel _ _

theorem summable_sum_decomposition_over_quotient {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (m_le_lambda : M ≤ Λ)
    (hfin : (M.addSubgroupOf Λ).FiniteIndex) (h : G → ℂ) (hs : Summable fun a : Λ ↦ h a) :
    ∑' a : Λ, h a = ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, ∑' m : M, h ((Quotient.out r : Λ) + m) := by
  have : Finite (Λ ⧸ M.addSubgroupOf Λ) := AddSubgroup.finite_quotient_of_finiteIndex
  let : Fintype (Λ ⧸ M.addSubgroupOf Λ) := Fintype.ofFinite _
  have hs' : Summable ((fun a : Λ ↦ h a) ∘ quotient_decomposition_equiv Λ M m_le_lambda) :=
    (Equiv.summable_iff (quotient_decomposition_equiv Λ M m_le_lambda) (f := fun a : Λ ↦ h a)).mpr hs
  rw [← (quotient_decomposition_equiv Λ M m_le_lambda).tsum_eq (fun a : Λ ↦ h a)]
  rw [Summable.tsum_prod (f := fun c ↦ h ((quotient_decomposition_equiv Λ M m_le_lambda c : Λ) : G)) hs', tsum_fintype,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ rfl

end invariant_function_structure.mellin_transform_zeta.mf_from_embedding_finsupp
