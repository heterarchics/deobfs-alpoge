import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_result_106

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def rep (k K : Type) [Field k] [Field K] [Algebra k K] :
    Submodule k (ValuationSubring K → K) where
  carrier := {r | {W : ValuationSubring K | Over k W ∧ r W ∉ W}.Finite}
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Pi.zero_apply, zero_mem, not_true_eq_false, and_false,
      Set.setOf_false, Set.finite_empty]
  add_mem' := by
    intro r s hr hs
    refine (Set.Finite.union hr hs).subset ?_
    rintro W ⟨hW, h⟩
    by_contra h'
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not] at h'
    exact h (add_mem (h'.1 hW) (h'.2 hW))
  smul_mem' := by
    intro c r hr
    refine Set.Finite.subset hr ?_
    rintro W ⟨hW, h⟩
    refine ⟨hW, fun h' => h ?_⟩
    simp only [Pi.smul_apply, Algebra.smul_def]
    exact mul_mem (hW c) h'

def to_function_integral (k K : Type) [Field k] [Field K] [Algebra k K] :
    Submodule k (ValuationSubring K → K) where
  carrier := {r | ∀ W : ValuationSubring K, Over k W → r W ∈ W}
  zero_mem' := fun W _ => zero_mem W
  add_mem' := fun hr hs W hW => add_mem (hr W hW) (hs W hW)
  smul_mem' := fun c r hr W hW => by
    simp only [Pi.smul_apply, Algebra.smul_def]
    exact mul_mem (hW c) (hr W hW)

def const_map_witt_vector_valuation_filtration_2 (k K : Type) [Field k] [Field K] [Algebra k K] : K →ₗ[k] ValuationSubring K → K :=
  LinearMap.pi fun _ => LinearMap.id

def null (k K : Type) [Field k] [Field K] [Algebra k K] : Submodule k (ValuationSubring K → K) :=
  to_function_integral k K ⊔ LinearMap.range (const_map_witt_vector_valuation_filtration_2 k K)

abbrev homogeneous_eval_membership_relation (k K : Type) [Field k] [Field K] [Algebra k K] : Type :=
  rep k K ⧸ (null k K).comap (rep k K).subtype

open Classical in
def lift_to_QD (A : Subalgebra k K) : K →ₗ[k] ValuationSubring K → K where
  toFun f W := if (A : Set K) ⊆ W then f else 0
  map_add' f g := by
    funext W
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext W
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem subalgebra_in_valuation_ring_is_over {A : Subalgebra k K} {W : ValuationSubring K} (h : (A : Set K) ⊆ W) : Over k W :=
  fun c => h (A.algebraMap_mem c)

theorem join_of_subalgebras_in_valuation_ring {A B : Subalgebra k K} {W : ValuationSubring K} (hA : (A : Set K) ⊆ W)
    (hB : (B : Set K) ⊆ W) : ((A ⊔ B : Subalgebra k K) : Set K) ⊆ W := by
  let V : Subalgebra k K := { W.toSubring with algebraMap_mem' := subalgebra_in_valuation_ring_is_over hA }
  exact (sup_le (show A ≤ V from fun x hx => hA hx) (show B ≤ V from fun x hx => hB hx) :
    A ⊔ B ≤ V)

theorem integrality_from_valuation_rings (hO : dedekind_valuation_properties) {A : Subalgebra k K} (hA : dedekind_fraction_ring_structure A) (C : Subalgebra k K)
    (hAC : A ≤ C) (f : K) (h : ∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) : f ∈ C :=
  (hO K A.toSubring hA.is_dedekind_domain hA.fraction).1 C.toSubring (fun _ hx => hAC hx) f h

theorem approx (hP : cone_module_product_expansion) {A : Subalgebra k K} (hA : dedekind_fraction_ring_structure A)
    (r : ValuationSubring K → K) (hr : {W : ValuationSubring K | Over k W ∧ r W ∉ W}.Finite) :
    ∃ f : K, ∀ W : ValuationSubring K, (A : Set K) ⊆ W → r W - f ∈ W := by
  classical
  let S := hr.toFinset.filter fun W : ValuationSubring K => (A : Set K) ⊆ W
  obtain ⟨f, h1, h2⟩ := hP K A.toSubring hA.is_dedekind_domain hA.fraction S r 1
    (fun P hP => (Finset.mem_filter.mp hP).2)
  refine ⟨f, fun W hW => ?_⟩
  by_cases hS : W ∈ S
  · have := neg_mem (h1 W hS)
    rwa [one_mul, neg_sub] at this
  · have h_right_ne_zero : r W ∈ W := by
      by_contra h
      exact hS (Finset.mem_filter.mpr ⟨hr.mem_toFinset.mpr ⟨subalgebra_in_valuation_ring_is_over hW, h⟩, hW⟩)
    exact sub_mem h_right_ne_zero (h2 W hS hW)

theorem mem_integral_submodule_iff {r : ValuationSubring K → K} :
    r ∈ to_function_integral k K ↔ ∀ W : ValuationSubring K, Over k W → r W ∈ W :=
  Iff.rfl

theorem constant_diagonal_map_apply (f : K) (W : ValuationSubring K) : const_map_witt_vector_valuation_filtration_2 k K f W = f :=
  rfl

open Classical in
theorem extend_by_injection_apply (A : Subalgebra k K) (f : K) (W : ValuationSubring K) :
    lift_to_QD A f W = if (A : Set K) ⊆ W then f else 0 :=
  rfl

theorem rep_map_in_range (hF : ∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite)
    (A : Subalgebra k K) (f : K) : lift_to_QD A f ∈ rep k K := by
  refine Set.Finite.subset (hF f) ?_
  rintro W ⟨hW, h⟩
  refine ⟨hW, fun hf => h ?_⟩
  rw [extend_by_injection_apply]
  split_ifs
  · exact hf
  · exact zero_mem W

theorem rep_mem_iff_submodule_sup (hO : dedekind_valuation_properties) {A B : Subalgebra k K} (hc : locally_factorable A B) {f : K}
    (hf : f ∈ A ⊔ B) : lift_to_QD A f ∈ null k K ↔ f ∈ A.toSubmodule ⊔ B.toSubmodule := by
  constructor
  · intro h
    obtain ⟨y, hy, z, ⟨g, rfl⟩, hsum⟩ := Submodule.mem_sup.mp h
    have e1 : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → y W + g = f := fun W h_w_bound_4 => by
      have := congrFun hsum W
      rwa [Pi.add_apply, constant_diagonal_map_apply, extend_by_injection_apply, if_pos h_w_bound_4] at this
    have e2 : ∀ W : ValuationSubring K, ¬ (A : Set K) ⊆ W → y W + g = 0 := fun W h_w_bound_4 => by
      have := congrFun hsum W
      rwa [Pi.add_apply, constant_diagonal_map_apply, extend_by_injection_apply, if_neg h_w_bound_4] at this
    have hfg : f - g ∈ A := integrality_from_valuation_rings hO hc.1 A le_rfl _ fun W h_w_bound_4 => by
      rw [show f - g = y W by linear_combination -(e1 W h_w_bound_4)]
      exact mem_integral_submodule_iff.mp hy W (subalgebra_in_valuation_ring_is_over h_w_bound_4)
    have hg : g ∈ B := integrality_from_valuation_rings hO hc.2.1 B le_rfl _ fun W h_wronskian_vanish => by
      by_cases h_w_bound_4 : (A : Set K) ⊆ W
      · rw [show g = f - y W by linear_combination e1 W h_w_bound_4]
        exact sub_mem (join_of_subalgebras_in_valuation_ring h_w_bound_4 h_wronskian_vanish hf) (mem_integral_submodule_iff.mp hy W (subalgebra_in_valuation_ring_is_over h_w_bound_4))
      · rw [show g = -y W by linear_combination e2 W h_w_bound_4]
        exact neg_mem (mem_integral_submodule_iff.mp hy W (subalgebra_in_valuation_ring_is_over h_wronskian_vanish))
    exact Submodule.mem_sup.mpr ⟨f - g, hfg, g, hg, sub_add_cancel f g⟩
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    refine Submodule.mem_sup.mpr ⟨lift_to_QD A (a + b) - const_map_witt_vector_valuation_filtration_2 k K b, ?_, const_map_witt_vector_valuation_filtration_2 k K b, ⟨b, rfl⟩,
      sub_add_cancel _ _⟩
    refine mem_integral_submodule_iff.mpr fun W hW => ?_
    by_cases h_w_bound_4 : (A : Set K) ⊆ W
    · rw [Pi.sub_apply, extend_by_injection_apply, if_pos h_w_bound_4, constant_diagonal_map_apply, add_sub_cancel_right]
      exact h_w_bound_4 ha
    · have h_wronskian_vanish := (hc.2.2 W hW).resolve_left h_w_bound_4
      rw [Pi.sub_apply, extend_by_injection_apply, if_neg h_w_bound_4, constant_diagonal_map_apply, zero_sub]
      exact neg_mem (h_wronskian_vanish hb)

theorem nonempty_linear_equiv_H (hO : dedekind_valuation_properties) (hP : cone_module_product_expansion)
    (hF : ∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite)
    (A B : Subalgebra k K) (hc : locally_factorable A B) : Nonempty (H A B ≃ₗ[k] homogeneous_eval_membership_relation k K) := by
  let φ : (A ⊔ B).toSubmodule →ₗ[k] homogeneous_eval_membership_relation k K :=
    ((null k K).comap (rep k K).subtype).mkQ ∘ₗ
      ((lift_to_QD A).codRestrict (rep k K) (rep_map_in_range hF A)) ∘ₗ (A ⊔ B).toSubmodule.subtype
  have existence_of_differentiable_determinant_function : LinearMap.ker φ =
      (A.toSubmodule ⊔ B.toSubmodule).submoduleOf (A ⊔ B).toSubmodule := by
    ext x
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap]
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, LinearMap.codRestrict_apply]
    exact rep_mem_iff_submodule_sup hO hc x.2
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨r, hr⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨f1, h1⟩ := approx hP hc.1 r hr
    have hr' : {W : ValuationSubring K | Over k W ∧ r W - f1 ∉ W}.Finite := by
      refine (Set.Finite.union hr (hF f1)).subset ?_
      rintro W ⟨hW, h⟩
      by_contra h'
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not] at h'
      exact h (sub_mem (h'.1 hW) (h'.2 hW))
    obtain ⟨g, h2⟩ := approx hP hc.2.1 (fun W => r W - f1) hr'
    have hg : g ∈ A ⊔ B := integrality_from_valuation_rings hO hc.1 (A ⊔ B) le_sup_left g fun W hW => by
      have h_w_bound_4 : (A : Set K) ⊆ W := fun x hx => hW (le_sup_left (a := A) (b := B) hx)
      have h_wronskian_vanish : (B : Set K) ⊆ W := fun x hx => hW (le_sup_right (a := A) (b := B) hx)
      rw [show g = (r W - f1) - (r W - f1 - g) by ring]
      exact sub_mem (h1 W h_w_bound_4) (h2 W h_wronskian_vanish)
    refine ⟨⟨-g, neg_mem hg⟩, ?_⟩
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    simp only [Submodule.coe_subtype, Submodule.coe_sub, LinearMap.codRestrict_apply]
    refine Submodule.mem_sup.mpr ⟨lift_to_QD A (-g) - r + const_map_witt_vector_valuation_filtration_2 k K (f1 + g), ?_,
      const_map_witt_vector_valuation_filtration_2 k K (-(f1 + g)), ⟨_, rfl⟩,
      by rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]⟩
    refine mem_integral_submodule_iff.mpr fun W hW => ?_
    by_cases h_w_bound_4 : (A : Set K) ⊆ W
    · rw [Pi.add_apply, Pi.sub_apply, extend_by_injection_apply, if_pos h_w_bound_4, constant_diagonal_map_apply,
        show -g - r W + (f1 + g) = -(r W - f1) by ring]
      exact neg_mem (h1 W h_w_bound_4)
    · have h_wronskian_vanish := (hc.2.2 W hW).resolve_left h_w_bound_4
      rw [Pi.add_apply, Pi.sub_apply, extend_by_injection_apply, if_neg h_w_bound_4, constant_diagonal_map_apply,
        show (0 : K) - r W + (f1 + g) = -(r W - f1 - g) by ring]
      exact neg_mem (h2 W h_wronskian_vanish)
  exact ⟨(Submodule.quotEquivOfEq _ _ existence_of_differentiable_determinant_function.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

end main_result_106

theorem main_result_106 : dedekind_bounded_algebraic_implies_modular := by
  intro hO hP hPl k K _ _ _ _ hK A B A' B' hc hc'
  have hF := (hPl k K hK).1
  obtain ⟨e⟩ := main_result_106.nonempty_linear_equiv_H hO hP hF A B hc
  obtain ⟨e'⟩ := main_result_106.nonempty_linear_equiv_H hO hP hF A' B' hc'
  exact ⟨e.trans e'.symm⟩

end bounded_height_framework.smooth_proper_integral_curve
