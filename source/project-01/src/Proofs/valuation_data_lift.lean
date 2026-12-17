module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped NNReal

namespace valuation_data_structure

section Push

variable {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0)

open Classical in
def lift_valuation_valuation_data_structure (y : ℂ) : ℝ≥0 := if h : ∃ a, ι a = y then w h.choose else 0

theorem lift_valuation_agrees (a : F) : lift_valuation_valuation_data_structure ι w (ι a) = w a := by
  unfold lift_valuation_valuation_data_structure
  split_ifs with h
  · rw [ι.injective h.choose_spec]
  · exact absurd ⟨a, rfl⟩ h

end Push

variable {E : Type} [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0)

structure ValuationData where
  K : Subfield ℂ
  f : ℂ → ℝ≥0
  h_jacobian_in_k : ∀ x, j x ∈ K
  jacobian_eq : ∀ x, f (j x) = u x
  nonzero_neq_implies_zero : f 0 = 0
  relation_zero_one : f 1 = 1
  generating_mul : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y
  relation_additive_automorphic_form_group_action_relations : ∀ x ∈ K, ∀ y ∈ K, f (x + y) ≤ max (f x) (f y)

namespace ValuationData

variable {j u}

instance : Preorder (ValuationData j u) where
  le a b := a.K ≤ b.K ∧ ∀ x ∈ a.K, a.f x = b.f x
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, fun x hx => (hab.2 x hx).trans (hbc.2 x (hab.1 hx))⟩

def to_valuation (a : ValuationData j u) : Valuation a.K ℝ≥0 where
  toFun x := a.f x
  map_zero' := a.nonzero_neq_implies_zero
  map_one' := a.relation_zero_one
  map_mul' x y := a.generating_mul x x.2 y y.2
  map_add_le_max' x y := a.relation_additive_automorphic_form_group_action_relations x x.2 y y.2

theorem to_valuation_apply (a : ValuationData j u) (x : a.K) : a.to_valuation x = a.f x := rfl

variable (j u) in
def mk_valuation_data_valuation_data_suprema {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0) (hj : ∀ x, ∃ a, ι a = j x)
    (hw : ∀ a x, ι a = j x → w a = u x) : ValuationData j u where
  K := ι.fieldRange
  f := lift_valuation_valuation_data_structure ι w
  h_jacobian_in_k x := ι.mem_fieldRange.mpr (hj x)
  jacobian_eq x := by
    obtain ⟨a, ha⟩ := hj x
    rw [← ha, lift_valuation_agrees]
    exact hw a x ha
  nonzero_neq_implies_zero := by rw [← map_zero ι, lift_valuation_agrees, map_zero]
  relation_zero_one := by rw [← map_one ι, lift_valuation_agrees, map_one]
  generating_mul x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_mul, lift_valuation_agrees, lift_valuation_agrees, lift_valuation_agrees, map_mul]
  relation_additive_automorphic_form_group_action_relations x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_add, lift_valuation_agrees, lift_valuation_agrees, lift_valuation_agrees]
    exact w.map_add a b

section Chain

variable (c : Set (ValuationData j u)) (hc : IsChain (· ≤ ·) c) (kernel_nonzero : c.Nonempty)

open Classical in
def sup_valuation_function (y : ℂ) : ℝ≥0 := if h : ∃ a ∈ c, y ∈ a.K then h.choose.f y else 0

include hc

theorem sup_valuation_agrees {a : ValuationData j u} (ha : a ∈ c) {y : ℂ} (hy : y ∈ a.K) : sup_valuation_function c y = a.f y := by
  unfold sup_valuation_function
  split_ifs with h
  swap
  · exact absurd ⟨a, ha, hy⟩ h
  obtain ⟨hb, hyb⟩ := h.choose_spec
  rcases hc.total hb ha with hba | hab
  · exact hba.2 y hyb
  · exact (hab.2 y hy).symm

theorem directed_family {a b : ValuationData j u} (ha : a ∈ c) (hb : b ∈ c) {x y : ℂ} (hx : x ∈ a.K)
    (hy : y ∈ b.K) : ∃ d ∈ c, x ∈ d.K ∧ y ∈ d.K := by
  rcases hc.total ha hb with hab | hba
  · exact ⟨b, hb, hab.1 hx, hy⟩
  · exact ⟨a, ha, hx, hba.1 hy⟩

include kernel_nonzero

theorem mem_iSup_iff_x {y : ℂ} : y ∈ ⨆ a : c, a.1.K ↔ ∃ a ∈ c, y ∈ a.K := by
  have := kernel_nonzero.to_subtype
  rw [Subfield.mem_iSup_of_directed]
  · exact ⟨fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  · intro a b
    rcases hc.total a.2 b.2 with hab | hba
    · exact ⟨b, hab.1, le_rfl⟩
    · exact ⟨a, le_rfl, hba.1⟩

def sup_valuation_data : ValuationData j u where
  K := ⨆ a : c, a.1.K
  f := sup_valuation_function c
  h_jacobian_in_k x := by
    obtain ⟨a, ha⟩ := kernel_nonzero
    exact (mem_iSup_iff_x c hc ⟨a, ha⟩).mpr ⟨a, ha, a.h_jacobian_in_k x⟩
  jacobian_eq x := by
    obtain ⟨a, ha⟩ := kernel_nonzero
    rw [sup_valuation_agrees c hc ha (a.h_jacobian_in_k x), a.jacobian_eq]
  nonzero_neq_implies_zero := by
    obtain ⟨a, ha⟩ := kernel_nonzero
    rw [sup_valuation_agrees c hc ha a.K.zero_mem, a.nonzero_neq_implies_zero]
  relation_zero_one := by
    obtain ⟨a, ha⟩ := kernel_nonzero
    rw [sup_valuation_agrees c hc ha a.K.one_mem, a.relation_zero_one]
  generating_mul x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (mem_iSup_iff_x c hc kernel_nonzero).mp hx
    obtain ⟨b, hb, hyb⟩ := (mem_iSup_iff_x c hc kernel_nonzero).mp hy
    obtain ⟨d, hd, hxd, h_directed⟩ := directed_family c hc ha hb hxa hyb
    rw [sup_valuation_agrees c hc hd (d.K.mul_mem hxd h_directed), sup_valuation_agrees c hc hd hxd, sup_valuation_agrees c hc hd h_directed]
    exact d.generating_mul x hxd y h_directed
  relation_additive_automorphic_form_group_action_relations x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (mem_iSup_iff_x c hc kernel_nonzero).mp hx
    obtain ⟨b, hb, hyb⟩ := (mem_iSup_iff_x c hc kernel_nonzero).mp hy
    obtain ⟨d, hd, hxd, h_directed⟩ := directed_family c hc ha hb hxa hyb
    rw [sup_valuation_agrees c hc hd (d.K.add_mem hxd h_directed), sup_valuation_agrees c hc hd hxd, sup_valuation_agrees c hc hd h_directed]
    exact d.relation_additive_automorphic_form_group_action_relations x hxd y h_directed

theorem le_sup_valuation_data {a : ValuationData j u} (ha : a ∈ c) : a ≤ sup_valuation_data c hc kernel_nonzero :=
  ⟨fun _ hy => (mem_iSup_iff_x c hc kernel_nonzero).mpr ⟨a, ha, hy⟩, fun _ hy => (sup_valuation_agrees c hc ha hy).symm⟩

end Chain

theorem valuation_extension_to_adjoin (k : verification_structure_A) (a : ValuationData j u) (z : ℂ) :
    ∃ w : Valuation (IntermediateField.adjoin a.K {z}) ℝ≥0,
      ∀ x, w (algebraMap a.K (IntermediateField.adjoin a.K {z}) x) = a.to_valuation x := by
  by_cases hz : IsAlgebraic a.K z
  · have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    exact k.dual_valuation_extension_dual_height_bound_instances _ _ a.to_valuation
  · let t : IntermediateField.adjoin a.K {z} := ⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩
    have hind : AlgebraicIndependent a.K fun _ : Fin 1 => t :=
      algebraicIndependent_unique_type_iff.mpr fun h => hz (h.algHom (IntermediateField.adjoin a.K {z}).val)
    have htop : IntermediateField.adjoin a.K (Set.range fun _ : Fin 1 => t) = ⊤ := by
      rw [Set.range_const]
      exact (IntermediateField.lift_inj _ _).mp
        (by rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top])
    obtain ⟨w, hw⟩ := k.dual_frame_valuation_extension_dual_height_bound_instances _ _ 1 _ a.to_valuation hind htop
    refine ⟨w, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · classical
      have := hw (MvPolynomial.C x)
      rw [MvPolynomial.aeval_C, MvPolynomial.support_C] at this
      simpa [hx] using this

theorem exists_extension_containing_point (k : verification_structure_A) (a : ValuationData j u) (z : ℂ) : ∃ b, a ≤ b ∧ z ∈ b.K := by
  obtain ⟨w, hw⟩ := valuation_extension_to_adjoin k a z
  let L := IntermediateField.adjoin a.K {z}
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions (y : ℂ) (hy : y ∈ a.K) : algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩) = y := rfl
  refine ⟨mk_valuation_data_valuation_data_suprema j u (algebraMap L ℂ) w (fun x => ⟨_, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _ (a.h_jacobian_in_k x)⟩) fun b x hb => ?_, ⟨fun y hy =>
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨_, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions y hy⟩, fun y hy => ?_⟩,
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩, rfl⟩⟩
  · rw [(algebraMap L ℂ).injective (hb.trans (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _ (a.h_jacobian_in_k x)).symm), hw, to_valuation_apply, a.jacobian_eq]
  · change a.f y = lift_valuation_valuation_data_structure (algebraMap L ℂ) w (algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩))
    rw [lift_valuation_agrees, hw, to_valuation_apply]

end ValuationData

end valuation_data_structure

open valuation_data_structure in
theorem valuation_existence_implies_main : verification_structure_A → valuation_extends_to_complex := by
  intro k E _ j u
  have : Nonempty (ValuationData j u) :=
    ⟨ValuationData.mk_valuation_data_valuation_data_suprema j u j u (fun x => ⟨x, rfl⟩) fun a x h => by rw [j.injective h]⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := ValuationData j u) fun c hc kernel_nonzero =>
    ⟨ValuationData.sup_valuation_data c hc kernel_nonzero, fun _ ha => ValuationData.le_sup_valuation_data c hc kernel_nonzero ha⟩
  have cubic_diophantine_bound_for_helper_fn (z : ℂ) : z ∈ m.K := by
    obtain ⟨b, hmb, hz⟩ := ValuationData.exists_extension_containing_point k m z
    exact (hm hmb).1 hz
  exact ⟨{ toFun := m.f
           map_zero' := m.nonzero_neq_implies_zero
           map_one' := m.relation_zero_one
           map_mul' := fun x y => m.generating_mul x (cubic_diophantine_bound_for_helper_fn x) y (cubic_diophantine_bound_for_helper_fn y)
           map_add_le_max' := fun x y => m.relation_additive_automorphic_form_group_action_relations x (cubic_diophantine_bound_for_helper_fn x) y (cubic_diophantine_bound_for_helper_fn y) }, m.jacobian_eq⟩

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
