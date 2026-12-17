module

public import Proofs.admissible_lattice_shift_measure
public import Proofs.submodule_pow_relations

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.flow_shift_convergence
open ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem flow_shift_decomposition_flow_shift_convergence (t : ℝ) (hS : S ∈ T.L ι) : T.power_sum_product_bound t S = (T.shift (-t) ι ⟨S, hS⟩).1 := T.h_power_shift t ⟨S, hS⟩

theorem eval_of_le_member_in_le (t : ℝ) (hS : S ∈ T.L ι) : T.power_sum_product_bound t S ∈ T.L ι := by
  rw [flow_shift_decomposition_flow_shift_convergence t hS]
  exact Subtype.prop _

theorem flow_semigroup_property (s t : ℝ) (hS : S ∈ T.L ι) : T.power_sum_product_bound (s + t) S = T.power_sum_product_bound s (T.power_sum_product_bound t S) := by
  rw [flow_shift_decomposition_flow_shift_convergence _ hS, flow_shift_decomposition_flow_shift_convergence t hS, T.h_power_shift, neg_add, T.shift_add]

theorem flow_identity (hS : S ∈ T.L ι) : T.power_sum_product_bound 0 S = S := by
  have h : T.shift 0 ι ⟨S, hS⟩ = ⟨S, hS⟩ := (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
  rw [flow_shift_decomposition_flow_shift_convergence _ hS, neg_zero, h]

theorem flow_monotone (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') : T.power_sum_product_bound t S ≤ T.power_sum_product_bound t S' := by
  rw [flow_shift_decomposition_flow_shift_convergence t hS, flow_shift_decomposition_flow_shift_convergence t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)

theorem flow_preserves_relation (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel (T.power_sum_product_bound t S) (T.power_sum_product_bound t S') = T.rel S S' := by
  rw [flow_shift_decomposition_flow_shift_convergence t hS, flow_shift_decomposition_flow_shift_convergence t hS', T.rel_shift_invariant]

theorem flow_distributes_over_map_sup (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.power_sum_product_bound t (S.map g ⊔ B) = (T.power_sum_product_bound t S).map g ⊔ T.power_sum_product_bound t B := by
  rw [flow_shift_decomposition_flow_shift_convergence t (T.map_sup_mem_2 g S hS B hB), flow_shift_decomposition_flow_shift_convergence t hS, flow_shift_decomposition_flow_shift_convergence t hB]
  exact T.shift_commutes_with_ring_map (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem flow_of_power_in_level_set (φ : ℝ) : T.power_sum_product_bound φ (T.o.pow ι) ∈ T.L ι := eval_of_le_member_in_le φ (T.T_o_in_C_unit ι)

theorem scaled_power_additivity (t φ : ℝ) : T.power_sum_product_bound t (T.power_sum_product_bound (φ - t) (T.o.pow ι)) = T.power_sum_product_bound φ (T.o.pow ι) := by
  rw [← flow_semigroup_property _ _ (T.T_o_in_C_unit ι), add_sub_cancel]

theorem shift_antitone_in_phi_flow_shift_convergence {φ φ' : ℝ} (h : φ ≤ φ') : T.power_sum_product_bound φ' (T.o.pow ι) ≤ T.power_sum_product_bound φ (T.o.pow ι) := by
  rw [← scaled_power_additivity (φ' - φ) φ', sub_sub_cancel]
  exact T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 _ (sub_nonneg.2 h) _ (T.pointwise_bound ι (flow_of_power_in_level_set φ))

theorem shift_principal_map_le_principal (φ : ℝ) (g : Matrix κ ι ℤ) : (T.power_sum_product_bound φ (T.o.pow ι)).map g ≤ T.power_sum_product_bound φ (T.o.pow κ) := by
  have h := flow_distributes_over_map_sup φ g (T.T_o_in_C_unit ι) (T.T_o_in_C_unit κ)
  rw [sup_eq_right.2 (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_le g T.o)] at h
  exact le_sup_left.trans h.ge

theorem sub_one_mem_C (φ : ℝ) (hS : S ∈ T.C ι) : T.shift_join φ S ∈ T.L ι := T.sup_power_mem φ S hS

theorem f_monotone_in_scaling (φ : ℝ) (S : T.Sub ι) : S ≤ T.shift_join φ S := le_sup_left

theorem principal_le_shift (φ : ℝ) (S : T.Sub ι) : T.power_sum_product_bound φ (T.o.pow ι) ≤ T.shift_join φ S := le_sup_right

theorem shift_monotone_flow_shift_convergence_2 (φ : ℝ) (h : S ≤ S') : T.shift_join φ S ≤ T.shift_join φ S' := sup_le_sup_right h _

theorem shift_antitone_shifted_submodule_shift_2 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.shift_join φ' S ≤ T.shift_join φ S := sup_le_sup_left (shift_antitone_in_phi_flow_shift_convergence h) _

theorem shift_idempotent_monotone {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.shift_join φ (T.shift_join φ' S) = T.shift_join φ S := by
  rw [shift_join, shift_join, shift_join, sup_assoc, sup_eq_right.2 (shift_antitone_in_phi_flow_shift_convergence h)]

theorem shift_composition_rule (t φ : ℝ) (hS : S ∈ T.C ι) : T.shift_join φ (T.power_sum_product_bound t S) = T.power_sum_product_bound t (T.shift_join (φ - t) S) := T.shift_sup_decomposition_filtration_submodule_transfer_2 t φ S hS

theorem shift_of_mapped_set (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.shift_join φ (S.map g) = (T.shift_join φ S).map g ⊔ T.power_sum_product_bound φ (T.o.pow κ) := by
  rw [shift_join, shift_join, matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2, sup_assoc, sup_eq_right.2 (shift_principal_map_le_principal φ g)]

theorem relation_as_sup_of_shifts (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.shift_join n S) (T.shift_join n S') := by
  rw [T.relation_power_formula S hS S' hS']
  refine iSup_congr fun n => ?_
  rw [← T.todistance_structure_entropy_decomposition_determinant.rel_sup_right (T.shift_join n S), shift_join, shift_join, ← sup_sup_distrib_right]

theorem relation_shift_monotone (S S' : T.Sub ι) : Monotone fun φ : ℝ => T.rel (T.shift_join φ S) (T.shift_join φ S') := fun φ φ' h => by
  have := T.todistance_structure_entropy_decomposition_determinant.rel_join_le (T.shift_join φ' S) (T.shift_join φ' S') (T.power_sum_product_bound φ (T.o.pow ι))
  change T.rel (T.shift_join φ (T.shift_join φ' S)) (T.shift_join φ (T.shift_join φ' S')) ≤ _ at this
  rwa [shift_idempotent_monotone h, shift_idempotent_monotone h] at this

theorem le_of_forall_shift_le (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.shift_join n S') : S ≤ S' := by
  refine T.strict ?_
  rw [relation_as_sup_of_shifts hS hS', ENNReal.iSup_eq_zero]
  exact fun n => T.rel_eq_zero_of_le_modular_lattice_metric (sup_le (h n) (principal_le_shift _ _))

theorem eq_of_forall_shift_eq (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.shift_join φ S = T.shift_join φ S') : S = S' :=
  le_antisymm (le_of_forall_shift_le hS hS' fun n => (f_monotone_in_scaling _ S).trans (h n).le)
    (le_of_forall_shift_le hS' hS fun n => (f_monotone_in_scaling _ S').trans (h n).ge)

end entropy_decomposition_determinant.flow_shift_convergence
