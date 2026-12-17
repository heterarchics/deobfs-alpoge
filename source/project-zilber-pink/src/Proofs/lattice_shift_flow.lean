module

public import Proofs.admissible_lattice_shift_measure
public import Proofs.pow_submodule_relation

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.flow_shift_convergence
open ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

private theorem shift_zero_is_identity_flow_shift_convergence (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])

theorem shift_extract_first_component (t : ℝ) (hS : S ∈ T.L ι) : T.nat_poly_bound_growth_bound_predicates t S = (T.shift (-t) ι ⟨S, hS⟩).1 :=
  T.h_power_shift t ⟨S, hS⟩
theorem eval_of_le_member_in_le (t : ℝ) (hS : S ∈ T.L ι) : T.nat_poly_bound_growth_bound_predicates t S ∈ T.L ι :=
  shift_extract_first_component t hS ▸ (T.shift (-t) ι ⟨S, hS⟩).2
theorem shift_additive_composition (s t : ℝ) (hS : S ∈ T.L ι) : T.nat_poly_bound_growth_bound_predicates (s + t) S = T.nat_poly_bound_growth_bound_predicates s (T.nat_poly_bound_growth_bound_predicates t S) := by
  rw [shift_extract_first_component _ hS, shift_extract_first_component s (eval_of_le_member_in_le t hS), neg_add, T.shift_add]
  congr 2; exact Subtype.ext (shift_extract_first_component t hS).symm
theorem shift_zero_identity_flow_shift_convergence (hS : S ∈ T.L ι) : T.nat_poly_bound_growth_bound_predicates 0 S = S := by
  rw [shift_extract_first_component 0 hS, neg_zero]; exact congrArg Subtype.val (shift_zero_is_identity_flow_shift_convergence ⟨S, hS⟩)
theorem shift_monotone_flow_shift_convergence_3 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') :
    T.nat_poly_bound_growth_bound_predicates t S ≤ T.nat_poly_bound_growth_bound_predicates t S' := by
  rw [shift_extract_first_component t hS, shift_extract_first_component t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)
theorem shift_preserves_relation_flow_shift_convergence (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.rel (T.nat_poly_bound_growth_bound_predicates t S) (T.nat_poly_bound_growth_bound_predicates t S') = T.rel S S' := by
  rw [shift_extract_first_component t hS, shift_extract_first_component t hS']; exact T.rel_shift_invariant _ _ _ _
theorem flow_distributes_over_map_sup (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.nat_poly_bound_growth_bound_predicates t (S.map g ⊔ B) = (T.nat_poly_bound_growth_bound_predicates t S).map g ⊔ T.nat_poly_bound_growth_bound_predicates t B := by
  rw [shift_extract_first_component t (T.map_sup_mem_2 g S hS B hB), shift_extract_first_component t hS, shift_extract_first_component t hB]
  exact T.shift_commutes_with_ring_map (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem shift_of_power_in_lattice (φ : ℝ) : T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) ∈ T.L ι :=
  eval_of_le_member_in_le φ (T.o_in_C_unit ι)
theorem additive_composition (t φ : ℝ) : T.nat_poly_bound_growth_bound_predicates t (T.nat_poly_bound_growth_bound_predicates (φ - t) (T.o.pow ι)) = T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) := by
  rw [← shift_additive_composition _ _ (T.o_in_C_unit ι), add_sub_cancel]
theorem shift_power_antitone {φ φ' : ℝ} (h : φ ≤ φ') : T.nat_poly_bound_growth_bound_predicates φ' (T.o.pow ι) ≤ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) := by
  rw [← additive_composition φ φ']
  exact shift_monotone_flow_shift_convergence_3 φ (shift_of_power_in_lattice _) (T.o_in_C_unit ι) (T.infl_bound_via _ (sub_nonneg.2 h) _ (T.pointwise_bound ι (T.o_in_C_unit ι)))
theorem shift_power_map_bound (φ : ℝ) (g : Matrix κ ι ℤ) :
    (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)).map g ≤ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow κ) := by
  simpa [sup_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps g T.o)] using
    (flow_distributes_over_map_sup φ g (T.o_in_C_unit ι) (T.o_in_C_unit κ)).ge

theorem sub_one_mem_C (φ : ℝ) (hS : S ∈ T.C ι) : T.holds_for_small_eta φ S ∈ T.L ι :=
  T.sup_power_mem φ S hS
theorem shift_zero_le_id (φ : ℝ) (S : T.Sub ι) : S ≤ T.holds_for_small_eta φ S :=
  le_sup_left
theorem shift_le_shift_of_pow (φ : ℝ) (S : T.Sub ι) : T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) ≤ T.holds_for_small_eta φ S :=
  le_sup_right
theorem shift_monotone_sub (φ : ℝ) (h : S ≤ S') : T.holds_for_small_eta φ S ≤ T.holds_for_small_eta φ S' :=
  sup_le_sup_right h _
theorem weight_antitone_in_threshold {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.holds_for_small_eta φ' S ≤ T.holds_for_small_eta φ S :=
  sup_le_sup_left (shift_power_antitone h) S
theorem dilation_idempotent {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.holds_for_small_eta φ (T.holds_for_small_eta φ' S) = T.holds_for_small_eta φ S := by
  simp only [ring_like_structure_on_relation.holds_for_small_eta, sup_assoc, sup_eq_right.2 (shift_power_antitone h)]
theorem dilation_shift_commutation (t φ : ℝ) (hS : S ∈ T.C ι) : T.holds_for_small_eta φ (T.nat_poly_bound_growth_bound_predicates t S) = T.nat_poly_bound_growth_bound_predicates t (T.holds_for_small_eta (φ - t) S) :=
  T.join_shift t φ S hS
theorem shift_map_decompose (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.holds_for_small_eta φ (S.map g) = (T.holds_for_small_eta φ S).map g ⊔ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow κ) := by
  simp only [ring_like_structure_on_relation.holds_for_small_eta, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, sup_assoc, sup_eq_right.2 (shift_power_map_bound φ g)]
theorem rel_as_sup_of_shifts (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.holds_for_small_eta n S) (T.holds_for_small_eta n S') := by
  rw [T.rel_pow_join_formula S hS S' hS']
  exact iSup_congr fun n => by
    rw [ring_like_structure_on_relation.holds_for_small_eta, ring_like_structure_on_relation.holds_for_small_eta, ← T.rel_sup_right_eq_submodule_relation_properties (S ⊔ _), sup_sup_sup_comm, sup_idem]
theorem rel_shift_monotone (S S' : T.Sub ι) :
    Monotone fun φ : ℝ => T.rel (T.holds_for_small_eta φ S) (T.holds_for_small_eta φ S') := fun φ φ' h => by
  dsimp only; rw [← dilation_idempotent h S, ← dilation_idempotent h S']; exact T.rel_join_contract _ _ _
theorem le_of_shift_le (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.holds_for_small_eta n S') : S ≤ S' :=
  T.strict <| (rel_as_sup_of_shifts hS hS').trans <|
    ENNReal.iSup_eq_zero.2 fun n => T.rel_zero_of_le (sup_le (h n) (shift_le_shift_of_pow _ _))
theorem eq_of_shift_eq (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.holds_for_small_eta φ S = T.holds_for_small_eta φ S') :
    S = S' :=
  le_antisymm (le_of_shift_le hS hS' fun n => h n ▸ shift_zero_le_id _ _)
    (le_of_shift_le hS' hS fun n => h n ▸ shift_zero_le_id _ _)
end entropy_decomposition_determinant.flow_shift_convergence
