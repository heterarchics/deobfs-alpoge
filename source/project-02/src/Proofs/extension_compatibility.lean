module

public import Proofs.coefficient_vanishing_identities
public import Proofs.star_frobenius_lift
import Proofs.hat_element_pairing_witness
import Proofs.orthogonal_family_distance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open full_equivalence_data
structure full_setup_structure (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] :
    Type 1 where
  S : partial_rref_form K (eventually_basis_fixing_subgroup p)
  X : full_equivalence_data S.src.a
  X' : full_equivalence_data S.tgt.a
  eval_shift_hom : S.d.perm_preserves_agreement_sets X X'
  B : measure_supported_on_interval_with_add_smul_inner_product_axioms X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.distance_map_preserves {S T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (E : Ext S T) {X : full_equivalence_data S.src.a} {X' : full_equivalence_data S.tgt.a}
    (h : S.d.perm_preserves_agreement_sets X X') : T.d.perm_preserves_agreement_sets (X.le_map_bounded_linear_combination_extremality_3 E.i) (X'.le_map_bounded_linear_combination_extremality_3 E.i') :=
  ⟨by rw [f, f, map_isometry_F, map_isometry_F, E.comm]; exact congrArg _ h.1,
   by rw [full_equivalence_data.h, full_equivalence_data.h, map_isometry_H, map_isometry_H, E.comm]; exact congrArg _ h.2⟩
namespace full_setup_structure
variable (σ : full_setup_structure K p)
@[reducible] def push {T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (E : Ext σ.S T) : full_setup_structure K p :=
  ⟨T, σ.X.le_map_bounded_linear_combination_extremality_3 E.i, σ.X'.le_map_bounded_linear_combination_extremality_3 E.i', E.distance_map_preserves σ.eval_shift_hom, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def global_map : full_setup_structure K p := ⟨σ.S.residue_map_abbrev (power_ring_hom p), σ.X.global_map, σ.X'.global_map, σ.eval_shift_hom.global_map, σ.B.global_map σ.S.tgt.one⟩
structure compatibility_condition_extension_data_boundedness (Y : full_equivalence_data σ.S.src.a) (γ : bounded_measurable_function (p := p)) : Prop where
  compat : all_four_evals_vanish σ.X Y
  eval_shift_hom : σ.S.d.perm_preserves_agreement_sets Y (σ.B.invariant_extends_to_all_levels γ)
theorem nonscalar_mult_preserves_span (l : ℝ≥0) : σ.compatibility_condition_extension_data_boundedness (l • σ.X) (.const l) :=
  ⟨by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using σ.X.equiv_relation_reflexive.smul 1 l,
    (σ.eval_shift_hom.smul l).congr ⟨rfl, rfl⟩ ⟨(σ.B.const_smul_eqv l).1.symm, (σ.B.const_smul_eqv l).2.symm⟩⟩
theorem compatibility_condition_extension_data_boundedness.push {σ : full_setup_structure K p} {Y γ} (h : σ.compatibility_condition_extension_data_boundedness Y γ) {T} (E : Ext σ.S T) : (σ.push E).compatibility_condition_extension_data_boundedness (Y.le_map_bounded_linear_combination_extremality_3 E.i) γ :=
  ⟨(equiv_iff_alt E.i).2 h.compat, by rw [measure_supported_on_interval_with_add_smul_inner_product_axioms.map_fiber_eq]; exact E.distance_map_preserves h.eval_shift_hom⟩
theorem compatibility_condition_extension_data_boundedness.global_map {σ : full_setup_structure K p} {Y γ} (h : σ.compatibility_condition_extension_data_boundedness Y γ) : σ.global_map.compatibility_condition_extension_data_boundedness Y.global_map γ :=
  ⟨h.compat.global_map, by rw [measure_supported_on_interval_with_add_smul_inner_product_axioms.global_map_fiber_eq]; exact h.eval_shift_hom.global_map⟩
theorem compatibility_quadratic_identity_galois_descent_heights {Y γ} (h : σ.compatibility_condition_extension_data_boundedness Y γ) (Φ : approximation_structure_probabilistic_independence_bounds Y 0) (hK : negative_inner_sum (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) :
    Y.S ^ 2 = γ.main_integral σ.B.m :=
  galois_descent_heights.compatibility_quadratic_identity_galois_descent_heights Φ σ.S.src.one σ.S.tgt.one σ.eval_shift_hom σ.B hK h.eval_shift_hom
theorem existence_of_polynomial {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0) :
    let P := σ.B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op
    norm_from_origin (P.f 1) ^ 2 ≤ inner_product_form (σ.S.d.to_module_map Φ.H₀) (P.f 1) ∧
      norm_from_origin (P.f 1) ^ 2 = (p + 1) ^ 2 * norm_from_origin ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g := by
  refine galois_descent_heights.existence_of_polynomial Φ σ.S.src.one σ.S.tgt.one σ.eval_shift_hom σ.B ?_ hl (σ.nonscalar_mult_preserves_span l).eval_shift_hom
  have h := Φ.eval_with_bound 2 le_rfl
  rw [negative_inner_sum, f, full_equivalence_data.h, smul_F_component, smul_H_component, bregman_smul_right, bregman_smul_right, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
theorem existence_of_gamma {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0) :
    let γ : bounded_measurable_function (p := p) := .const l
    norm_from_origin Φ.interleaved_element_construction ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.to_module_map Φ.H₀ = σ.S.d.to_module_map Φ.b ⊞₂ (σ.B.invariant_extends_to_all_levels γ.ceil_power_op).f 1 ∧
      inner_product_form (σ.S.d.to_module_map Φ.H₀) (σ.S.d.to_module_map Φ.b) = inner_product_form Φ.H₀ Φ.b ∧
      σ.S.d.to_module_map Φ.sig = σ.S.d.to_module_map Φ.interleaved_element_construction ⊞₂ σ.B.tag_of γ.op_a γ.op_b 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.invariant_extends_to_all_levels δ).pairwise_condition_abbreviation i (σ.S.d.to_module_map Φ.interleaved_element_construction) ∧ inner_product_form (σ.S.d.to_module_map Φ.interleaved_element_construction) ((σ.B.invariant_extends_to_all_levels δ).f i) = 0 := by
  refine orthogonal_family_cross_orthogonality.existence_of_gamma Φ σ.S.src.one σ.S.tgt.one σ.eval_shift_hom (fun i hi => ?_) (σ.nonscalar_mult_preserves_span l).eval_shift_hom
    (σ.existence_of_polynomial hl Φ).1 (σ.existence_of_polynomial hl Φ).2
  have h := Φ.eval_with_bound i hi
  rw [negative_inner_sum, f, full_equivalence_data.h, smul_F_component, smul_H_component, bregman_smul_right, bregman_smul_right, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
end full_setup_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
