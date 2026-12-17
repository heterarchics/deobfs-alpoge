module

public import Proofs.normed_cone_level_properties
public import Proofs.scaled_eval_closure
import Proofs.height_pairing_decomposition
import Proofs.orthogonal_sig_decomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]
open full_equivalence_data
structure full_setup_structure (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p]
    [PerfectRing K p] [Algebra (ZMod p) K] : Type 1 where
  S : partial_rref_form K (eventually_basis_fixing_subgroup p)
  X : full_equivalence_data S.src.a
  X' : full_equivalence_data S.tgt.a
  eval_shift_hom : S.d.perm_preserves_agreement_sets X X'
  B : hilbert_space_like_structure X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.distance_pair_transfer {S T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (E : Ext S T) {X : full_equivalence_data S.src.a}
    {X' : full_equivalence_data S.tgt.a} (h : S.d.perm_preserves_agreement_sets X X') : T.d.perm_preserves_agreement_sets (X.map_isometry_bounded_linear_combination_extremality_2 E.i) (X'.map_isometry_bounded_linear_combination_extremality_2 E.i') :=
  ⟨(congrArg E.i'.to_module_map h.1).trans (E.comm _).symm, (congrArg E.i'.to_module_map h.2).trans (E.comm _).symm⟩

namespace full_setup_structure
variable (σ : full_setup_structure K p)
@[reducible] def push {T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (E : Ext σ.S T) : full_setup_structure K p :=
  ⟨T, σ.X.map_isometry_bounded_linear_combination_extremality_2 E.i, σ.X'.map_isometry_bounded_linear_combination_extremality_2 E.i', E.distance_pair_transfer σ.eval_shift_hom, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def dual_rep : full_setup_structure K p :=
  ⟨σ.S.lift_zmod_equidistribution_approximation (delta_i p), σ.X.dual_rep, σ.X'.dual_rep, σ.eval_shift_hom.dual_rep, σ.B.dual_rep σ.S.tgt.one⟩
structure compatibility_condition_extension_data_boundedness (Y : full_equivalence_data σ.S.src.a) (γ : bounded_measurable_function (p := p)) : Prop where
  compat : all_four_evals_vanish σ.X Y
  eval_shift_hom : σ.S.d.perm_preserves_agreement_sets Y (σ.B.is_orthogonal_to_span_generalized γ)
theorem scalar_compat_const (l : ℝ≥0) : σ.compatibility_condition_extension_data_boundedness (l • σ.X) (.const l) where
  compat := by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using σ.X.reflexive_bounded_linear_combination_extremality.smul 1 l
  eval_shift_hom := ⟨(σ.B.const_smul_eqv l).1.trans (by simp [σ.eval_shift_hom.1]; exact (inverse_isometry_preserves_smul _ l _).symm),
    (σ.B.const_smul_eqv l).2.trans (by simp [σ.eval_shift_hom.2]; exact (inverse_isometry_preserves_smul _ l _).symm)⟩

theorem compatibility_condition_extension_data_boundedness.push {σ : full_setup_structure K p} {Y γ} (h : σ.compatibility_condition_extension_data_boundedness Y γ) {T} (E : Ext σ.S T) :
    (σ.push E).compatibility_condition_extension_data_boundedness (Y.map_isometry_bounded_linear_combination_extremality_2 E.i) γ :=
  ⟨(equiv_iff_alt E.i).2 h.compat, σ.B.map_fiber_eq σ.S.tgt.one E.i' γ ▸ E.distance_pair_transfer h.eval_shift_hom⟩

theorem compatibility_condition_extension_data_boundedness.dual_rep {σ : full_setup_structure K p} {Y γ} (h : σ.compatibility_condition_extension_data_boundedness Y γ) : σ.dual_rep.compatibility_condition_extension_data_boundedness Y.dual_rep γ :=
  ⟨h.compat.dual_rep, σ.B.commutes_with_basis_map_pairwise_distance_and_global_maps_2 σ.S.tgt.one γ ▸ h.eval_shift_hom.dual_rep⟩

private theorem phi_from_scaled {l : ℝ≥0} (hl : 0 < l) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0) : Φ.bounded_pairwise_condition σ.X 0 := by
  intro i hi
  have k := Φ.phi_from_scaled i hi
  simp only [codimension_irreducible_component_dimension_3, smul_F_component, smul_H_component, inner_smul_right_normed_cone_structure] at k ⊢
  nlinarith [(mod_cast hl : (0 : ℝ) < l)]

theorem s_squared_equals_gamma {Y γ} (h : σ.compatibility_condition_extension_data_boundedness Y γ) (Φ : approximation_structure_probabilistic_independence_bounds Y 0)
    (hK : codimension_irreducible_component_dimension_3 (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) : Y.S ^ 2 = γ.integral_quadratic_expression σ.B.m :=
  galois_descent_heights.s_squared_equals_gamma Φ σ.S.src.one σ.S.tgt.one σ.eval_shift_hom σ.B hK h.eval_shift_hom

theorem scaled_phi_let_p {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0) :
    let P := σ.B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3
    p_adic_norm_formula (P.f 1) ^ 2 ≤ fin_sum_inclusion (σ.S.d.to_module_map Φ.H₀) (P.f 1) ∧
      p_adic_norm_formula (P.f 1) ^ 2 =
        (p + 1) ^ 2 * p_adic_norm_formula ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g :=
  galois_descent_heights.scaled_phi_let_p Φ σ.S.src.one σ.S.tgt.one σ.eval_shift_hom σ.B (σ.phi_from_scaled hl.1 Φ 2 le_rfl) hl
    (σ.scalar_compat_const l).eval_shift_hom

theorem exists_geodesic_segment {l : ℝ≥0} (hl : nonneg_measure_condition p σ.B.m l) (Φ : approximation_structure_probabilistic_independence_bounds (l • σ.X) 0) :
    let γ : bounded_measurable_function (p := p) := .const l
    p_adic_norm_formula Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.to_module_map Φ.H₀ = σ.S.d.to_module_map Φ.b ⊞₂ (σ.B.is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3).f 1 ∧
      fin_sum_inclusion (σ.S.d.to_module_map Φ.H₀) (σ.S.d.to_module_map Φ.b) = fin_sum_inclusion Φ.H₀ Φ.b ∧
      σ.S.d.to_module_map Φ.sig = σ.S.d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing ⊞₂ σ.B.tag_of γ.op_a γ.op_b 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.is_orthogonal_to_span_generalized δ).pairwise_condition_abbreviation i (σ.S.d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing) ∧
        fin_sum_inclusion (σ.S.d.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing) ((σ.B.is_orthogonal_to_span_generalized δ).f i) = 0 :=
  let ⟨h₁, h₂⟩ := σ.scaled_phi_let_p hl Φ
  orthogonal_family_cross_orthogonality.exists_geodesic_segment Φ σ.S.src.one σ.S.tgt.one σ.eval_shift_hom (σ.phi_from_scaled hl.1 Φ) (σ.scalar_compat_const l).eval_shift_hom h₁ h₂

end full_setup_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
