module

public import Proofs.quadratic_form_evaluation
public import Proofs.swap_comparison_bound
import Proofs.truncation_kernel_membership
import Proofs.approximation_independence
import Proofs.independent_family_properties
import Proofs.row_update_invariants
import Proofs.finprod_independent_family

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (Is is_pull_family top)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block.Is
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block.Is (top)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block.Is
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block.is_pull_family
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block.is_pull_family (field_ext_property_implies)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block.is_pull_family
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (measurable_function_is_renaming Z_satisfies_property_with_shift)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (on)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence (exists_basis_x)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_bdd_above_on_Ico
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_bdd_above_on_Ico (smul sub_2)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.measurable_bdd_above_on_Ico
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc (comp)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Loc
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (orthogonal_positive_inner_product_zero digit_injective swap_comparison_bound sum_map_congruence weighted_sum_add_scalar lifted_sum_preserves_relation)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (weighted_sum_projection)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence (finprod_single)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {η l : ℝ}

theorem indicator_binary_valued (η l μ : ℝ) : interval_indicator_probabilistic_independence_bounds_3 η l μ = 0 ∨ interval_indicator_probabilistic_independence_bounds_3 η l μ = 1 := by
  unfold interval_indicator_probabilistic_independence_bounds_3
  by_cases h : μ ∈ holds_for_small_eta η l <;> simp [h]

theorem complement_satisfies_admissibility (η l : ℝ) : measurable_bdd_above_on_Ico p (1 - interval_indicator_probabilistic_independence_bounds_3 η l) :=
  measurable_bdd_above_on_Ico.sub_2 (p := p) (measurable_bdd_above_on_Ico.const (p := p) 1) (indicator_measure_property (p := p) η l).1

omit [Fact p.Prime] in
theorem measurable_bdd_above_on_Ico.ite_bound {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : measurable_bdd_above_on_Ico p γ) (c : Prop) [Decidable c] :
    measurable_bdd_above_on_Ico p (if c then γ else 0) := by
  split_ifs
  · exact h
  · exact measurable_bdd_above_on_Ico.const 0

variable [W.IsDense]

theorem product_distribution_single_index {n k : ℕ} (hk : k < n) {L : saturation_set → ZMod (p ^ n)} (hL : proper_analytic_action_data L) (γ : ℝ → ℝ≥0) :
    digit_weighted_sum D n (fun i => if i = k then γ else 0) L = D.convolution_decomposition_under_partition γ (distribution_concentration_property p k ∘ L) := by
  unfold digit_weighted_sum
  have hz : ∀ i ∈ Finset.range n, D.convolution_decomposition_under_partition (if i = k then γ else 0) (distribution_concentration_property p i ∘ L) =
      if i = k then D.convolution_decomposition_under_partition γ (distribution_concentration_property p k ∘ L) else 0 := by
    intro i hi
    split_ifs with h
    · rw [h]
    · exact D.integrable_zero_2 (hL.comp (digit_injective (Finset.mem_range.1 hi)))
  rw [finite_sum_congruence_scaled_grid_lattice_3 hz]
  exact conditional_lift_independence.finprod_single (Finset.mem_range.2 hk) _

namespace convolution_step_function
open entropy_decomposition_determinant.normed_smul_metric_space
private noncomputable def convolution_of_level_j_distributions (D : dense_data_structure W) (η l : ℝ) (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : saturation_set → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  digit_weighted_sum D (j + 1) (piecewise_weight_coefficient η l j ϱ γ) (matrix_weighted_pair_combination E₁ E₂ v) ⊞₂ digit_weighted_sum D (j + 1) (piecewise_weight_coefficient η l j ϱ 0)
      (one_point_swap_combo E₁ E₂ v)

private noncomputable def convolution_with_weight_split (D : dense_data_structure W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : saturation_set → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  D.convolution_decomposition_under_partition (γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l)) (one_point_linear_combo (distribution_concentration_property p 0 ∘ E₁) (distribution_concentration_property p 0 ∘ E₂) v) ⊞₂
    D.convolution_decomposition_under_partition (γ * interval_indicator_probabilistic_independence_bounds_3 η l) (one_point_linear_combo (distribution_concentration_property p j ∘ E₁) (distribution_concentration_property p j ∘ E₂) v)

variable {j : ℕ} {ϱ : ℝ≥0} {γ : ℝ → ℝ≥0} {E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))}

private theorem scaled_complement_admissible (hγ : measurable_bdd_above_on_Ico p γ) : measurable_bdd_above_on_Ico p (γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l)) :=
  hγ.mul (complement_satisfies_admissibility η l)

private theorem scaled_indicator_admissible_step_function_convolution_annihilator (hγ : measurable_bdd_above_on_Ico p γ) : measurable_bdd_above_on_Ico p (γ * interval_indicator_probabilistic_independence_bounds_3 η l) :=
  hγ.mul (indicator_measure_property η l)

private theorem step_function_decomposition_step_function_convolution_annihilator (hU : proper_analytic_action_data (pair_height_add E₁ E₂)) (hγ : measurable_bdd_above_on_Ico p γ)
    (v : OnePoint (ZMod p)) :
    convolution_with_weight_split D η l j γ E₁ E₂ v = digit_weighted_sum D (j + 1)
      ((fun i => if i = 0 then γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l) else 0) + fun i => if i = j then γ *
          interval_indicator_probabilistic_independence_bounds_3 η l else 0)
      (matrix_weighted_pair_combination E₁ E₂ v) := by
  have h_f : proper_analytic_action_data (matrix_weighted_pair_combination E₁ E₂ v) := (indep_pair_iff_probabilistic_independence_bounds_3.1 (satisfies_property_probabilistic_independence_bounds v hU)).1
  rw [(weight_family_linearity (fun i => (scaled_complement_admissible hγ).ite_bound (i = 0))
      (fun i => (scaled_indicator_admissible_step_function_convolution_annihilator hγ).ite_bound (i = j)) 1 h_f).1, product_distribution_single_index (Nat.succ_pos j) h_f,
      product_distribution_single_index (Nat.lt_succ_self j) h_f,
    commute_with_frobenius_index_lt E₁ E₂ v (Nat.succ_pos j), commute_with_frobenius_index_lt E₁ E₂ v (Nat.lt_succ_self j)]
  rfl

private theorem scaled_step_linearity (hU : proper_analytic_action_data (pair_height_add E₁ E₂)) (hγ : measurable_bdd_above_on_Ico p γ) (v : OnePoint (ZMod p)) :
    convolution_of_level_j_distributions D η l j ϱ γ E₁ E₂ v = ϱ • lifted_quadratic_form_pairing D η l j E₁ E₂ ⊞₂ convolution_with_weight_split D η l j γ E₁ E₂ v := by
  classical
  have u_ne_zero_2 := satisfies_property_probabilistic_independence_bounds v hU
  obtain ⟨h_indep_pair, indep_pair_bound, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 u_ne_zero_2
  obtain ⟨prob_indep_bounds, h_prob_indep_7, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨𝒦, cone_indep_bounds⟩ := existence_of_kernel_family (E := ![matrix_weighted_pair_combination E₁ E₂ v, one_point_swap_combo E₁ E₂ v]) D (equidistributed_pair_iff.2 u_ne_zero_2)
  have hA1 : measurable_bdd_above_on_Ico p (interval_indicator_probabilistic_independence_bounds_3 η l) := indicator_measure_property η l
  set A : ℕ → ℝ → ℝ≥0 := fun i => if i < j then interval_indicator_probabilistic_independence_bounds_3 η l else 0 with ha_def_2
  set B : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l) else 0 with b_def
  set B' : ℕ → ℝ → ℝ≥0 := fun i => if i = j then γ * interval_indicator_probabilistic_independence_bounds_3 η l else 0 with abs_value_witness
  have lt_max_right : ∀ i, measurable_bdd_above_on_Ico p (A i) := fun i => hA1.ite_bound _
  have d_pow_d_pos : ∀ i, measurable_bdd_above_on_Ico p (B i) := fun i => (scaled_complement_admissible hγ).ite_bound _
  have bdd_above_condition_2 : ∀ i, measurable_bdd_above_on_Ico p (B' i) := fun i => (scaled_indicator_admissible_step_function_convolution_annihilator hγ).ite_bound _
  have hBB' : ∀ i, measurable_bdd_above_on_Ico p ((B + B') i) := fun i => measurable_bdd_above_on_Ico.add (d_pow_d_pos i) (bdd_above_condition_2 i)
  have hP : piecewise_weight_coefficient η l j ϱ γ = ϱ • A + (B + B') := by
    funext i μ
    simp only [piecewise_weight_coefficient, ha_def_2, b_def, abs_value_witness, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp [add_assoc]
  have hP0 : piecewise_weight_coefficient η l j ϱ 0 = ϱ • A := by
    funext i μ
    simp only [piecewise_weight_coefficient, ha_def_2, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have measurable_bdd_above_smul : ∀ i, measurable_bdd_above_on_Ico p ((ϱ • A) i) := fun i => measurable_bdd_above_on_Ico.smul (lt_max_right i) ϱ
  have hsum := weight_family_linearity (D := D) measurable_bdd_above_smul hBB' 0 h_indep_pair
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ {E : saturation_set → ZMod (p ^ (j + 1))}, proper_analytic_action_data E → digit_weighted_sum D (j + 1) (ϱ • A) E = ϱ • digit_weighted_sum D
      (j + 1) A E :=
    fun hE => (weight_family_linearity (D := D) lt_max_right lt_max_right ϱ hE).2.1
  have bound_monotone_exponent : ∀ {E : saturation_set → ZMod (p ^ (j + 1))}, proper_analytic_action_data E → digit_weighted_sum D (j + 1) A E =
      (constant_gamma_eta D η l j).up (j + 1) E :=
    fun hE => (distribution_up_truncation (D := D) (Nat.le_succ j) (γ := fun _ => interval_indicator_probabilistic_independence_bounds_3 η l) (fun _ => hA1) hE).symm
  have smear_eq_sum_elim : digit_weighted_sum D (j + 1) (B + B') (matrix_weighted_pair_combination E₁ E₂ v) = convolution_with_weight_split D η l j γ E₁ E₂ v :=
    (step_function_decomposition_step_function_convolution_annihilator hU hγ v).symm
  have power_bound_formula : digit_weighted_sum D (j + 1) (B + B') (matrix_weighted_pair_combination E₁ E₂ v) ∈ 𝒦 :=
      by simpa using filtration_structure_probabilistic_independence_bounds.digit_weighted_sum cone_indep_bounds hBB' 0
  have h_flat := cone_indep_bounds.flat
  have smul_digit_sum := h_flat.smul ϱ (digit_weighted_sum D (j + 1) A (matrix_weighted_pair_combination E₁ E₂ v))
      (by simpa using filtration_structure_probabilistic_independence_bounds.digit_weighted_sum cone_indep_bounds lt_max_right 0)
  have h_smul_sum := h_flat.smul ϱ (digit_weighted_sum D (j + 1) A (one_point_swap_combo E₁ E₂ v))
      (by simpa using filtration_structure_probabilistic_independence_bounds.digit_weighted_sum cone_indep_bounds lt_max_right 1)
  unfold convolution_of_level_j_distributions lifted_quadratic_form_pairing
  rw [hP, hP0, hsum.1, aeval_scaling_homogeneous_norm_and_integral_dependence h_indep_pair, aeval_scaling_homogeneous_norm_and_integral_dependence indep_pair_bound, h_flat.shift_associativity smul_digit_sum power_bound_formula h_smul_sum, op_commutativity _ (ϱ • _),
    ← h_flat.shift_associativity smul_digit_sum h_smul_sum power_bound_formula, ← box_equivariant, same_delta_energy_decomposition v hU lt_max_right (D := D), bound_monotone_exponent prob_indep_bounds, bound_monotone_exponent h_prob_indep_7,
    smear_eq_sum_elim]


private theorem step_function_annihilator_exists (hU : proper_analytic_action_data (pair_height_add E₁ E₂)) (hγ : measurable_bdd_above_on_Ico p γ) :
    ∃ n', step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (lifted_quadratic_form_pairing D η l j E₁ E₂) n' ∧ is_nonpositive_on_special_set (lifted_quadratic_form_pairing D η l j E₁ E₂) ∧
      (∀ x, global_stabilizer x → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (lifted_quadratic_form_pairing D η l j E₁ E₂) n' x ∧ fin_sum_inclusion (lifted_quadratic_form_pairing D η l j E₁ E₂) x = 0) ∧
      ∀ v, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (lifted_quadratic_form_pairing D η l j E₁ E₂) n' (convolution_with_weight_split D η l j γ E₁ E₂ v) ∧
        fin_sum_inclusion (convolution_with_weight_split D η l j γ E₁ E₂ v) (lifted_quadratic_form_pairing D η l j E₁ E₂) = 0 := by
  classical
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have hA : measurable_bdd_above_on_Ico p (interval_indicator_probabilistic_independence_bounds_3 η l) := indicator_measure_property η l
  have p_j_eq_two_false : ∀ μ, interval_indicator_probabilistic_independence_bounds_3 η l μ = 0 ∨ interval_indicator_probabilistic_independence_bounds_3 η l μ = 1 := indicator_binary_valued η l
  set a : ℕ → ℝ → ℝ≥0 := fun i => if i < j then interval_indicator_probabilistic_independence_bounds_3 η l else 0 with a_norm_sq
  set c : ℕ → ℝ → ℝ≥0 := fun i => if i < j then 1 - interval_indicator_probabilistic_independence_bounds_3 η l else 1 with h_c_def
  have ha : ∀ i, measurable_bdd_above_on_Ico p (a i) := fun i => hA.ite_bound _
  have hc : ∀ i, measurable_bdd_above_on_Ico p (c i) := fun i => by
    simp only [c]; split_ifs; exacts [complement_satisfies_admissibility η l, measurable_bdd_above_on_Ico.const 1]
  have hac : a + c = fun _ => 1 := by
    funext i μ
    by_cases h : i < j
    · rcases p_j_eq_two_false μ with e | e <;> simp [a, c, h, e]
    · simp [a, c, h]
  have hV : lifted_quadratic_form_pairing D η l j E₁ E₂ = digit_weighted_sum D (j + 1) a E₁ ⊞₂ digit_weighted_sum D (j + 1) a E₂ :=
    congrArg₂ (· ⊞₂ ·) (distribution_up_truncation (Nat.le_succ j) (fun _ => hA) h₁)
        (distribution_up_truncation (Nat.le_succ j) (fun _ => hA) h₂)
  set witt_index_inr_inr_inr_inl := digit_weighted_sum D (j + 1) c E₁ ⊞₂ digit_weighted_sum D (j + 1) c E₂ with witt_index_eq
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hU
  obtain ⟨𝒦, cone_indep_bounds⟩ := existence_of_kernel_family (n := j + 1) D (equidistributed_pair_iff.2 hU)
  have hmem : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_on_Ico p (δ i)) →
      digit_weighted_sum D (j + 1) δ E₁ ⊞₂ digit_weighted_sum D (j + 1) δ E₂ ∈ 𝒦 := fun hδ =>
    cone_indep_bounds.flat.box _ (cone_indep_bounds.digit_weighted_sum hδ 0) _ (cone_indep_bounds.digit_weighted_sum hδ 1)
  have h_homogeneous : B.kernel_refines_block_move (fun ω α => ![E₁, E₂] α ω) := fun {ω ω'} h => by
    rw [← hB] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show (E₁ ω, E₂ ω) = (E₁ ω', E₂ ω') from h)
    funext α; fin_cases α <;> simp [h1, h2]
  have hon : ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ B.is_pull_family x := fun x hx =>
    ⟨cone_indep_bounds.valid_implies_well_formed x hx, stabilizer_of_coloring.on (cone_indep_bounds.fix x hx) h_homogeneous⟩
  have m₁ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_on_Ico p (δ i)) → digit_weighted_sum D (j + 1) δ E₁ ∈ 𝒦 :=
    fun hδ => cone_indep_bounds.digit_weighted_sum hδ 0
  have m₂ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_on_Ico p (δ i)) → digit_weighted_sum D (j + 1) δ E₂ ∈ 𝒦 :=
    fun hδ => cone_indep_bounds.digit_weighted_sum hδ 1
  have hsum : lifted_quadratic_form_pairing D η l j E₁ E₂ ⊞₂ witt_index_inr_inr_inr_inl = partition_block.top W B := by
    rw [hV, witt_index_eq, cone_indep_bounds.flat.parallelogram_law_multilinear_form_constructions (m₁ ha) (m₂ ha) (m₁ hc) (m₂ hc),
      ← (weight_family_linearity ha hc 1 h₁).1, ← (weight_family_linearity ha hc 1 h₂).1, hac,
      unit_weight_recovers_W h₁, unit_weight_recovers_W h₂, ← (indep_pair_map_add_and_orthogonal h₁₂).1,
      partition_block.Is.top hB]
  have hs_witness : lifted_quadratic_form_pairing D η l j E₁ E₂ ∈ 𝒦 := hV ▸ hmem ha
  obtain ⟨h_le_two_s_minus_t, h_tag_negate_prop, h_swap_sum, asymptotic_coefficient_limit⟩ := swap_sum_components (hon _ hs_witness) (hon _ (hmem hc)) hsum
  refine ⟨_, h_le_two_s_minus_t, (hon _ hs_witness).1, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨k, e, -⟩ := orthogonal_positive_inner_product_zero h_le_two_s_minus_t ⟨(hon _ hs_witness).1, partition_block.is_pull_family.field_ext_property_implies (hon _ hs_witness).2⟩
      ⟨h_tag_negate_prop, partition_block.is_pull_family.field_ext_property_implies h_swap_sum⟩ hx
    exact ⟨k, e⟩
  have hFG := satisfies_property_probabilistic_independence_bounds v hU
  obtain ⟨hF, hG, h_prob_bound_3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hFG
  obtain ⟨h_filtration, h_filtration_2⟩ := existence_of_kernel_family (n := j + 1) D (equidistributed_pair_iff.2 hFG)
  have h_good_hypotheses : lifted_quadratic_form_pairing D η l j E₁ E₂ = digit_weighted_sum D (j + 1) a (matrix_weighted_pair_combination E₁ E₂ v) ⊞₂ digit_weighted_sum D (j + 1) a
      (one_point_swap_combo E₁ E₂ v) :=
    hV.trans (same_delta_energy_decomposition v hU ha).symm
  have h_finite_dim_sub : lifted_quadratic_form_pairing D η l j E₁ E₂ ∈ h_filtration := h_good_hypotheses ▸ h_filtration_2.flat.box _ (h_filtration_2.digit_weighted_sum ha 0) _ (h_filtration_2.digit_weighted_sum ha 1)
  have h_witt_mem : witt_index_inr_inr_inr_inl ∈ h_filtration := by
    rw [witt_index_eq, ← same_delta_energy_decomposition v hU hc]; exact h_filtration_2.flat.box _ (h_filtration_2.digit_weighted_sum hc 0) _ (h_filtration_2.digit_weighted_sum hc 1)
  set b : ℕ → ℝ → ℝ≥0 :=
    (fun i => if i = 0 then γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l) else 0) + fun i => if i = j then γ * interval_indicator_probabilistic_independence_bounds_3 η l
        else 0 with b_def_2
  have hb : ∀ i, measurable_bdd_above_on_Ico p (b i) := fun i => ((scaled_complement_admissible hγ).ite_bound _).add
      ((scaled_indicator_admissible_step_function_convolution_annihilator hγ).ite_bound _)
  have hu : convolution_with_weight_split D η l j γ E₁ E₂ v = digit_weighted_sum D (j + 1) b (matrix_weighted_pair_combination E₁ E₂ v) :=
    step_function_decomposition_step_function_convolution_annihilator hU hγ v
  have hum : convolution_with_weight_split D η l j γ E₁ E₂ v ∈ h_filtration := hu ▸ h_filtration_2.digit_weighted_sum hb 0
  have h_kernel_refines_block_move : B.kernel_refines_block_move (fun ω α => ![matrix_weighted_pair_combination E₁ E₂ v, one_point_swap_combo E₁ E₂ v] α ω) := fun {ω ω'} h =>
    (equivalence_of_kernels.equiv_extension_pointwise_iff (pair_satisfies_relation E₁ E₂ v) ω ω').1 (h_homogeneous h)
  refine ⟨(asymptotic_coefficient_limit _ (stabilizer_of_coloring.on (h_filtration_2.fix _ hum) h_kernel_refines_block_move)).2 (le_of_eq ?_), ?_⟩
  · rw [← hsum]
    exact h_filtration_2.flat.add _ h_finite_dim_sub _ h_witt_mem _ hum
  have digit_sum_mem : digit_weighted_sum D (j + 1) a (matrix_weighted_pair_combination E₁ E₂ v) ∈ h_filtration := h_filtration_2.digit_weighted_sum ha 0
  have h_digit_weighted_2 : digit_weighted_sum D (j + 1) a (one_point_swap_combo E₁ E₂ v) ∈ h_filtration := h_filtration_2.digit_weighted_sum ha 1
  rw [h_good_hypotheses, h_filtration_2.flat.add _ digit_sum_mem _ h_digit_weighted_2 _ hum, hu]
  have hnb := weight_family_is_admissible (D := D) (j := j + 1) hb
  rw [inner_indep_families_zero h_prob_bound_3 (hnb.valid_implies_well_formed _ hF) (Eqv.span_implies hnb.eqv hF)
      (Eqv.span_implies (weight_family_is_admissible (D := D) (j := j + 1) ha).eqv hG),
    (weight_family_linearity hb ha 1 hF).2.2, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : ∀ μ, b i μ * a i μ = 0 := fun μ => by
    by_cases h : i < j
    · have hij : i ≠ j := Nat.ne_of_lt h
      by_cases h0 : i = 0
      · subst h0
        rcases p_j_eq_two_false μ with e | e <;> simp [a, b, h, hij, e]
      · simp [a, b, h, hij, h0]
    · simp [a, h]
  simp [← NNReal.coe_mul, hz]

private theorem step_function_norm_squared (embed_extended_into_augmented : valid_params_probabilistic_independence_bounds p η l) (hU : proper_analytic_action_data (pair_height_add E₁ E₂)) :
    p_adic_norm_formula (lifted_quadratic_form_pairing D η l j E₁ E₂) ^ 2 = 2 * (j * log_ratio_expr η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have hp3 : 3 ≤ p := le_trans (by norm_num) embed_extended_into_augmented.prime_bound_3
  have hA : measurable_bdd_above_on_Ico p (interval_indicator_probabilistic_independence_bounds_3 η l) := indicator_measure_property η l
  have hr₁ : proper_analytic_action_data (truncated_composition_in_kernel p j ∘ E₁) := proper_analytic_action_data.comp h₁ (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j))
  have hr₂ : proper_analytic_action_data (truncated_composition_in_kernel p j ∘ E₂) := proper_analytic_action_data.comp h₂ (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j))
  have smear_eq_sum_elim : ∀ i : ℕ, measurable_bdd_above_on_Ico p ((fun _ : ℕ => interval_indicator_probabilistic_independence_bounds_3 η l) i) := fun _ => hA
  have h_transform_valid := weight_family_is_admissible (D := D) (j := j) smear_eq_sum_elim
  have hsq : ∀ {E : saturation_set → ZMod (p ^ j)}, proper_analytic_action_data E → p_adic_norm_formula (digit_weighted_sum D j (fun _ => interval_indicator_probabilistic_independence_bounds_3 η l) E) ^ 2 =
      j * log_ratio_expr η := by
    intro E hE
    rw [← norm_sq_eq_sq_norm, (weight_family_linearity smear_eq_sum_elim smear_eq_sum_elim 1 hE).2.2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, dense_data_structure.dense_system_measure_is_canonical D hp3, ← (valid_params_probabilistic_independence_bounds.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv embed_extended_into_augmented).1]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    rcases indicator_binary_valued η l μ with h | h <;> simp [h]
  have hip : fin_sum_inclusion (digit_weighted_sum D j (fun _ => interval_indicator_probabilistic_independence_bounds_3 η l) (truncated_composition_in_kernel p j ∘ E₁))
      (digit_weighted_sum D j (fun _ => interval_indicator_probabilistic_independence_bounds_3 η l) (truncated_composition_in_kernel p j ∘ E₂)) = 0 :=
    inner_indep_families_zero (Indep.mono h₁₂ (independent_family_measure.measurable_function_is_renaming E₁ (truncated_composition_in_kernel p j))
        (independent_family_measure.measurable_function_is_renaming E₂ (truncated_composition_in_kernel p j)))
      (h_transform_valid.valid_implies_well_formed _ hr₁) (Eqv.span_implies h_transform_valid.eqv hr₁) (Eqv.span_implies h_transform_valid.eqv hr₂)
  show p_adic_norm_formula (digit_weighted_sum D j (fun _ => interval_indicator_probabilistic_independence_bounds_3 η l) (truncated_composition_in_kernel p j ∘ E₁) ⊞₂ digit_weighted_sum D j (fun _ => interval_indicator_probabilistic_independence_bounds_3 η l)
      (truncated_composition_in_kernel p j ∘ E₂)) ^ 2 = _
  rw [norm_sq_expansion, hsq hr₁, hsq hr₂, hip]
  ring

private theorem unit_determinant_preserved_under_truncation (hU : proper_analytic_action_data (pair_height_add E₁ E₂)) {i : ℕ} (hi : i < j + 1)
    (v : OnePoint (ZMod p)) :
    proper_analytic_action_data (one_point_linear_combo (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂) v) :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 (single_update_comb_eq (frobenius_satisfies_property hU hi) v).1).1

private theorem step_function_unit_determinant_pair {e e' : saturation_set → ZMod p} (v : OnePoint (ZMod p)) :
    measurable_wrt (one_point_linear_combo e e' v) (pair_height_add e e') := by
  cases v with
  | infty => exact independent_family_measure.Z_satisfies_property_with_shift e e'
  | coe s => exact independent_family_measure.measurable_function_is_renaming (pair_height_add e e') fun x => x.1 + (s.val : ZMod p) * x.2

private theorem independence_of_truncated_pairs (hU : proper_analytic_action_data (pair_height_add E₁ E₂)) (hj : 0 < j) :
    Indep (pair_height_add (distribution_concentration_property p 0 ∘ E₁) (distribution_concentration_property p 0 ∘ E₂)) (pair_height_add (distribution_concentration_property p j ∘ E₁) (distribution_concentration_property p j ∘ E₂)) := by
  have h := multivariate_to_univariate (equidistributed_pair_iff.2 hU)
  exact indep_from_predicate_partition h (fun a => (a.2 : ℕ) = 0)
      (fun _ _ hω => Prod.ext (hω (0, 0) rfl) (hω (1, 0) rfl))
    fun _ _ hω => Prod.ext (hω (0, ⟨j, by omega⟩) (by simp; omega))
      (hω (1, ⟨j, by omega⟩) (by simp; omega))

private theorem complementary_product_vanishes (μ : ℝ) : (γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l)) μ * (γ * interval_indicator_probabilistic_independence_bounds_3 η l) μ = 0 := by
  rcases indicator_binary_valued η l μ with h | h <;> simp [h]

private theorem complementary_sum_equals_gamma : γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l) + γ * interval_indicator_probabilistic_independence_bounds_3 η l = γ := by
  funext μ
  rcases indicator_binary_valued η l μ with h | h <;> simp [h]

omit [admissible_structure_entropy_decomposition_determinant.IsDense W] in
private theorem dependent_sum_preserves_relation {n n' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {σ : Type} (t : Finset σ)
    (u : σ → W.M.F)
    (hu : ∀ i ∈ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (u i)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (span_of_finset_pairwise t u) := by
  simp only [← Finset.mem_toList] at hu; unfold span_of_finset_pairwise; generalize t.toList = L at hu
  induction L with
  | nil => exact (h.bilinear_form_tau_equivalence 0).2 (by simp)
  | cons a L ih => exact h.between_add_closed (hu a (by simp)) (ih fun i hi => hu i (by simp [hi]))

private theorem loc_implies_indep_trivial {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) : Indep Z fun _ : saturation_set => () :=
  ⟨one_point_weighted_sum_probabilistic_independence_bounds, Loc.comp one_point_weighted_sum_probabilistic_independence_bounds fun _ => (), fun c z => by
    rw [independent_family_measure.probability_of_true_event (fun _ => Subsingleton.elim _ _ : ∀ _ : saturation_set, () = z), mul_one]
    simp⟩

private theorem combined_step_annihilator_exists (hU : proper_analytic_action_data (pair_height_add E₁ E₂)) (hγ : measurable_bdd_above_on_Ico p γ) :
    ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) h_dense_subspace ∧
      (∀ x, global_stabilizer x → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) h_dense_subspace x ∧ fin_sum_inclusion
          (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) x = 0) ∧
      ∀ v, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) h_dense_subspace (convolution_of_level_j_distributions D η l j ϱ γ E₁ E₂ v) := by
  have threshold_bound_indexing_construction : proper_analytic_action_data fun ω α => ![E₁, E₂] α ω := equidistributed_pair_iff.2 hU
  obtain ⟨B, hB, -⟩ := proper_analytic_action_data.dep_surjective_index threshold_bound_indexing_construction (loc_implies_indep_trivial threshold_bound_indexing_construction.1)
  obtain ⟨h_dense_subspace, h_le_two_s_minus_t, ⟨h_exp_decay_bound, hXB⟩, ⟨h_complement, complement_result⟩, -, h_bit_decode_eq⟩ := existence_of_decomposition_probabilistic_independence_bounds (W := W) threshold_bound_indexing_construction hB
  refine ⟨h_dense_subspace, h_le_two_s_minus_t, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨h1, h2, -⟩ := orthogonal_positive_inner_product_zero h_le_two_s_minus_t ⟨h_exp_decay_bound, partition_block.is_pull_family.field_ext_property_implies hXB⟩ ⟨h_complement, partition_block.is_pull_family.field_ext_property_implies complement_result⟩ hx
    exact ⟨h1, h2⟩
  have joint_multiplicity : ∀ i, measurable_wrt (pair_height_add (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂))
      (fun ω α => distribution_concentration_property p i (![E₁, E₂] α ω)) :=
    fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
  have stabilizer_fixed : ∀ i < j + 1, ∀ x : W.M.F, stabilizer_of_coloring (pair_height_add (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ E₂)) x →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) h_dense_subspace x := fun i hi x hx =>
    h_bit_decode_eq i hi x (stabilizer_of_coloring.mono hx (joint_multiplicity i))
  unfold convolution_of_level_j_distributions digit_weighted_sum
  refine h_le_two_s_minus_t.between_add_closed (dependent_sum_preserves_relation h_le_two_s_minus_t _ _ fun i hi => ?_) (dependent_sum_preserves_relation h_le_two_s_minus_t _ _ fun i hi => ?_)
  · have hi' := Finset.mem_range.1 hi
    rw [commute_with_frobenius_index_lt E₁ E₂ v hi']
    exact stabilizer_fixed i hi' _ (evaluation_satisfies_probabilistic_independence_bounds_3 D (frobenius_satisfies_property hU hi') (weighted_function_satisfies_condition hγ i) v)
  · have hi' := Finset.mem_range.1 hi
    obtain ⟨h1, h2, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (frobenius_satisfies_property hU hi')
    have hP := weighted_function_satisfies_condition (p := p) (η := η) (l := l) (j := j) (ϱ := ϱ) (measurable_bdd_above_on_Ico.const 0) i
    rw [commute_with_frobenius_all E₁ E₂ v i]
    rcases v with _ | v
    exacts [stabilizer_fixed i hi' _ (stabilizer_of_coloring.mono (Eqv.span_implies (D.eqv _ hP) h1) fun _ _ e => congrArg Prod.fst e),
      stabilizer_fixed i hi' _ (stabilizer_of_coloring.mono (Eqv.span_implies (D.eqv _ hP) h2) fun _ _ e => congrArg Prod.snd e)]

end convolution_step_function

variable {j : ℕ} {E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))

include hE

open convolution_step_function in
theorem main_variance_bound_probabilistic_independence_bounds_2 (h : valid_params_probabilistic_independence_bounds p η l) {ϱ : ℝ≥0} {γ} (hγ : measurable_bdd_above_on_Ico p γ) {q y : divisibility_structure W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (evaluation_norm_bound : ∀ L, proper_analytic_action_data L → witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) (q L) (digit_weighted_with_piecewise_gamma D η l j ϱ γ L))
    (ny : ∀ L, proper_analytic_action_data L → witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) (y L) (digit_weighted_with_piecewise_gamma D η l j ϱ 0 L))
        (C : Finset (OnePoint (ZMod p))) (s) :
    p_adic_norm_formula (fibonacci_map_zmod_p p C (scaled_ker_projection q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * log_ratio_expr η) + ∫ μ, (existence_of_quadratic_form_Q C).choose μ (γ μ) ∂inverse_measure_on_Ico p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * log_ratio_expr η) + ∫ μ, (existence_of_quadratic_form_Q C).choose μ (γ μ) ∂inverse_measure_on_Ico p ≤
        p_adic_norm_formula (fibonacci_map_zmod_p p C (scaled_ker_projection q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      witt_congruence_pair (multilinear_form_from_evaluations W (j + 1) ![E₁, E₂]) (fibonacci_map_zmod_p p C (scaled_ker_projection q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • lifted_quadratic_form_pairing D η l j E₁ E₂ ⊞₂ weighted_convolution_mf D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, is_nonpositive_on_special_set (fibonacci_map_zmod_p p C (scaled_ker_projection q y E₁ E₂) s ⊞₂ t • multilinear_form_from_evaluations W (j + 1) ![E₁, E₂])) := by
  have h1 := scaled_complement_admissible (η := η) (l := l) hγ
  have h2 := scaled_indicator_admissible_step_function_convolution_annihilator (η := η) (l := l) hγ
  obtain ⟨h_dense_subspace, h_le_two_s_minus_t, hinv, h_weyl_norm⟩ := combined_step_annihilator_exists (D := D) (η := η) (l := l) (ϱ := ϱ) hE hγ
  have hc := swap_comparison_bound h_le_two_s_minus_t C (fun v _ => h_weyl_norm v) (fun v _ =>
    let ⟨complexification_tensor_lift_2, hL2, _⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (single_update_comb_eq hE v).1
    additive_energy_bound_probabilistic_independence_bounds v hE (le_trans (by norm_num) h.prime_bound_3) (weighted_function_satisfies_condition hγ)
        (weighted_function_satisfies_condition (measurable_bdd_above_on_Ico.const 0))
      (Eqv.span_implies hq complexification_tensor_lift_2) (Eqv.span_implies hy hL2) (evaluation_norm_bound _ complexification_tensor_lift_2) (ny _ hL2)) s
  obtain ⟨n', h_annihilator, -, h_diff_3, hV⟩ := step_function_annihilator_exists (D := D) (η := η) (l := l) (γ := γ) hE hγ
  have smear_eq_sum_elim : fibonacci_map_zmod_p p C (convolution_with_weight_split D η l j γ E₁ E₂) s = weighted_convolution_mf D η l j γ C E₁ E₂ s := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have e : convolution_with_weight_split D η l 0 γ E₁ E₂ = fun v =>
          D.convolution_decomposition_under_partition (γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l) + γ * interval_indicator_probabilistic_independence_bounds_3 η l) (one_point_linear_combo (distribution_concentration_property p 0 ∘ E₁) (distribution_concentration_property p 0 ∘ E₂) v) := by
        funext v
        rw [dense_data_structure.add D h1 h2 (unit_determinant_preserved_under_truncation hE (by omega) v)]
        rfl
      rw [e, weighted_convolution_mf]
      exact quadratic_form_additive_on_orthogonal D (frobenius_satisfies_property hE (by omega)) h1 C s h2 (complementary_product_vanishes)
    · exact dense_data_structure.convolution_split_over_finset D (frobenius_satisfies_property hE (by omega))
        (independence_of_truncated_pairs hE hj) h1 C _ (fun v _ => stabilizer_of_coloring.mono
          (Eqv.span_implies (D.eqv _ h2) (unit_determinant_preserved_under_truncation hE (by omega) v)) (step_function_unit_determinant_pair v)) s
  have height_bounds_all : fibonacci_map_zmod_p p C (convolution_of_level_j_distributions D η l j ϱ γ E₁ E₂) s =
      weighted_convolution_mf D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • lifted_quadratic_form_pairing D η l j E₁ E₂ := by
    rw [sum_map_congruence (fun v _ => (scaled_step_linearity hE hγ v).trans (op_commutativity _ _)),
      weighted_sum_add_scalar h_annihilator (fun v _ => (hV v).1) ϱ s, smear_eq_sum_elim]
  have orthogonal_levels : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (lifted_quadratic_form_pairing D η l j E₁ E₂) n' (weighted_convolution_mf D η l j γ C E₁ E₂ s) :=
    smear_eq_sum_elim ▸ lifted_sum_preserves_relation h_annihilator (fun v _ => (hV v).1) s
  have h_inner_zero : fin_sum_inclusion (lifted_quadratic_form_pairing D η l j E₁ E₂) (weighted_convolution_mf D η l j γ C E₁ E₂ s) = 0 := by
    rw [← smear_eq_sum_elim, weighted_sum_projection h_annihilator (fun v _ => (hV v).1) s]
    exact Finset.sum_eq_zero fun v _ => by rw [hermitian_trace_form_symmetric]; exact (hV v).2
  have h_eval_product : p_adic_norm_formula (weighted_convolution_mf D η l j γ C E₁ E₂ s) ^ 2 =
      ∫ μ, (existence_of_quadratic_form_Q C).choose μ (γ μ) ∂inverse_measure_on_Ico p := by
    have hm := dense_data_structure.dense_system_measure_is_canonical D (by have := h.prime_bound_3; omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [weighted_convolution_mf, ← quadratic_form_additive_on_orthogonal D (frobenius_satisfies_property hE (by omega)) h1 C s h2 (complementary_product_vanishes),
        complementary_sum_equals_gamma, integral_representation_of_quadratic_form D (frobenius_satisfies_property hE (by omega)) hγ C s, hm]
    · rw [weighted_convolution_mf, norm_sq_expansion, inner_indep_families_zero (independence_of_truncated_pairs hE hj)
        (quadratic_form_is_nonnegative D (frobenius_satisfies_property hE (by omega)) h1 C s)
            (quadratic_form_satisfies D (frobenius_satisfies_property hE (by omega)) h1 C s)
        (quadratic_form_satisfies D (frobenius_satisfies_property hE (by omega)) h2 C s), integral_representation_of_quadratic_form D
            (frobenius_satisfies_property hE (by omega)) h1 C s,
        integral_representation_of_quadratic_form D (frobenius_satisfies_property hE (by omega)) h2 C s, hm]
      obtain ⟨h_log_height_nonneg_2, hQi, -⟩ := (existence_of_quadratic_form_Q C).choose_spec
      have hfin : MeasureTheory.IsFiniteMeasure (inverse_measure_on_Ico p) := hm ▸ dense_data_structure.measure_is_finite_quadratic_form_energy_orthogonality D
      have hsupp : inverse_measure_on_Ico p (Set.Ico 1 (p : ℝ))ᶜ = 0 := hm ▸ dense_data_structure.measure_complement_ico_zero D
      rw [mul_zero, add_zero, ← MeasureTheory.integral_add (hQi _ h1 _ hfin hsupp)
          (hQi _ h2 _ hfin hsupp)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
      rcases indicator_binary_valued η l μ with h | h <;> simp [h, h_log_height_nonneg_2]
  have hnorm : p_adic_norm_formula (fibonacci_map_zmod_p p C (convolution_of_level_j_distributions D η l j ϱ γ E₁ E₂) s) ^ 2 =
      2 * ((C.card : ℝ) * ϱ) ^ 2 * (j * log_ratio_expr η) +
        ∫ μ, (existence_of_quadratic_form_Q C).choose μ (γ μ) ∂inverse_measure_on_Ico p := by
    rw [height_bounds_all, norm_sq_expansion, norm_smul_nnreal, h_eval_product,
      inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric, h_inner_zero, mul_pow, step_function_norm_squared h hE]
    push_cast; ring
  have h_nonpositive : is_nonpositive_on_special_set (weighted_convolution_mf D η l j γ C E₁ E₂ s) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [weighted_convolution_mf, ← quadratic_form_additive_on_orthogonal D (frobenius_satisfies_property hE (by omega)) h1 C s h2 (complementary_product_vanishes),
        complementary_sum_equals_gamma]
      exact quadratic_form_is_nonnegative D (frobenius_satisfies_property hE (by omega)) hγ C s
    · exact (indep_box_projection_eq (independence_of_truncated_pairs hE hj) (quadratic_form_is_nonnegative D (frobenius_satisfies_property hE (by omega)) h1 C s)
        (quadratic_form_satisfies D (frobenius_satisfies_property hE (by omega)) h1 C s)
            (quadratic_form_satisfies D (frobenius_satisfies_property hE (by omega)) h2 C s)).2
        (quadratic_form_is_nonnegative D (frobenius_satisfies_property hE (by omega)) h2 C s)
  have h_nonpos_on_special : is_nonpositive_on_special_set (fibonacci_map_zmod_p p C (convolution_of_level_j_distributions D η l j ϱ γ E₁ E₂) s) := by
    intro x hx
    rw [height_bounds_all, hermitian_trace_form_symmetric, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.linear_additivity_under_row_update_invariant h_annihilator orthogonal_levels (h_diff_3 x hx).1, hermitian_trace_form_symmetric x
        (lifted_quadratic_form_pairing D η l j E₁ E₂),
      (h_diff_3 x hx).2, mul_zero, add_zero, hermitian_trace_form_symmetric]
    exact h_nonpositive x hx
  refine ⟨?_, fun heq h3 hs => ?_⟩
  · exact hnorm ▸ pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hc.1 2
  · rw [← hnorm] at heq
    have hn := hc.2 (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg_normed_cone_structure_3 _) heq) h3 hs
    exact ⟨by rw [height_bounds_all, op_commutativity] at hn; exact hn, witt_congruence_pair.valid_implies_well_formed h_le_two_s_minus_t
        (lifted_sum_preserves_relation h_le_two_s_minus_t (fun v _ => h_weyl_norm v) s) hn h_nonpos_on_special hinv⟩

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
