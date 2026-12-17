module

public import Proofs.extremal_norm_evaluation
import Proofs.inner_product_convergence
import Proofs.geometric_exponent_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

def bounded_measurable_function {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace bounded_measurable_function
variable {p : ℕ}
theorem const_measurable_bdd_above (c : ℝ≥0) : Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
def const (c : ℝ≥0) : bounded_measurable_function (p := p) := ⟨fun _ => c, const_measurable_bdd_above c⟩
theorem add_meas_bdd_above (γ γ' : bounded_measurable_function (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  refine ⟨γ.2.1.add γ'.2.1, C + C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
def add (γ γ' : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := ⟨_, add_meas_bdd_above γ γ'⟩
theorem smul_meas_bdd_above (c : ℝ≥0) (γ : bounded_measurable_function (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.const_mul c, c * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) c
def smul (c : ℝ≥0) (γ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := ⟨_, smul_meas_bdd_above c γ⟩
theorem sub_meas_bdd_above (γ γ' : bounded_measurable_function (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.sub γ'.2.1, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hC ⟨μ, hμ, rfl⟩)
def sub_bounded_measurable_valuations (γ γ' : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := ⟨_, sub_meas_bdd_above γ γ'⟩
def ceil_power_scale (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem ceil_power_meas_bdd_above [Fact p.Prime] (γ : bounded_measurable_function (p := p)) : Measurable (fun μ => (ceil_power_scale p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (ceil_power_scale p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, p * C, ?_⟩
  · refine Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
    exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      (((hγ.div measurable_id).log.div_const _).ceil)
  · rintro _ ⟨μ, hμ, rfl⟩
    have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
    rw [Real.toNNReal_le_iff_le_coe, ceil_power_scale]
    split_ifs with h
    · exact NNReal.coe_nonneg _
    · have h₁ := geometric_sequence_bounds.mem_3 hp (lt_of_le_of_ne (γ.1 μ).2 (Ne.symm h)) (one_pos.trans_le hμ.1)
      exact h₁.2.le.trans (mul_le_mul_of_nonneg_left hle (by linarith))
def ceil_power_op [Fact p.Prime] (γ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := ⟨_, ceil_power_meas_bdd_above γ⟩
def op_a [Fact p.Prime] (γ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := γ.ceil_power_op.sub_bounded_measurable_valuations (γ.smul ((p + 1) / 2))
def op_b [Fact p.Prime] (γ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) := (γ.smul ((p + 1) / 2)).sub_bounded_measurable_valuations γ.ceil_power_op
def main_integral (γ : bounded_measurable_function (p := p)) (m : Measure ℝ) : ℝ := ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - ceil_power_scale p (γ.1 μ) μ) ^ 2 ∂m
end bounded_measurable_function
def nonneg_measure_condition (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | bounded_measurable_function.ceil_power_scale p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
structure measure_supported_on_interval_with_add_smul_inner_product_axioms (X : full_equivalence_data a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  invariant_extends_to_all_levels : bounded_measurable_function (p := p) → full_equivalence_data a
  add : ∀ γ γ' h_bounded_meas : bounded_measurable_function, (∀ μ, h_bounded_meas.1 μ = γ.1 μ + γ'.1 μ) → (invariant_extends_to_all_levels γ).good_tuple_structure_growth_sequence_moments (invariant_extends_to_all_levels γ') (invariant_extends_to_all_levels h_bounded_meas)
  smul : ∀ (c : ℝ≥0) (γ γ' : bounded_measurable_function), (∀ μ, γ'.1 μ = c * γ.1 μ) → (invariant_extends_to_all_levels γ').Eqv (c • invariant_extends_to_all_levels γ)
  up_n_eq_low_iff : ∀ γ γ', (invariant_extends_to_all_levels γ).f_zero_distance (invariant_extends_to_all_levels γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (invariant_extends_to_all_levels (.const 1)).Eqv X
  indicator_is_extremal : ∀ (I : Set ℝ) (γ : bounded_measurable_function), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (invariant_extends_to_all_levels γ).is_extremal_condition
namespace measure_supported_on_interval_with_add_smul_inner_product_axioms
open full_equivalence_data inner_product_convergence
variable {X : full_equivalence_data a} (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X)
theorem Le_implies_mem (γ γ') : all_four_evals_vanish (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels γ') := (B.add γ γ' (γ.add γ') fun _ => rfl).1
theorem const_smul_eqv (l : ℝ≥0) : (B.invariant_extends_to_all_levels (.const l)).Eqv (l • X) :=
  equiv_trans_inner_product_convergence (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (equivalence_preserved_under_scaling B.one l)
theorem ae_mem_Ico_one_p : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.supp
theorem integral_congr_on_Ico {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.ae_mem_Ico_one_p.mono h)
theorem X_memLp_two (γ : bounded_measurable_function (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.ae_mem_Ico_one_p.mono fun μ hμ => ?_)
  rw [NNReal.norm_eq]
  exact hC ⟨μ, hμ, rfl⟩
theorem linear_gaussian_integrable (γ γ' : bounded_measurable_function (p := p)) : Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.X_memLp_two γ).integrable_mul (B.X_memLp_two γ')
theorem integral_linear_combination_squared_pairwise_distance_and_global_maps (s t : ℝ) (γ γ' : bounded_measurable_function (p := p)) : ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * f_zero_distance (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels γ) + t ^ 2 * f_zero_distance (B.invariant_extends_to_all_levels γ') (B.invariant_extends_to_all_levels γ') -
      2 * s * t * f_zero_distance (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels γ') := by
  have h₁ := (B.linear_gaussian_integrable γ γ).const_mul (s ^ 2)
  have h₂ := (B.linear_gaussian_integrable γ' γ').const_mul (t ^ 2)
  have h₃ := (B.linear_gaussian_integrable γ γ').const_mul (2 * s * t)
  simp only [B.up_n_eq_low_iff, ← integral_const_mul]
  rw [← integral_add h₁ h₂]
  exact (B.integral_congr_on_Ico fun μ _ => by ring).trans (integral_sub (h₁.add h₂) h₃)
theorem integral_difference_squared (γ γ' : bounded_measurable_function (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    f_zero_distance (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels γ) + f_zero_distance (B.invariant_extends_to_all_levels γ') (B.invariant_extends_to_all_levels γ') - 2 * f_zero_distance (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels γ') := by
  simpa using B.integral_linear_combination_squared_pairwise_distance_and_global_maps 1 1 γ γ'
theorem rep_distance_squared (γ γ') : dist ((B.invariant_extends_to_all_levels γ).f 0) ((B.invariant_extends_to_all_levels γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.invariant_extends_to_all_levels γ).h 0) ((B.invariant_extends_to_all_levels γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [dual_dist_fh_equal (B.Le_implies_mem γ γ'), dist_sq_law_of_cosines_inner_product_convergence_2, integral_difference_squared, and_self]
theorem ae_eq_implies_equiv {γ γ' : bounded_measurable_function} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels γ') := by
  refine equiv_of_le_and_nonpos_inner (B.Le_implies_mem γ γ') (le_of_eq ?_)
  rw [← integral_difference_squared]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem add_preserved_under_map {γ γ' h_bounded_meas : bounded_measurable_function} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_bounded_meas.1 μ = γ.1 μ + γ'.1 μ) :
    good_tuple_structure_growth_sequence_moments (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels γ') (B.invariant_extends_to_all_levels h_bounded_meas) :=
  between_respects_eqv (B.add γ γ' (γ.add γ') fun _ => rfl) (equiv_refl_inner_product_convergence _) (equiv_refl_inner_product_convergence _)
    (B.ae_eq_implies_equiv (B.ae_mem_Ico_one_p.mono fun μ hμ => (h μ hμ).symm))
theorem smul_preserved_under_map {c : ℝ≥0} {γ γ' : bounded_measurable_function} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.invariant_extends_to_all_levels γ') (c • B.invariant_extends_to_all_levels γ) :=
  equiv_trans_inner_product_convergence (B.ae_eq_implies_equiv (γ' := γ.smul c) (B.ae_mem_Ico_one_p.mono h)) (B.smul c γ _ fun _ => rfl)
theorem le_preserved_under_map {γ γ' : bounded_measurable_function} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) : Le (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels γ') :=
  ⟨B.invariant_extends_to_all_levels (γ'.sub_bounded_measurable_valuations γ), B.add_preserved_under_map fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def tag_of (γ γ' : bounded_measurable_function (p := p)) (i : ℕ) : M.F := (B.invariant_extends_to_all_levels γ).f i ⊞₂ (B.invariant_extends_to_all_levels γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem orthogonal_pair_inner_product {A C : full_equivalence_data a} (h : all_four_evals_vanish A C) (i : ℕ) : inner_product_form (A.f i) (C.h i) = -f_zero_distance A C := by
  rw [h.f_h_cross_invariant (dual_basis_finite_support i) (basis_ne_zero_x i), ite_eq_right (by simp)]
theorem mixed_pair_orthogonal (γ γ' i) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.tag_of γ γ' i) (B.tag_of γ' γ i) := by
  have hc := B.Le_implies_mem γ γ'
  have H_dominates_image : ∀ A : full_equivalence_data a, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (A.f i) (A.h i) := fun A => A.f_h_orthogonality_nonzero_coeff (dual_basis_finite_support i) (by simp)
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, tag_of, tag_of, add2_comm ((B.invariant_extends_to_all_levels γ').f i)]
  refine (box_product_relation (H_dominates_image _).symm (H_dominates_image _) ?_ ?_).1
  · rw [sieve_parameter_conditions, orthogonal_pair_inner_product hc, hc.f_f_invariant_under_relation (basis_ne_zero_x i), neg_add_cancel]
  · rw [sieve_parameter_conditions, hc.h_h_invariant_under_relation (dual_basis_finite_support i), dist_symm_normed_cone_structure, orthogonal_pair_inner_product hc.symm, inner_product_symmetry_inner_product_convergence, add_neg_cancel]
theorem mixed_pair_norm_squared (γ γ' i) : norm_from_origin (B.tag_of γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [tag_of, norm_add_sq_x, square_of_F_d _ (basis_ne_zero_x i), h_phi_norm_eq_f_zero _ (dual_basis_finite_support i), orthogonal_pair_inner_product (B.Le_implies_mem γ γ'), integral_difference_squared,
    bilinear_form_self_eq_sq, bilinear_form_self_eq_sq]
  ring
variable [IsAlgClosed K] (hM : M.top_val = 1)
private def edge_point {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (Φ : full_equivalence_data a → full_equivalence_data b) (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, good_tuple_structure_growth_sequence_moments A C D → good_tuple_structure_growth_sequence_moments (Φ A) (Φ C) (Φ D)) (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (inner_product_compatibility : ∀ {A C}, all_four_evals_vanish A C → f_zero_distance (Φ A) (Φ C) = f_zero_distance A C) (lift_to_non_T_sigma : ∀ {A}, A.is_extremal_condition → (Φ A).is_extremal_condition) :
    measure_supported_on_interval_with_add_smul_inner_product_axioms (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  invariant_extends_to_all_levels γ := Φ (B.invariant_extends_to_all_levels γ)
  add γ γ' h_bounded_meas h := sum (B.add γ γ' h_bounded_meas h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  up_n_eq_low_iff γ γ' := (inner_product_compatibility (B.Le_implies_mem γ γ')).trans (B.up_n_eq_low_iff γ γ')
  one := eqv B.one
  indicator_is_extremal I γ h := lift_to_non_T_sigma (B.indicator_is_extremal I γ h)
include hM in
theorem exists_map_indexed (i : group_compatible_matroid_morphism a b) :
    ∃ B' : measure_supported_on_interval_with_add_smul_inner_product_axioms (X.le_map_bounded_linear_combination_extremality_3 i), B'.m = B.m ∧ ∀ γ, B'.invariant_extends_to_all_levels γ = (B.invariant_extends_to_all_levels γ).le_map_bounded_linear_combination_extremality_3 i :=
  ⟨B.edge_point (·.le_map_bounded_linear_combination_extremality_3 i) (fun h => ⟨congrArg i.to_module_map h.1, congrArg i.to_module_map h.2⟩)
    (fun h => ⟨(equiv_iff_alt i).2 h.1, (congrArg i.to_module_map h.2.1).trans (isometry_preserves_addition_matroid_filtration_valuation _ _ _ _),
      (congrArg i.to_module_map h.2.2).trans (isometry_preserves_addition_matroid_filtration_valuation _ _ _ _)⟩)
    (map_isometry_smul i) (fun _ => preserves_distance_matroid_filtration_valuation _ (i.neg_log Unit) _ _) (coordinate_iff_property hM i).2, rfl, fun _ => rfl⟩
include hM in
theorem exists_map_global : ∃ B' : measure_supported_on_interval_with_add_smul_inner_product_axioms X.global_map, B'.m = B.m ∧ ∀ γ, B'.invariant_extends_to_all_levels γ = (B.invariant_extends_to_all_levels γ).global_map :=
  ⟨B.edge_point full_equivalence_data.global_map (fun h => ⟨by simpa using h.2, by simpa using h.1⟩)
    (fun h => ⟨h.1.global_map, by simpa using h.2.2, by simpa using h.2.1⟩) smul_bounded_linear_combination_extremality_2
    (fun h => by rw [f_zero_distance, swap_f_eq_h, swap_f_eq_h, h.h_h_invariant_under_relation (dual_basis_finite_support 0)]) (is_extremal_condition.global_map hM), rfl, fun _ => rfl⟩
include hM in
theorem exists_map_embedding (ι) : ∃ B' : measure_supported_on_interval_with_add_smul_inner_product_axioms (X.residue_map_abbrev ι), B'.m = B.m ∧ ∀ γ, B'.invariant_extends_to_all_levels γ = (B.invariant_extends_to_all_levels γ).residue_map_abbrev ι :=
  ⟨B.edge_point (·.residue_map_abbrev ι) (fun h => ⟨by simpa using h.F (basis_ne_zero_x _), by simpa using h.H (dual_basis_finite_support _)⟩)
    (fun h => ⟨h.1.residue_map_abbrev ι, by simpa using h.F (basis_ne_zero_x _), by simpa using h.H (dual_basis_finite_support _)⟩)
    (fun c A => smul_bounded_linear_combination_extremality_3 c A ι) (fun h => by rw [f_zero_distance, reindex_f_eq, reindex_f_eq, h.f_f_invariant_under_relation (basis_ne_zero_x _)])
    (fun h => h.residue_map_abbrev hM ι), rfl, fun _ => rfl⟩
def map (i : group_compatible_matroid_morphism a b) : measure_supported_on_interval_with_add_smul_inner_product_axioms (X.le_map_bounded_linear_combination_extremality_3 i) := (B.exists_map_indexed hM i).choose
def global_map : measure_supported_on_interval_with_add_smul_inner_product_axioms X.global_map := (B.exists_map_global hM).choose
def residue_map_abbrev (ι : ℕ ↪ ℕ) : measure_supported_on_interval_with_add_smul_inner_product_axioms (X.residue_map_abbrev ι) := (B.exists_map_embedding hM ι).choose
@[simp] theorem map_base_eq (i : group_compatible_matroid_morphism a b) : (B.map hM i).m = B.m := (B.exists_map_indexed hM i).choose_spec.1
@[simp] theorem map_fiber_eq (i : group_compatible_matroid_morphism a b) (γ) : (B.map hM i).invariant_extends_to_all_levels γ = (B.invariant_extends_to_all_levels γ).le_map_bounded_linear_combination_extremality_3 i :=
  (B.exists_map_indexed hM i).choose_spec.2 γ
@[simp] theorem global_map_base_eq : (B.global_map hM).m = B.m := (B.exists_map_global hM).choose_spec.1
@[simp] theorem global_map_fiber_eq (γ) : (B.global_map hM).invariant_extends_to_all_levels γ = (B.invariant_extends_to_all_levels γ).global_map := (B.exists_map_global hM).choose_spec.2 γ
@[simp] theorem embedding_map_base_eq (ι) : (B.residue_map_abbrev hM ι).m = B.m := (B.exists_map_embedding hM ι).choose_spec.1
@[simp] theorem embedding_map_fiber_eq (ι γ) : (B.residue_map_abbrev hM ι).invariant_extends_to_all_levels γ = (B.invariant_extends_to_all_levels γ).residue_map_abbrev ι := (B.exists_map_embedding hM ι).choose_spec.2 γ
end measure_supported_on_interval_with_add_smul_inner_product_axioms

end entropy_decomposition_determinant.probabilistic_independence_bounds
