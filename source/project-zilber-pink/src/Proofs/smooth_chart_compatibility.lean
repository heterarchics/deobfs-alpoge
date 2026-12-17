module
public import Proofs.filtration_chain_rank_decomp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub normed_smul_metric_space

namespace finite_strict_complete_distance
section Classes
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def step_in_W_iff (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

private theorem zero_smul_eq_zero_matroid_filtration_valuation (y : M.F) : (0 : ℝ≥0) • y = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.smul_zero_const, step_function_structure_entropy_decomposition_determinant.zero_eq_const_zero]

theorem step_in_W_iff.integrable_zero_2 (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲) : step_in_W_iff 𝒲 0 := fun a => by
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs
  exacts [c.W_E_in_cone Unit, c.bot Unit]
theorem step_in_W_iff.smul (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲) {y : M.F} (hy : step_in_W_iff 𝒲 y) (t : ℝ≥0) : step_in_W_iff 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_smul_eq_zero_matroid_filtration_valuation]
    exact step_in_W_iff.integrable_zero_2 c
  · intro a
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht]
    exact hy _
theorem step_in_W_iff.coprimality_of_Z_up (C : M.filtration_x) (c : Fin C.n → ℝ) {y : M.F} (hy : step_in_W_iff 𝒲 y) :
    step_in_W_iff (C.witt_sub_module_set 𝒲) (C.coprimality_of_Z_up c y) :=
  fun a => ⟨_, fun _ => hy _, C.shifted_flag_step_evaluation c y a⟩
theorem step_in_W_iff.chain_module_map (C : M.filtration_x) {y : M.F} (hy : step_in_W_iff 𝒲 y) : step_in_W_iff (C.lift_family_filtration_chain_constructions 𝒲) (C.chain_module_map y) :=
  fun a => ⟨_, hy a, C.zero_shift_step_identity y a⟩

def filtration_x.structure_equivalence_section_bundle_quotient (C : M.filtration_x) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem filtration_x.structure_equivalence_section_bundle_quotient.lift_zero_mem {C : M.filtration_x} {z : M.F} (hC : C.structure_equivalence_section_bundle_quotient z) (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲) (hz : step_in_W_iff 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.W_E_in_cone Unit, c.bot Unit, hz a]
theorem approximation_existence_matroid_filtration_valuation_2 (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.filtration_x) (c : Fin C.n → ℝ), C.structure_equivalence_section_bundle_quotient T ∧ p_adic_norm_formula (C.coprimality_of_Z_up c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hn⟩ := approximation_existence_matroid_filtration_valuation_3 (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hn⟩
  rcases hC j with e | e | ⟨a, e⟩
  · exact .inl e
  · exact .inr (.inl e)
  rcases eq_or_ne ϱ 0 with rfl | h_kernel_cond
  · rw [e, zero_smul_eq_zero_matroid_filtration_valuation, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs
    exacts [.inl rfl, .inr (.inl rfl)]
  · exact .inr (.inr ⟨a / ϱ, by rw [e, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_kernel_cond]⟩)

variable (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲) (c' : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation w_sets)
include h c c'
theorem Indep.smooth_add_assoc {x y z : M.F} (hx : step_in_W_iff 𝒲 x) (hy : step_in_W_iff 𝒲 y) (hz : step_in_W_iff w_sets z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine step_function_structure_entropy_decomposition_determinant.convolution_associativity_orthogonal_pair_lattice_steps fun s d t => le_of_eq ?_
  suffices key : (s.sup fun a => x.step a ⊓ y.step (d - a)) ∈ 𝒲 Unit ∧
      (s.sup fun a => x.step a ⊓ y.step (d - a)) ⊓ z.step t = s.sup fun a => x.step a ⊓ y.step (d - a) ⊓ z.step t from
    key.2
  induction s using Finset.induction_on with
  | empty => exact ⟨c.bot Unit, by simp⟩
  | insert b s _ ih =>
    have hb := c.inf _ (hx b) _ (hy (d - b))
    have e := h.indep_distrib_sup_inf_pow c c' hb ih.1 (hz t)
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at e
    simp only [Finset.sup_insert]
    exact ⟨c.sup _ hb _ ih.1, by rw [e, ih.2]⟩

variable {C : M.filtration_x} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem filtration_x.chart_map_add_distributes (l : Fin C.n → ℝ) {y z : M.F} (hy : step_in_W_iff 𝒲 y) (hz : step_in_W_iff w_sets z) :
    C.coprimality_of_Z_up l (y ⊞₂ z) = C.coprimality_of_Z_up l y ⊞₂ C.chain_module_map z := by
  have e := C.additive_pairing_compatibility l 0 fun j a b => filtration_x.cmap_inf_le_cmap_inf h c c' hC j (hy a) (hz b)
  rw [add_zero, filtration_x.projection_zero_index] at e
  exact e.symm
theorem filtration_x.map_additivity_on_positive_cone {y z : M.F} (hy : step_in_W_iff w_sets y) (hz : step_in_W_iff w_sets z) :
    C.chain_module_map (y ⊞₂ z) = C.chain_module_map y ⊞₂ C.chain_module_map z := by
  refine (step_function_structure_entropy_decomposition_determinant.convolution_eq_of_step_bound (fun a b => ?_) ?_).symm
  · rw [filtration_x.zero_shift_step_identity, filtration_x.zero_shift_step_identity, filtration_x.zero_shift_step_identity,
      ← filtration_x.cmap_preserves_inf h c c' hC (hy a) (hz b)]
    exact (C.chain_order_hom Unit).mono (step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step y z a b)
  · rw [filtration_x.contraction_preserves_first_component, filtration_x.contraction_preserves_first_component, filtration_x.contraction_preserves_first_component, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
end Classes

section Degree
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.lift_sum_formula = 1) (boolean_component_weight : has_standard_column_property v) (C : M.filtration_x) (l : Fin C.n → ℝ)
include hm

theorem filtration_x.norm_bound_vanishing_element {V : M.F} (hV : V.step_mean = 0) : |C.threshold_time l| ≤ p_adic_norm_formula (C.coprimality_of_Z_up l V) := by
  have e := step_function_structure_entropy_decomposition_determinant.abs_value_bound_by_norm (L := C.to_onnf_abbrev.Sub Unit) (C.type_eq_x.trans hm) (C.coprimality_of_Z_up l V)
  rwa [C.shift_component_eq, hV, zero_sub, abs_neg] at e

include boolean_component_weight
theorem filtration_x.weighted_sum_decomposition_matroid_filtration_valuation (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun i => C.coprimality_of_Z_up l (y i)) β = integrated_counting_function v (fun i => C.chain_module_map (y i)) β - Fintype.card ρ * C.threshold_time l := by
  have hg : C.to_onnf_abbrev.lift_sum_formula = 1 := C.type_eq_x.trans hm
  have e₁ : ∀ i, C.coprimality_of_Z_up l 0 ⊞₂ C.chain_module_map (y i) = C.coprimality_of_Z_up l (y i) := fun i => by
    rw [← C.projection_zero_index, C.shift_zero_additive, add_zero]
  have e₂ : ∀ i, C.coprimality_of_Z_up (-l) 0 ⊞₂ C.coprimality_of_Z_up l (y i) = C.chain_module_map (y i) := fun i => by
    rw [C.shift_zero_additive, neg_add_cancel, C.projection_zero_index]
  have m₁ : (C.coprimality_of_Z_up l 0).step_mean = -C.threshold_time l := by rw [C.shift_component_eq, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, zero_sub]
  have m₂ : (C.coprimality_of_Z_up (-l) 0).step_mean = C.threshold_time l := by
    rw [C.shift_component_eq, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, zero_sub, filtration_x.threshold_time, filtration_x.threshold_time]
    simp [Finset.sum_neg_distrib]
  have u₁ := weight_subadditivity_with_shift hg boolean_component_weight (C.coprimality_of_Z_up l 0) (fun i => C.chain_module_map (y i)) β
  have sum_problem_instance_parameters := weight_subadditivity_with_shift hg boolean_component_weight (C.coprimality_of_Z_up (-l) 0) (fun i => C.coprimality_of_Z_up l (y i)) β
  simp only [e₁, e₂, m₁, m₂] at u₁ sum_problem_instance_parameters
  linarith

variable {η : ℝ} (hη : |C.threshold_time l| ≤ η)
include hη
theorem filtration_x.weighted_sum_upper_bound_matroid_filtration_valuation (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun i => C.coprimality_of_Z_up l (y i)) β ≤ integrated_counting_function v y β + Fintype.card ρ * η := by
  rw [filtration_x.weighted_sum_decomposition_matroid_filtration_valuation hm boolean_component_weight C l y β]
  have e₁ : integrated_counting_function v (fun i => C.chain_module_map (y i)) β ≤ integrated_counting_function v y β := weight_nonexpansive_under_distance_decreasing_map hm boolean_component_weight C.map_gen_x y β
  have e₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [mul_neg] at e₂
  linarith
theorem filtration_x.weighted_sum_lower_bound_matroid_filtration_valuation {T : M.F} (hT : T.step_mean = 0) (le_add_dup : ∀ a, T.measure_m_equals_opaque_constant {a} = 0) (hC : C.structure_equivalence_section_bundle_quotient T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ integrated_counting_function v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ integrated_counting_function v (fun i => C.coprimality_of_Z_up l (y i)) β := by
  have e₁ : L ≤ integrated_counting_function v (fun i => C.chain_module_map (y i)) β := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨τ, hτ⟩ := (weight_approximation_by_step_element hm boolean_component_weight hT le_add_dup C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have e₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [filtration_x.weighted_sum_decomposition_matroid_filtration_valuation hm boolean_component_weight C l y β]
  linarith
end Degree

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure transfer_structure_matroid_filtration_valuation (𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : finite_strict_complete_distance.{u} K
  mass : N.lift_sum_formula = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  sub_index_family : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒱
  closed' : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation sub_index_family
  indep : N.Indep 𝒱 sub_index_family
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, step_in_W_iff 𝒲 y → step_in_W_iff 𝒱 (G y)
  steps' : ∀ y, step_in_W_iff w_sets y → step_in_W_iff sub_index_family (G' y)
  small : p_adic_norm_formula (G (ϱ • T)) ≤ η
  valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence : p_adic_norm_formula (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, has_standard_column_property v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, step_in_W_iff 𝒲 (y i)) → (∀ i, step_in_W_iff w_sets (y' i)) →
      integrated_counting_function v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ integrated_counting_function v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, has_standard_column_property v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, step_in_W_iff 𝒲 (y i)) → (∀ i, step_in_W_iff w_sets (y' i)) →
      (∀ (σ : ℝ≥0) i, step_in_W_iff w_sets (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ integrated_counting_function v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ integrated_counting_function v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem nonempty_approximation_existence (hm : M.lift_sum_formula = 1) (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲) (c' : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation w_sets) {T T' : M.F}
    (hT : step_in_W_iff 𝒲 T) (hT' : step_in_W_iff w_sets T') (m₀ : T.step_mean = 0) (m₀' : T'.step_mean = 0) (le_add_dup : ∀ a, T.measure_m_equals_opaque_constant {a} = 0)
    (na' : ∀ a, T'.measure_m_equals_opaque_constant {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (transfer_structure_matroid_filtration_valuation 𝒲 w_sets T T' ϱ η) := by
  obtain ⟨C, l, hC, hn⟩ := approximation_existence_matroid_filtration_valuation_2 T ϱ hη
  have solution_bundle_eq := hC.lift_zero_mem c hT
  have hg : C.to_onnf_abbrev.lift_sum_formula = 1 := C.type_eq_x.trans hm
  have cc := filtration_x.cmap_family_instance_filtration_chain_constructions_2 c solution_bundle_eq
  have cg := filtration_x.cmap_family_instance_filtration_chain_constructions_3 h c c' solution_bundle_eq
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : C.to_onnf_abbrev.Indep (C.witt_sub_module_set 𝒲) (C.lift_family_filtration_chain_constructions w_sets) := filtration_x.cmap_indep_instance h c solution_bundle_eq
  have hi : C.to_onnf_abbrev.Indep (C.lift_family_filtration_chain_constructions w_sets) (C.witt_sub_module_set 𝒲) := kernel_preservation_bounded_height_polynomials_and_eigenform_existence.symm
  have hl : |C.threshold_time l| ≤ η :=
    (filtration_x.norm_bound_vanishing_element hm C l (by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, m₀, mul_zero])).trans hn
  obtain ⟨D, l', hD, hn'⟩ := approximation_existence_matroid_filtration_valuation_2 (C.chain_module_map T') ϱ hη
  have h_denominator_bound := hD.lift_zero_mem cg (hT'.chain_module_map C)
  have hl' : |D.threshold_time l'| ≤ η :=
    (filtration_x.norm_bound_vanishing_element hg D l' (by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, filtration_x.contraction_preserves_first_component, m₀', mul_zero])).trans hn'
  have hf : ∀ {y y' : M.F}, step_in_W_iff 𝒲 y → step_in_W_iff w_sets y' →
      D.chain_module_map (C.coprimality_of_Z_up l y) ⊞₂ D.coprimality_of_Z_up l' (C.chain_module_map y') = D.coprimality_of_Z_up l' (C.coprimality_of_Z_up l (y ⊞₂ y')) := fun hy hy' => by
    rw [filtration_x.chart_map_add_distributes h c c' solution_bundle_eq l hy hy', op_commutativity (C.coprimality_of_Z_up l _),
      filtration_x.chart_map_add_distributes hi cg cc h_denominator_bound l' (hy'.chain_module_map C) (hy.coprimality_of_Z_up C l), op_commutativity]
  have hj : D.to_onnf_abbrev.Indep (D.witt_sub_module_set (C.lift_family_filtration_chain_constructions w_sets)) (D.lift_family_filtration_chain_constructions (C.witt_sub_module_set 𝒲)) := filtration_x.cmap_indep_instance hi cg h_denominator_bound
  refine ⟨⟨D.to_onnf_abbrev, (filtration_x.type_eq_x D).trans hg, D.lift_family_filtration_chain_constructions (C.witt_sub_module_set 𝒲), D.witt_sub_module_set (C.lift_family_filtration_chain_constructions w_sets),
    filtration_x.cmap_family_instance_filtration_chain_constructions_3 hi cg cc h_denominator_bound, filtration_x.cmap_family_instance_filtration_chain_constructions_2 cg h_denominator_bound, hj.symm,
    fun y => D.chain_module_map (C.coprimality_of_Z_up l y), fun y => D.coprimality_of_Z_up l' (C.chain_module_map y), fun y hy => (hy.coprimality_of_Z_up C l).chain_module_map D,
    fun y hy => (hy.chain_module_map C).coprimality_of_Z_up D l', (filtration_x.projection_norm_preserving D _).trans_le hn, ?_, ?_, ?_⟩⟩
  · show p_adic_norm_formula (D.coprimality_of_Z_up l' (C.chain_module_map (ϱ • T'))) ≤ η
    rwa [filtration_x.projection_homogeneous]
  · intro ρ κ _ _ _ v boolean_component_weight y y' β hy hy'
    show integrated_counting_function v (fun i => D.chain_module_map (C.coprimality_of_Z_up l (y i)) ⊞₂ D.coprimality_of_Z_up l' (C.chain_module_map (y' i))) β ≤ _
    simp only [hf (hy _) (hy' _)]
    have e₁ := filtration_x.weighted_sum_upper_bound_matroid_filtration_valuation hg boolean_component_weight D l' hl' (fun i => C.coprimality_of_Z_up l (y i ⊞₂ y' i)) β
    have e₂ := filtration_x.weighted_sum_upper_bound_matroid_filtration_valuation hm boolean_component_weight C l hl (fun i => y i ⊞₂ y' i) β
    linarith
  · intro ρ κ _ _ _ v boolean_component_weight y y' β hy hy' hσ L hL
    show L - _ ≤ integrated_counting_function v (fun i => D.chain_module_map (C.coprimality_of_Z_up l (y i)) ⊞₂ D.coprimality_of_Z_up l' (C.chain_module_map (y' i))) β
    simp only [hf (hy _) (hy' _)]
    have s₁ : ∀ σ : ℝ≥0, L - Fintype.card ρ * η ≤
        integrated_counting_function v (fun i => σ • C.chain_module_map T' ⊞₂ C.coprimality_of_Z_up l (y i ⊞₂ y' i)) β := fun σ => by
      have hw : ∀ i, σ • C.chain_module_map T' ⊞₂ C.coprimality_of_Z_up l (y i ⊞₂ y' i) = C.coprimality_of_Z_up l (y i ⊞₂ (σ • T' ⊞₂ y' i)) :=
          fun i => by
        rw [filtration_x.chart_map_add_distributes h c c' solution_bundle_eq l (hy i) (hy' i),
          filtration_x.chart_map_add_distributes h c c' solution_bundle_eq l (hy i) (hσ σ i),
          filtration_x.map_additivity_on_positive_cone h c c' solution_bundle_eq (hT'.smul c' σ) (hy' i), filtration_x.projection_homogeneous,
          op_commutativity (C.coprimality_of_Z_up l (y i)),
          ← hi.smooth_add_assoc cg cc ((hT'.chain_module_map C).smul cg σ) ((hy' i).chain_module_map C) ((hy i).coprimality_of_Z_up C l),
          op_commutativity (C.coprimality_of_Z_up l (y i))]
      simp only [hw]
      refine filtration_x.weighted_sum_lower_bound_matroid_filtration_valuation hm boolean_component_weight C l hl m₀ le_add_dup hC _ β fun τ => ?_
      have e : ∀ i, τ • T ⊞₂ (y i ⊞₂ (σ • T' ⊞₂ y' i)) = τ • T ⊞₂ y i ⊞₂ (σ • T' ⊞₂ y' i) :=
        fun i => (h.smooth_add_assoc c c' (hT.smul c τ) (hy i) (hσ σ i)).symm
      simp only [e]
      exact hL τ σ
    have e₁ := filtration_x.weighted_sum_lower_bound_matroid_filtration_valuation hg boolean_component_weight D l' hl' (by rw [filtration_x.contraction_preserves_first_component, m₀'])
      (fun a => by rw [filtration_x.contraction_preserves_second_component, na']) hD (fun i => C.coprimality_of_Z_up l (y i ⊞₂ y' i)) β s₁
    linarith

end finite_strict_complete_distance
end entropy_decomposition_determinant
