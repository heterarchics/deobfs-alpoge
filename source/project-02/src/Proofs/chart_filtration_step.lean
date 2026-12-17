module

public import Proofs.shifted_flag_filtration

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub normed_smul_metric_space

namespace finite_strict_complete_distance
section Classes
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def step_in_W_iff (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

theorem step_in_W_iff.zero_2 (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲) : step_in_W_iff 𝒲 0 := fun a => by
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs
  exacts [c.top_mem_D Unit, c.bot Unit]
theorem step_in_W_iff.smul (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲) {y : M.F} (hy : step_in_W_iff 𝒲 y) (t : ℝ≥0) : step_in_W_iff 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]; exact step_in_W_iff.zero_2 c
  · exact fun a => step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht y a ▸ hy _
theorem step_in_W_iff.shift_label (C : M.filtration_x) (c : Fin C.n → ℝ) {y : M.F} (hy : step_in_W_iff 𝒲 y) :
    step_in_W_iff (C.witt_sub_module_set 𝒲) (C.shift_label c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
theorem step_in_W_iff.step_chart_map (C : M.filtration_x) {y : M.F} (hy : step_in_W_iff 𝒲 y) : step_in_W_iff (C.lift_family_filtration_chain_constructions 𝒲) (C.step_chart_map y) :=
  fun _ => ⟨_, hy _, rfl⟩

def filtration_x.structure_equivalence_section_bundle_quotient (C : M.filtration_x) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem filtration_x.structure_equivalence_section_bundle_quotient.mem_3 {C : M.filtration_x} {z : M.F} (hC : C.structure_equivalence_section_bundle_quotient z) (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲) (hz : step_in_W_iff 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.top_mem_D Unit, c.bot Unit, hz a]
theorem exists_small_chart_approximation (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.filtration_x) (c : Fin C.n → ℝ), C.structure_equivalence_section_bundle_quotient T ∧ norm_from_origin (C.shift_label c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := approximation_by_step_correction (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div h T a)⟩)]

variable (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲) (c' : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation w_sets)
include h c c'
theorem Indep.add_assoc_under_relation {x y z : M.F} (hx : step_in_W_iff 𝒲 x) (hy : step_in_W_iff 𝒲 y) (hz : step_in_W_iff w_sets z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine step_function_structure_entropy_decomposition_determinant.binary_op_associativity_orthogonal_pair_lattice_steps fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem : (s.sup fun b => x.step b ⊓ y.step (a - b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.indep_distributivity c c' (c.inf _ (hx b) _ (hy (a - b))) mem (hz t)
    rw [sub_pow_unit_eq_id] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _

variable {C : M.filtration_x} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem filtration_x.chart_linear_comb_distributes_over_join (l : Fin C.n → ℝ) {y z : M.F} (hy : step_in_W_iff 𝒲 y) (hz : step_in_W_iff w_sets z) :
    C.shift_label l (y ⊞₂ z) = C.shift_label l y ⊞₂ C.step_chart_map z := by
  rw [← C.zero_shift_leq_id, C.equiv_add_x l 0 fun j a b => filtration_x.twist_meet_bound h c c' hC j (hy a) (hz b), add_zero]
theorem filtration_x.chart_map_preserves_join {y z : M.F} (hy : step_in_W_iff w_sets y) (hz : step_in_W_iff w_sets z) :
    C.step_chart_map (y ⊞₂ z) = C.step_chart_map y ⊞₂ C.step_chart_map z := by
  refine (step_function_structure_entropy_decomposition_determinant.binary_op_characterization (fun a b => ?_) (by simp only [C.contraction_preserves_first_component, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, le_refl])).symm
  rw [C.zero_shift_step_identity, C.zero_shift_step_identity, C.zero_shift_step_identity, ← filtration_x.lift_preserves_meet_filtration_chain_constructions h c c' hC (hy a) (hz b)]
  exact (C.filtration_order_embedding Unit).monotone (step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step y z a b)
end Classes

section Degree
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.top_val = 1) (frame_derivative_formula : has_standard_column_property v) (C : M.filtration_x) (l : Fin C.n → ℝ)
include hm

theorem filtration_x.coefficient_bound_by_error {V : M.F} (hV : V.step_mean = 0) : |C.step_three l| ≤ norm_from_origin (C.shift_label l V) := by
  have := step_function_structure_entropy_decomposition_determinant.value_bounded_by_norm (L := C.full_step_window_sub.Sub Unit) (C.carrier_eq_module_map.trans hm) (C.shift_label l V)
  rwa [C.step_correction_first_component_simplified, hV, zero_sub, abs_neg] at this

include frame_derivative_formula
theorem filtration_x.weighted_sum_chart_shift (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun i => C.shift_label l (y i)) β = integrated_counting_function v (fun i => C.step_chart_map (y i)) β - Fintype.card ρ * C.step_three l := by
  have h₁ := height_sub_additive_bound (C.carrier_eq_module_map.trans hm) frame_derivative_formula (C.shift_label l 0) (fun i => C.shift_label 0 (y i)) β
  have h₂ := height_sub_additive_bound (C.carrier_eq_module_map.trans hm) frame_derivative_formula (C.shift_label (-l) 0) (fun i => C.shift_label l (y i)) β
  have e : C.step_three (-l) = -C.step_three l := by simp [filtration_x.step_three]
  simp only [C.step_correction_additive_at_zero, add_zero, neg_add_cancel, C.step_correction_first_component_simplified, step_function_structure_entropy_decomposition_determinant.mass_zero, e] at h₁ h₂
  simp only [C.zero_shift_leq_id] at h₁ h₂
  linarith

variable {η : ℝ} (hη : |C.step_three l| ≤ η)
include hη
theorem filtration_x.weighted_sum_chart_upper_bound (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun i => C.shift_label l (y i)) β ≤ integrated_counting_function v y β + Fintype.card ρ * η := by
  have h₁ : integrated_counting_function v (fun i => C.step_chart_map (y i)) β ≤ integrated_counting_function v y β := height_monotone_under_map_entropy_decomposition_determinant hm frame_derivative_formula C.tensor_product_instance y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.weighted_sum_chart_shift hm frame_derivative_formula]
  linarith
theorem filtration_x.weighted_sum_chart_lower_bound {T : M.F} (hT : T.step_mean = 0) (le_add_dup : ∀ a, T.C_measure_equals {a} = 0) (hC : C.structure_equivalence_section_bundle_quotient T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ integrated_counting_function v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ integrated_counting_function v (fun i => C.shift_label l (y i)) β := by
  have h₁ : L ≤ integrated_counting_function v (fun i => C.step_chart_map (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (height_limit_bound_general hm frame_derivative_formula hT le_add_dup C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.weighted_sum_chart_shift hm frame_derivative_formula]
  linarith
end Degree

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure transfer_structure_matroid_filtration_valuation (𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : finite_strict_complete_distance.{u} K
  mass : N.top_val = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  sub_index_family : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒱
  closed' : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation sub_index_family
  indep : N.Indep 𝒱 sub_index_family
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, step_in_W_iff 𝒲 y → step_in_W_iff 𝒱 (G y)
  steps' : ∀ y, step_in_W_iff w_sets y → step_in_W_iff sub_index_family (G' y)
  small : norm_from_origin (G (ϱ • T)) ≤ η
  exists_nonzero_poly_vanishing_at_pair_valuation_ring_transcendence : norm_from_origin (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, has_standard_column_property v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, step_in_W_iff 𝒲 (y i)) → (∀ i, step_in_W_iff w_sets (y' i)) →
      integrated_counting_function v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ integrated_counting_function v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, has_standard_column_property v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, step_in_W_iff 𝒲 (y i)) → (∀ i, step_in_W_iff w_sets (y' i)) →
      (∀ (σ : ℝ≥0) i, step_in_W_iff w_sets (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ integrated_counting_function v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ integrated_counting_function v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem transfer_structure_exists (hm : M.top_val = 1) (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲) (c' : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation w_sets) {T T' : M.F}
    (hT : step_in_W_iff 𝒲 T) (hT' : step_in_W_iff w_sets T') (m₀ : T.step_mean = 0) (m₀' : T'.step_mean = 0) (le_add_dup : ∀ a, T.C_measure_equals {a} = 0)
    (na' : ∀ a, T'.C_measure_equals {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (transfer_structure_matroid_filtration_valuation 𝒲 w_sets T T' ϱ η) := by
  obtain ⟨C, l, hC, hl⟩ := exists_small_chart_approximation T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := exists_small_chart_approximation (C.step_chart_map T') ϱ hη
  have floor_scaled_decay := hC.mem_3 c hT
  have hm₁ := C.carrier_eq_module_map.trans hm
  have h₁ : C.full_step_window_sub.Indep (C.lift_family_filtration_chain_constructions w_sets) (C.witt_sub_module_set 𝒲) := Indep.symm (filtration_x.indep_lifted_family h c floor_scaled_decay)
  have c₁ := filtration_x.twisted_family_is_family c floor_scaled_decay
  have c₁' := filtration_x.lifted_family_is_family h c c' floor_scaled_decay
  have h_prob_independence := hC'.mem_3 c₁' (hT'.step_chart_map C)
  have tag_of : |C.step_three l| ≤ η := (C.coefficient_bound_by_error hm l (by rw [step_function_structure_entropy_decomposition_determinant.mass_smul, m₀, mul_zero])).trans hl
  have relation_degree_bound_general : |C'.step_three l'| ≤ η :=
    (C'.coefficient_bound_by_error hm₁ l' (by rw [step_function_structure_entropy_decomposition_determinant.mass_smul, C.contraction_preserves_first_component, m₀', mul_zero])).trans hl'
  have split : ∀ {y y' : M.F}, step_in_W_iff 𝒲 y → step_in_W_iff w_sets y' →
      C'.step_chart_map (C.shift_label l y) ⊞₂ C'.shift_label l' (C.step_chart_map y') = C'.shift_label l' (C.shift_label l (y ⊞₂ y')) := fun hy hy' => by
    rw [filtration_x.chart_linear_comb_distributes_over_join h c c' floor_scaled_decay l hy hy', add2_comm (C.shift_label l _),
      filtration_x.chart_linear_comb_distributes_over_join h₁ c₁' c₁ h_prob_independence l' (hy'.step_chart_map C) (hy.shift_label C l), add2_comm]
  refine ⟨{
    N := C'.full_step_window_sub
    mass := C'.carrier_eq_module_map.trans hm₁
    𝒱 := C'.lift_family_filtration_chain_constructions (C.witt_sub_module_set 𝒲)
    sub_index_family := C'.witt_sub_module_set (C.lift_family_filtration_chain_constructions w_sets)
    closed := filtration_x.lifted_family_is_family h₁ c₁' c₁ h_prob_independence
    closed' := filtration_x.twisted_family_is_family c₁' h_prob_independence
    indep := Indep.symm (filtration_x.indep_lifted_family h₁ c₁' h_prob_independence)
    G y := C'.step_chart_map (C.shift_label l y)
    G' y := C'.shift_label l' (C.step_chart_map y)
    steps y hy := (hy.shift_label C l).step_chart_map C'
    steps' y hy := (hy.step_chart_map C).shift_label C' l'
    small := (C'.contraction_preserves_measure _).trans_le hl
    exists_nonzero_poly_vanishing_at_pair_valuation_ring_transcendence := by rwa [C.contraction_commutes_with_smul]
    upper := fun frame_derivative_formula y y' β hy hy' => ?_
    lower := fun frame_derivative_formula y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.weighted_sum_chart_upper_bound hm₁ frame_derivative_formula l' relation_degree_bound_general (fun i => C.shift_label l (y i ⊞₂ y' i)) β,
      C.weighted_sum_chart_upper_bound hm frame_derivative_formula l tag_of (fun i => y i ⊞₂ y' i) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.weighted_sum_chart_lower_bound hm₁ frame_derivative_formula l' relation_degree_bound_general ((C.contraction_preserves_first_component T').trans m₀') (fun a => by rw [C.contraction_preserves_second_component, na']) hC' _ β
      fun σ => ?_
    have e : ∀ i, σ • C.step_chart_map T' ⊞₂ C.shift_label l (y i ⊞₂ y' i) = C.shift_label l (y i ⊞₂ (σ • T' ⊞₂ y' i)) := fun i => by
      rw [filtration_x.chart_linear_comb_distributes_over_join h c c' floor_scaled_decay l (hy i) (hy' i), filtration_x.chart_linear_comb_distributes_over_join h c c' floor_scaled_decay l (hy i) (hs σ i),
        filtration_x.chart_map_preserves_join h c c' floor_scaled_decay (hT'.smul c' σ) (hy' i), C.contraction_commutes_with_smul, add2_comm (C.shift_label l _),
        add2_comm (C.shift_label l _),
        h₁.add_assoc_under_relation c₁' c₁ ((hT'.step_chart_map C).smul c₁' σ) ((hy' i).step_chart_map C) ((hy i).shift_label C l)]
    simp only [e]
    refine C.weighted_sum_chart_lower_bound hm frame_derivative_formula l tag_of m₀ le_add_dup hC _ β fun τ => ?_
    simp only [fun i => (h.add_assoc_under_relation c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ

end finite_strict_complete_distance
end entropy_decomposition_determinant
