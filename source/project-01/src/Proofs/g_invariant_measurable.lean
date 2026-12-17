module

public import Proofs.valuation_submodule_counting

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [valued_complete_lattice L] {C : measure_cell_structure Ω L} {g : L ≃o L}
variable (C g) in
def is_g_invariant_measurable (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem is_g_invariant_measurable.stab_inter {E F : Set Ω} (hE : is_g_invariant_measurable C g E) (hF : is_g_invariant_measurable C g F) : is_g_invariant_measurable C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.cell_inter_inf E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem is_g_invariant_measurable.stab_union {E F : Set Ω} (hE : is_g_invariant_measurable C g E) (hF : is_g_invariant_measurable C g F) : is_g_invariant_measurable C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.cell_additive E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem is_g_invariant_measurable.convex_iInter_2 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, is_g_invariant_measurable C g (E β)) : is_g_invariant_measurable C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.cell_univ_eq_top, g.map_top]⟩ (fun _ a _ b => a.stab_inter b)
    fun β _ => h β
theorem is_g_invariant_measurable.is_g_invariant_measurable_iUnion {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, is_g_invariant_measurable C g (E β)) : is_g_invariant_measurable C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.cell_empty_eq_bot, g.map_bot]⟩ (fun _ a _ b => a.stab_union b)
    fun β _ => h β
end Fixed

section section_start_5
variable {B : Type} [Fintype B] [DecidableEq B]
theorem bilinear_single_single (β : B) (ω : growth_parameters B) : linear_map_preserves_reduction (Pi.single β 1) (Pi.single β 1) ω = second_projection_is_family ω β := by
  rw [linear_map_preserves_reduction, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [second_projection_is_family]
theorem bilinear_zero_single (β : B) (ω : growth_parameters B) : linear_map_preserves_reduction 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [linear_map_preserves_reduction, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem bilinear_zero_general (t : B → ℝ≥0) (ω : growth_parameters B) : linear_map_preserves_reduction 0 t ω = ∑ β, t β * (ω β).2 := by simp [linear_map_preserves_reduction]
omit [DecidableEq B] in
theorem bilinear_general_zero (s : B → ℝ≥0) (ω : growth_parameters B) : linear_map_preserves_reduction s 0 ω = ∑ β, s β * (ω β).1 := by simp [linear_map_preserves_reduction]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : finite_strict_complete_distance.{0} (peirce_condition p)} {κ : ℝ} (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions)

theorem exists_gamma_property (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, r_log_bound (g S) = r_log_bound S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.computable_with_exp_bound P) = X.computable_with_exp_bound P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → is_g_invariant_measurable X.C g {ω | c ≤ linear_map_preserves_reduction s t ω} := fun s t c h =>
    ⟨measurable_set_ratio_ge_valuation_counting_bounds_2 s t c, by rw [← X.transition_matrix_zero_u, hg, X.fix z s t c h]⟩
  have v : ∀ β c, is_g_invariant_measurable X.C g {ω | c ≤ second_projection_is_family ω β} := fun β c => by
    simpa only [bilinear_single_single] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, is_g_invariant_measurable X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [bilinear_zero_single] using level 0 (Pi.single β 1) 0 zero_le
  have sum : is_g_invariant_measurable X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [bilinear_zero_general] using level 0 1 P.N zero_le
  have M : is_g_invariant_measurable X.C g P.lower_bound_set := by
    rw [sieve_parameter_conditions.lower_bound_set, Set.ofPred_forall]
    exact .convex_iInter_2 fun β => (v β P.A).stab_inter (x β)
  have out : is_g_invariant_measurable X.C g {ω | ∃ β, P.A + P.Δ ≤ second_projection_is_family ω β} := by
    rw [Set.ofPred_exists]
    exact .is_g_invariant_measurable_iUnion fun β => v β _
  exact ⟨g, len, hg, M.2, (M.stab_inter (out.stab_union sum)).2⟩

theorem measure_cell_eq_real_measure {E : Set (growth_parameters B)} (hE : MeasurableSet E) : r_log_bound (X.C.cell E) = (gl_integral_lift j κ).real E := by
  rw [← X.law]
  exact X.C.cell_measure_eq E hE

theorem measure_meet_join_zero_index (s t : B → ℝ≥0) (c : ℝ) :
    r_log_bound (X.M P ⊓ X.Y 0 s t c ⊔ X.computable_with_exp_bound P) = (gl_integral_lift j κ).real (P.lower_bound_set ∩ {ω | c ≤ linear_map_preserves_reduction s t ω} ∪ P.escape_set) := by
  have inter := P.measurableSet_P_band_measure_sets_2.inter (measurable_set_ratio_ge_valuation_counting_bounds_2 s t c)
  rw [← measure_cell_eq_real_measure X (inter.union P.measurableSet_P_band_measure_sets_3), X.C.cell_additive _ _ inter P.measurableSet_P_band_measure_sets_3,
    X.C.cell_inter_inf _ _ P.measurableSet_P_band_measure_sets_2 (measurable_set_ratio_ge_valuation_counting_bounds_2 s t c), X.transition_matrix_zero_u]
  rfl

theorem measure_meet_join_general_index (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    r_log_bound (X.M P ⊓ X.Y z s t c ⊔ X.computable_with_exp_bound P) = (gl_integral_lift j κ).real (P.lower_bound_set ∩ {ω | c ≤ linear_map_preserves_reduction s t ω} ∪ P.escape_set) := by
  obtain ⟨g, len, hg, hM, hO⟩ := exists_gamma_property X P z
  rw [← measure_meet_join_zero_index X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.computable_with_exp_bound P), g.map_sup, g.map_inf, hg, hM, hO]

omit [DecidableEq B] in
theorem element_in_support_properties {ω : growth_parameters B} (h : ω ∈ P.lower_bound_set) (h' : ω ∉ P.escape_set) :
    ω ∈ P.band_set ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩

theorem measure_difference_upper_bound_valuation_counting_bounds_2 (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    r_log_bound (X.M P ⊓ X.Y z (chi_extended T) 0 (T.card * P.A - θ) ⊔ X.computable_with_exp_bound P) - r_log_bound (X.computable_with_exp_bound P) ≤
      (gl_integral_lift j κ).real (P.second_component_in_G (is_regular_at_valuation_homogeneous_polynomials_3 (fun β => chi_extended T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [measure_meet_join_general_index, main_structure_unitary_approximation_setup.computable_with_exp_bound, measure_cell_eq_real_measure X P.measurableSet_P_band_measure_sets_3, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.escape_set
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := element_in_support_properties P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, bilinear_general_zero, sum_indicator_weight_eq_finset_sum] at hω
  have reindex_valuation := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [second_projection_is_family, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at reindex_valuation
  rw [sum_indicator_weight_eq_finset_sum]
  linarith

theorem measure_difference_upper_bound_t_gamma (t : B → ℝ≥0) (γ : ℝ) : r_log_bound (X.M P ⊓ X.Y 0 0 t γ ⊔ X.computable_with_exp_bound P) - r_log_bound (X.computable_with_exp_bound P) ≤
    X.integral_operator_analytic P - (gl_integral_lift j κ).real (P.second_component_in_G (is_regular_at_valuation_homogeneous_polynomials_3 (fun β => t β) (γ - 1) P.N)) := by
  have le : X.computable_with_exp_bound P ≤ X.M P :=
    X.C.cell_monotone_ae P.measurableSet_P_band_measure_sets_3 P.measurableSet_P_band_measure_sets_2 Set.inter_subset_left.eventuallyLE
  have disjoint_spans_preserved : Disjoint (P.lower_bound_set ∩ {ω | γ ≤ linear_map_preserves_reduction 0 t ω} ∪ P.escape_set) (P.second_component_in_G (is_regular_at_valuation_homogeneous_polynomials_3 (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, bilinear_zero_general] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.lower_bound_set ∩ {ω | γ ≤ linear_map_preserves_reduction 0 t ω} ∪ P.escape_set ∪ P.second_component_in_G (is_regular_at_valuation_homogeneous_polynomials_3 (fun β => t β) (γ - 1) P.N) ⊆ P.lower_bound_set :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := gl_integral_lift j κ) sub
  rw [measureReal_union disjoint_spans_preserved (P.measurableSet_P_band_measure_sets_6 (simplex_is_measurable _ _ _))] at add
  rw [measure_meet_join_general_index, main_structure_unitary_approximation_setup.integral_operator_analytic, valued_lattice.rel, inf_eq_right.2 le, val_unfold, val_unfold, main_structure_unitary_approximation_setup.M, measure_cell_eq_real_measure X P.measurableSet_P_band_measure_sets_2]
  linarith
end section_start_5

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
