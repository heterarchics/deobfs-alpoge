module

public import Proofs.valuation_submodule_monomials

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [valued_complete_lattice L] {C : measure_cell_structure Ω L} {g : L ≃o L}
variable (C g) in
def is_g_invariant_measurable (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem is_g_invariant_measurable.convex_inter {E F : Set Ω} (hE : is_g_invariant_measurable C g E) (hF : is_g_invariant_measurable C g F) :
    is_g_invariant_measurable C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.cell_inter_inf _ _ hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem is_g_invariant_measurable.add_union_x {E F : Set Ω} (hE : is_g_invariant_measurable C g E) (hF : is_g_invariant_measurable C g F) :
    is_g_invariant_measurable C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.cell_additive _ _ hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem is_g_invariant_measurable.convex_set_iInter {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, is_g_invariant_measurable C g (E β)) :
    is_g_invariant_measurable C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by simp [C.cell_univ_eq_top]⟩ (fun _ ha _ hb => ha.convex_inter hb)
    fun β _ => h β
theorem is_g_invariant_measurable.finite_union_x {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, is_g_invariant_measurable C g (E β)) :
    is_g_invariant_measurable C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by simp [C.cell_empty_is_bot]⟩ (fun _ ha _ hb => ha.add_union_x hb)
    fun β _ => h β
end Fixed

section section_start_7
variable {B : Type} [Fintype B] [DecidableEq B]
theorem bilinear_single_single_eq_abs (β : B) (ω : OpSubgroupStructure B) :
    linear_combination_of_evaluations (Pi.single β 1) (Pi.single β 1) ω = abs_ev ω β := by
  rw [linear_combination_of_evaluations, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [abs_ev]
theorem bilinear_zero_single_eq_snd (β : B) (ω : OpSubgroupStructure B) : linear_combination_of_evaluations 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [linear_combination_of_evaluations, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
omit [DecidableEq B] in
theorem bilinear_zero_t_sum (t : B → ℝ≥0) (ω : OpSubgroupStructure B) : linear_combination_of_evaluations 0 t ω = ∑ β, t β * (ω β).2 := by
  simp [linear_combination_of_evaluations]
omit [DecidableEq B] in
theorem bilinear_s_zero_sum (s : B → ℝ≥0) (ω : OpSubgroupStructure B) : linear_combination_of_evaluations s 0 ω = ∑ β, s β * (ω β).1 := by
  simp [linear_combination_of_evaluations]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : finite_strict_complete_distance.{0} (peirce_condition p)} {κ : ℝ} (X : main_structure_unitary_approximation_setup p Ω j κ)
  (P : valid_params_probabilistic_independence_bounds)

theorem exists_gamma_property (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, theta_log_map (g S) = theta_log_map S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.main_hypotheses_bundle_automorphic_transfer_framework_2 P) = X.main_hypotheses_bundle_automorphic_transfer_framework_2 P := by
  obtain ⟨g, hlg, hY⟩ := X.move z
  have hfix : ∀ s t c, s ≤ t → is_g_invariant_measurable X.C g {ω | c ≤ linear_combination_of_evaluations s t ω} := fun s t c hst =>
    ⟨measurable_set_ratio_ge_valuation_counting_bounds_3 s t c, by rw [← X.transition_matrix_zero_u, hY, X.fix z s t c hst]⟩
  have boolean_component_weight : ∀ c β, is_g_invariant_measurable X.C g {ω | c ≤ abs_ev ω β} := fun c β => by
    simpa only [bilinear_single_single_eq_abs] using hfix (Pi.single β 1) (Pi.single β 1) c le_rfl
  have hx : ∀ β, is_g_invariant_measurable X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [bilinear_zero_single_eq_snd] using hfix 0 (Pi.single β 1) 0 zero_le
  have hn : is_g_invariant_measurable X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [bilinear_zero_t_sum] using hfix 0 1 P.N zero_le
  have h_intro_36 : is_g_invariant_measurable X.C g P.matrix_is_real := by
    convert is_g_invariant_measurable.convex_set_iInter fun β => (boolean_component_weight P.A β).convex_inter (hx β) using 1
    ext ω
    simp [valid_params_probabilistic_independence_bounds.matrix_is_real]
  have h_o_exists : is_g_invariant_measurable X.C g P.escape_set := by
    convert h_intro_36.convex_inter ((is_g_invariant_measurable.finite_union_x fun β => boolean_component_weight (P.A + P.Δ) β).add_union_x hn) using 1
    ext ω
    simp [valid_params_probabilistic_independence_bounds.escape_set]
  exact ⟨g, hlg, hY, h_intro_36.2, h_o_exists.2⟩

theorem cell_measure_eq_real_measure {E : Set (OpSubgroupStructure B)} (hE : MeasurableSet E) : theta_log_map (X.C.cell E) = (shifted_finsupp_construction j κ).real E := by
  rw [← val_unfold, X.C.cell_measure_eq E hE, X.law]

theorem measure_meet_join_formula (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    theta_log_map (X.M P ⊓ X.Y z s t c ⊔ X.main_hypotheses_bundle_automorphic_transfer_framework_2 P) =
      (shifted_finsupp_construction j κ).real (P.matrix_is_real ∩ {ω | c ≤ linear_combination_of_evaluations s t ω} ∪ P.escape_set) := by
  obtain ⟨g, hlg, hY, hM, hO⟩ := exists_gamma_property X P z
  have h_intro_36 := P.measurable_set_band_measure_sets_2 (B := B)
  have hL := measurable_set_ratio_ge_valuation_counting_bounds_3 s t c
  rw [← hY, ← hM, ← hO, ← g.map_inf, ← g.map_sup, hlg, X.transition_matrix_zero_u, main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.main_hypotheses_bundle_automorphic_transfer_framework_2,
    ← X.C.cell_inter_inf _ _ h_intro_36 hL,
    ← X.C.cell_additive _ _ (h_intro_36.inter hL) P.measurable_set_band_measure_sets_3,
    cell_measure_eq_real_measure X ((h_intro_36.inter hL).union P.measurable_set_band_measure_sets_3)]

omit [DecidableEq B] in
theorem membership_in_conditions {ω : OpSubgroupStructure B} (h : ω ∈ P.matrix_is_real) (h' : ω ∉ P.escape_set) :
    ω ∈ P.band_set ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  simp only [valid_params_probabilistic_independence_bounds.escape_set, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, not_and, not_or,
    not_exists, not_le] at h'
  obtain ⟨h1, h2⟩ := h' h
  exact ⟨fun β => ⟨(h β).1, h1 β⟩, fun β => (h β).2, h2⟩

theorem measure_difference_upper_bound_valuation_counting_bounds_3 (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    theta_log_map (X.M P ⊓ X.Y z (Z_F_family T) 0 (T.card * P.A - θ) ⊔ X.main_hypotheses_bundle_automorphic_transfer_framework_2 P) - theta_log_map (X.main_hypotheses_bundle_automorphic_transfer_framework_2 P) ≤
      (shifted_finsupp_construction j κ).real (P.second_component_in_G (structure_morphism (fun β => Z_F_family T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [measure_meet_join_formula, main_structure_unitary_approximation_setup.main_hypotheses_bundle_automorphic_transfer_framework_2, cell_measure_eq_real_measure X P.measurable_set_band_measure_sets_3, sub_le_iff_le_add]
  refine (measureReal_mono fun ω hω => or_iff_not_imp_right.2 fun hO => ?_).trans
    (measureReal_union_le _ _)
  obtain ⟨hM, hc⟩ := hω.resolve_right hO
  obtain ⟨height_product_bound_height_invariance_and_dependence, hx, hN⟩ := membership_in_conditions P hM hO
  refine ⟨height_product_bound_height_invariance_and_dependence, hx, hN, ?_⟩
  have hz := bilinear_s_zero_sum (Z_F_family T) ω
  show ∑ β, (Z_F_family T β : ℝ) * (ω β).2 ≤ _
  rw [sum_indicator_mul_eq_finset_sum] at hz ⊢
  have hs := T.sum_le_card_nsmul (fun β => (ω β).1 + (ω β).2) _
    fun β _ => (height_product_bound_height_invariance_and_dependence β).2.le
  rw [Finset.sum_add_distrib, nsmul_eq_mul, mul_add] at hs
  have hT : (T.card : ℝ) ≤ Fintype.card B := by exact_mod_cast T.card_le_univ
  linarith [mul_le_mul_of_nonneg_right hT hΔ, hc.out]

theorem measure_difference_upper_bound_t (t : B → ℝ≥0) (γ : ℝ) :
    theta_log_map (X.M P ⊓ X.Y 0 0 t γ ⊔ X.main_hypotheses_bundle_automorphic_transfer_framework_2 P) - theta_log_map (X.main_hypotheses_bundle_automorphic_transfer_framework_2 P) ≤
      X.p_adic_prime_nonzero P - (shifted_finsupp_construction j κ).real (P.second_component_in_G (structure_morphism (fun β => t β) (γ - 1) P.N)) := by
  have h_intro_36 := P.measurable_set_band_measure_sets_2 (B := B)
  have h_o_exists := P.measurable_set_band_measure_sets_3 (B := B)
  rw [measure_meet_join_formula, main_structure_unitary_approximation_setup.p_adic_prime_nonzero, valued_lattice.rel, main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.main_hypotheses_bundle_automorphic_transfer_framework_2, ← X.C.cell_inter_inf _ _ h_intro_36 h_o_exists,
    Set.inter_eq_right.2 (fun _ h => h.1 : P.escape_set ⊆ _), val_unfold, val_unfold, cell_measure_eq_real_measure X h_o_exists,
    cell_measure_eq_real_measure X h_intro_36]
  set R := P.matrix_is_real ∩ {ω | γ ≤ linear_combination_of_evaluations 0 t ω} ∪ P.escape_set
  set K := P.second_component_in_G (structure_morphism (fun β => t β) (γ - 1) P.N)
  have hdisj : Disjoint R K := Set.disjoint_left.2 fun ω h1 h2 => by
    obtain ⟨height_product_bound_height_invariance_and_dependence, -, hN, hs⟩ := h2
    rcases h1 with ⟨-, hγ⟩ | ⟨-, ⟨β, hβ⟩ | hβ⟩
    · linarith [bilinear_zero_t_sum t ω, hγ.out]
    · linarith [(height_product_bound_height_invariance_and_dependence β).2, hβ]
    · linarith [hβ.out]
  have hsub : R ∪ K ⊆ P.matrix_is_real := Set.union_subset
    (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    fun ω h β => ⟨(h.1 β).1, h.2.1 β⟩
  have hK := P.measurable_set_preimage_band_measure_sets_2 (measurable_set_of_constrained_functions (fun β => (t β : ℝ)) (γ - 1) P.N)
  have h1 := measureReal_union (μ := shifted_finsupp_construction j κ) hdisj hK
  have h2 := measureReal_mono (μ := shifted_finsupp_construction j κ) hsub
  linarith
end section_start_7

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds
