import Proofs.hahn_series_algebra_map
import Proofs.germ_structure_implications

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem

open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace valuation_subring_lifting

theorem nat_is_unit_in_valuation_subring {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  have hmem : (n : K)⁻¹ ∈ O := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem nat_is_unit_in_valuation_subring_subring {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O.toSubring) := by
  have hmem : (n : K)⁻¹ ∈ O.toSubring := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem poly_map_coeff_commutes {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (D : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (D.map ρ).c j w = ρ (D.c j w) := by
  simp [step_function_structure_matrix_step_filtration_foundations.c, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.map_coeff]

theorem derivation_transfer (cells : pair_with_step_bound) {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g) (D : step_function_structure_matrix_step_filtration_foundations K g) (frame_derivative_formula : D.good_hypotheses)
    (hn : D.sub_equiv_mapped_inductive) (height_product_bound_height_invariance_and_dependence : ∀ p ∈ full_index_range g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : step_function_structure_matrix_step_filtration_foundations O g, D₀.good_hypotheses ∧ D₀.sub_equiv_mapped_inductive ∧ D₀.map O.subtype = D := by
  have cubic_diophantine_bound_for_helper_fn := (cells.height_with_iff.generate K O.toSubring g D hg
    (nat_is_unit_in_valuation_subring_subring O hq _ (Nat.factorial_ne_zero _)) frame_derivative_formula).2 hn height_product_bound_height_invariance_and_dependence
  obtain ⟨D₀, h1, h2, h3, -⟩ := (cells.height_with_iff.ring_span_char K g D frame_derivative_formula).2.2.2.2.2.2 O O.subtype
    O.subtype_injective (fun j w => ⟨⟨_, cubic_diophantine_bound_for_helper_fn j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end valuation_subring_lifting

theorem valuation_subring_lifting : pair_with_step_bound_implies_integrally_closed_image := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' group_convolution_form existence_special_eigenvector group_action_jet_smoothness O ev pos_log_bound cone_satisfaction
  obtain ⟨z, hz, h_xj_in_o, l, hl⟩ := cone_satisfaction
  obtain ⟨b, D, h_solution_exists, co_intertwining⟩ := (hD.triple_from_pair K C group_convolution_form z).1 hz
  obtain ⟨⟨-, h_etale_chart_2, obtain_component_7, Φ, hΦ, -⟩, h_clearable_product, -⟩ := h_solution_exists
  have hq : ∀ c : ℚ, (c : K) ∈ O := pos_log_bound.2.1
  have height_product_bound_height_invariance_and_dependence : ∀ p ∈ full_index_range g, D.c p.1 p.2 ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := h_xj_in_o q
    rw [← co_intertwining] at h
    exact h
  obtain ⟨D₀, cons_le_sum_pairs, quadratic_form_real_part_nonnegativity, is_unit_preserved_under_ring_map⟩ := valuation_subring_lifting.derivation_transfer cells O hq hg D h_etale_chart_2 h_clearable_product height_product_bound_height_invariance_and_dependence
  subst is_unit_preserved_under_ring_map
  refine ⟨D₀, Φ, cons_le_sum_pairs, quadratic_form_real_part_nonnegativity, hΦ, ?_⟩
  have hdisc := hD.discr O D₀ z.1
    (valuation_subring_lifting.nat_is_unit_in_valuation_subring O hq _ (Nat.factorial_ne_zero _)) cons_le_sum_pairs quadratic_form_real_part_nonnegativity obtain_component_7
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₀.pad_with_one co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₀.pad_with_one co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom (D₀.pad_with_one co i)) =
        (D₀.map O.subtype).pad_with_one co := by
      funext i
      simp [step_function_structure_matrix_step_filtration_foundations.pad_with_one, valuation_subring_lifting.poly_map_coeff_commutes]
    rw [e] at h
    rw [← co_intertwining, ← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₀.pad_with_one co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
