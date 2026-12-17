import Proofs.bounded_submodule_norm
import Proofs.height_divisor_axioms

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_theory_main

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation)
include hC

theorem valuation_of_scaled_power {E : divisor_data Ω F} {a : F} (ha0 : a ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    P.to_fin_conversion (a * P.frame_K_of_other_place ^ E P) = P.to_fin_conversion a + E P := by
  rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F P _ _ ha0 (zpow_ne_zero _ (P.valuation_uniformizer_is_nonzero hC.h_val_surjective)),
    P.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.valuation_uniformizer_is_nonzero hC.h_val_surjective), P.valuation_uniformizer_val hC.h_val_surjective, mul_one]

theorem nonneg_order_subring {E : divisor_data Ω F} {a : F} (ha : a ∈ bounded_element_submodule Ω E) (ha0 : a ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    0 ≤ P.to_fin_conversion a + E P := by
  have h := valuation_divisibility_coeff hC ha P
  rwa [P.iff_le_valuation (mul_ne_zero ha0 (zpow_ne_zero _ (P.valuation_uniformizer_is_nonzero hC.h_val_surjective))),
    valuation_of_scaled_power hC ha0] at h

theorem val_zero_iff_degree_one {E : divisor_data Ω F} {a : F} (ha : a ∈ bounded_element_submodule Ω E) (ha0 : a ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    P.val (a * P.frame_K_of_other_place ^ E P) = 0 ↔ P.to_fin_conversion a + E P ≠ 0 := by
  have hy : a * P.frame_K_of_other_place ^ E P ≠ 0 :=
    mul_ne_zero ha0 (zpow_ne_zero _ (P.valuation_uniformizer_is_nonzero hC.h_val_surjective))
  have h0 := nonneg_order_subring hC ha ha0 P
  constructor
  · intro h
    have h1 := P.val_residue_exists hC.val_residue_approx (valuation_divisibility_coeff hC ha P)
    rw [h, map_zero, sub_zero, P.iff_le_valuation hy, valuation_of_scaled_power hC ha0] at h1
    omega
  · intro h
    apply P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
    rw [map_zero, sub_zero, P.iff_le_valuation hy, valuation_of_scaled_power hC ha0]
    omega

theorem valuation_zero_at_zero_valuation_residue_field_approximation (P : valuation_subring_data_reduced_basis_valuation Ω F) : P.val (0 : F) = 0 := by
  simpa using P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (0 : Ω)

theorem val_sum_on_A {ι : Type} (s : Finset ι) (c : ι → Ω) (f : ι → F) (P : valuation_subring_data_reduced_basis_valuation Ω F)
    (hf : ∀ i ∈ s, P.upper_tail_sup 0 (f i)) :
    P.upper_tail_sup 0 (∑ i ∈ s, algebraMap Ω F (c i) * f i) ∧
      P.val (∑ i ∈ s, algebraMap Ω F (c i) * f i) = ∑ i ∈ s, c i * P.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using P.zero_base_valuation_arithmetic_laurent_series 0, by simpa using valuation_zero_at_zero_valuation_residue_field_approximation hC P⟩
  | insert j s hj ih =>
    obtain ⟨hg, frame_derivative_formula⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h_filter_cond := hf j (Finset.mem_insert_self j s)
    have hm : P.upper_tail_sup 0 (algebraMap Ω F (c j) * f j) := by
      simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.zero_algebraMap hC.trivial_on_base (c j)) h_filter_cond
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨hC.multiplicative_to_additive_valuation Ω F P 0 _ _ hm hg, ?_⟩
    rw [P.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hm hg, frame_derivative_formula,
      P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (P.zero_algebraMap hC.trivial_on_base (c j)) h_filter_cond,
      P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]

theorem support_membership_via_vanishing {E : divisor_data Ω F} {a : F} (ha : a ∈ bounded_element_submodule Ω E) (ha0 : a ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    P ∈ (property_closed_under_division Ω a + E).support ↔ P.val (a * P.frame_K_of_other_place ^ E P) = 0 := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 ha0,
    val_zero_iff_degree_one hC ha ha0]

end

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

variable (Ω) in
def bounded_hull (S : Finset F) (l : S → L) : F := ∑ i : S, card_le_pow_self Ω (l i) * (i : F)

def evaluate_tag (S : Finset F) (P : valuation_subring_data_reduced_basis_valuation Ω F) (i : S) : Ω := P.val ((i : F) * P.frame_K_of_other_place ^ monomial_weight Ω S P)

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem span_implies_in_radius {S : Finset F} (hS : ∀ s ∈ S, s ∈ bounded_element_submodule Ω (monomial_weight Ω S)) (l : S → L) :
    bounded_hull Ω S l ∈ bounded_element_submodule Ω (monomial_weight Ω S) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  show algebraMap Ω F (algebraMap L Ω (l i)) * (i : F) ∈ bounded_element_submodule Ω (monomial_weight Ω S)
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hS i i.2)

theorem derivation_linear_combination_val (hC : conjecture_bundle_reduced_basis_valuation) {S : Finset F} (hS : ∀ s ∈ S, s ∈ bounded_element_submodule Ω (monomial_weight Ω S)) (l : S → L)
    (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    P.val (bounded_hull Ω S l * P.frame_K_of_other_place ^ monomial_weight Ω S P) = ∑ i, algebraMap L Ω (l i) * evaluate_tag S P i := by
  simp only [bounded_hull, Finset.sum_mul, mul_assoc]
  exact (val_sum_on_A hC Finset.univ (fun i => algebraMap L Ω (l i))
    (fun i : S => (i : F) * P.frame_K_of_other_place ^ monomial_weight Ω S P) P fun i _ => valuation_divisibility_coeff hC (hS i i.2) P).2

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem valuation_preserved_under_equal_residue_field {S : Finset F} (P : valuation_subring_data_reduced_basis_valuation Ω F) (h : monomial_weight Ω S P = -low (fun s : S => (s : F)) P)
    (b : Valuation Ω ℝ≥0) :
    center_subring (fun s : S => (s : F)) P b = Finset.univ.sup fun i => b (evaluate_tag S P i) := by
  simp only [center_subring, evaluate_tag, h, zpow_neg, div_eq_mul_inv]

end

end valuation_theory_main

theorem valuation_theory_main : base_implies_conjecture_6 := by
  intro hB hAv h_measure_bound_4 L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ _ S hS total_coeff_degree Q hQ
  have hC := hB.1
  obtain ⟨h_finrank_le_s, -, h_lo⟩ := h_measure_bound_4 Ω F
  obtain ⟨hmem, -, h_forall_k_j⟩ := h_finrank_le_s S hS
  obtain ⟨hA1, hA2, coeff_map_2⟩ := hAv L Ω t hL S
  have := hL.l_alg_closed
  have discrete_gaussian_lattice : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, valuation_theory_main.evaluate_tag S P ≠ 0 := by
    intro P h
    obtain ⟨-, s, hs, hs0, add_order_eq_n⟩ := h_forall_k_j P
    exact (valuation_theory_main.val_zero_iff_degree_one hC (hmem s hs) hs0 P).mp (congrFun h ⟨s, hs⟩) (by omega)
  obtain ⟨z0, norm_nonneg_z, h_z_ne_zero_2⟩ := hA2 F (fun i : S => (i : F)) hS.map_ne_x
  obtain ⟨relative_measure_of_cell_submodule, h_last_bound⟩ := hA1 (insert z0 Q) (by
    rw [Finset.mem_insert, not_or]; exact ⟨fun h => norm_nonneg_z h.symm, hQ⟩)
  have hs0 : valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule ≠ 0 := by
    have := h_z_ne_zero_2 relative_measure_of_cell_submodule (h_last_bound z0 (Finset.mem_insert_self _ _))
    simp only [Algebra.smul_def] at this
    exact this
  have convex_comb_in_unit := valuation_theory_main.span_implies_in_radius hmem relative_measure_of_cell_submodule
  have h_z_nonneg := valuation_theory_main.support_membership_via_vanishing hC convex_comb_in_unit hs0
  obtain ⟨lie_adjoint_and_bilinear_forms, hP2⟩ : (property_closed_under_division Ω (valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule) + monomial_weight Ω S).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    intro h
    have h1 := congrArg divisor_data.degree_2 h
    have h0 : divisor_data.degree_2 (0 : divisor_data Ω F) = 0 := by simp [divisor_data.degree_2]
    rw [divisor_data.add_is_additive, hC.valuation_sep Ω F _ hs0, h0] at h1
    omega
  have := hC.infinitely_many_valuations_2 Ω F
  obtain ⟨valuation_subring_matrix_transfer, hP1⟩ := Infinite.exists_notMem_finset (property_closed_under_division Ω (valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule) + monomial_weight Ω S).support
  have h_sum_ne_zero_2 : ∑ i, algebraMap L Ω (relative_measure_of_cell_submodule i) * valuation_theory_main.evaluate_tag S valuation_subring_matrix_transfer i ≠ 0 := by
    rw [← valuation_theory_main.derivation_linear_combination_val hC hmem relative_measure_of_cell_submodule valuation_subring_matrix_transfer]
    exact fun h => hP1 ((h_z_nonneg valuation_subring_matrix_transfer).mpr h)
  obtain ⟨-, product_manifold_block_decomposition, aeval_ne_zero_8, h_q_plus_one_bound⟩ := coeff_map_2 (valuation_theory_main.evaluate_tag S valuation_subring_matrix_transfer) relative_measure_of_cell_submodule h_sum_ne_zero_2
  have hz : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, ∃ z : S → L, z ≠ 0 ∧ ∀ l : S → L, l ⬝ᵥ z ≠ 0 →
      ∑ i, algebraMap L Ω (l i) • valuation_theory_main.evaluate_tag S P i ≠ 0 := fun P => hA2 Ω (valuation_theory_main.evaluate_tag S P) (discrete_gaussian_lattice P)
  choose generator_map_basis_enumeration_generator_decomposition h_gen_prop hzf using hz
  obtain ⟨l1, l_ne_one⟩ := hA1 (product_manifold_block_decomposition ∪ (property_closed_under_division Ω (valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule) + monomial_weight Ω S).support.image generator_map_basis_enumeration_generator_decomposition) (by
    rw [Finset.mem_union, not_or, Finset.mem_image]
    exact ⟨aeval_ne_zero_8, fun ⟨P, _, h⟩ => h_gen_prop P h⟩)
  have hV1 : ∀ P ∈ (property_closed_under_division Ω (valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule) + monomial_weight Ω S).support,
      ∑ i, algebraMap L Ω (l1 i) * valuation_theory_main.evaluate_tag S P i ≠ 0 := fun P hP => by
    have := hzf P l1 (l_ne_one _ (Finset.mem_union_right _ (Finset.mem_image_of_mem generator_map_basis_enumeration_generator_decomposition hP)))
    simpa only [smul_eq_mul] using this
  have h_lie_adjoint := hV1 lie_adjoint_and_bilinear_forms hP2
  have hp2 := (coeff_map_2 (valuation_theory_main.evaluate_tag S lie_adjoint_and_bilinear_forms) l1 h_lie_adjoint).1
  have spectrum_map_comp := h_q_plus_one_bound l1 (fun z hz => l_ne_one z (Finset.mem_union_left _ hz)) _ hp2
  have h_convex_combo := valuation_theory_main.span_implies_in_radius hmem l1
  have hs1 : valuation_theory_main.bounded_hull Ω S l1 ≠ 0 := fun h => h_lie_adjoint (by
    rw [← valuation_theory_main.derivation_linear_combination_val hC hmem l1 lie_adjoint_and_bilinear_forms, h, zero_mul, valuation_theory_main.valuation_zero_at_zero_valuation_residue_field_approximation hC])
  have row_op_closed : list_not_in_image Ω [-valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule / valuation_theory_main.bounded_hull Ω S l1] := by
    intro v frame_derivative_formula e he
    rw [List.mem_singleton] at frame_derivative_formula
    subst frame_derivative_formula
    have h1 : valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule = algebraMap Ω F (-e) * valuation_theory_main.bounded_hull Ω S l1 := by
      rw [map_neg, ← he, neg_div, neg_neg, div_mul_cancel₀ _ hs1]
    have h2 := (h_z_nonneg lie_adjoint_and_bilinear_forms).mp hP2
    rw [h1, mul_assoc, lie_adjoint_and_bilinear_forms.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
      (lie_adjoint_and_bilinear_forms.zero_algebraMap hC.trivial_on_base _) (valuation_divisibility_coeff hC h_convex_combo lie_adjoint_and_bilinear_forms),
      lie_adjoint_and_bilinear_forms.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx, valuation_theory_main.derivation_linear_combination_val hC hmem l1 lie_adjoint_and_bilinear_forms] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [neg_eq_zero.mp h3, map_zero, div_eq_zero_iff] at he
      rcases he with h4 | h4
      · exact hs0 (neg_eq_zero.mp h4)
      · exact hs1 h4
    · exact h_lie_adjoint h3
  have h_basis_ext := Set.Finite.preimage (f := algebraMap L Ω)
    (fun _ _ _ _ h => (algebraMap L Ω).injective h) (h_lo _ row_op_closed).1
  have hfin := ((spectrum_map_comp.union h_basis_ext).union
    (Q.image fun z => -(relative_measure_of_cell_submodule ⬝ᵥ z) / (l1 ⬝ᵥ z)).finite_toSet).union (Set.finite_singleton 0)
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  simp only [Set.mem_union, not_or, Set.mem_singleton_iff] at hc
  obtain ⟨⟨⟨first_component, h_inner_pair⟩, mat_vec_eq_delta⟩, hc0⟩ := hc
  have hsplit : ∀ P : valuation_subring_data_reduced_basis_valuation Ω F,
      P.val (valuation_theory_main.bounded_hull Ω S (fun i => relative_measure_of_cell_submodule i + c * l1 i) * P.frame_K_of_other_place ^ monomial_weight Ω S P) =
        P.val (valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule * P.frame_K_of_other_place ^ monomial_weight Ω S P) +
          algebraMap L Ω c * P.val (valuation_theory_main.bounded_hull Ω S l1 * P.frame_K_of_other_place ^ monomial_weight Ω S P) := by
    intro P
    simp only [valuation_theory_main.derivation_linear_combination_val hC hmem, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have hsum : valuation_theory_main.bounded_hull Ω S (fun i => relative_measure_of_cell_submodule i + c * l1 i) =
      valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule + algebraMap Ω F (algebraMap L Ω c) * valuation_theory_main.bounded_hull Ω S l1 := by
    simp only [valuation_theory_main.bounded_hull, card_le_pow_self, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have ha0 : valuation_theory_main.bounded_hull Ω S (fun i => relative_measure_of_cell_submodule i + c * l1 i) ≠ 0 := by
    intro h
    have h1 := hsplit lie_adjoint_and_bilinear_forms
    rw [h, zero_mul, valuation_theory_main.valuation_zero_at_zero_valuation_residue_field_approximation hC, (h_z_nonneg lie_adjoint_and_bilinear_forms).mp hP2, zero_add,
      valuation_theory_main.derivation_linear_combination_val hC hmem l1 lie_adjoint_and_bilinear_forms] at h1
    exact mul_ne_zero ((map_ne_zero _).mpr hc0) h_lie_adjoint h1.symm
  have ham := valuation_theory_main.span_implies_in_radius hmem (fun i => relative_measure_of_cell_submodule i + c * l1 i)
  refine ⟨fun i => relative_measure_of_cell_submodule i + c * l1 i, valuation_theory_main.bounded_hull Ω S (fun i => relative_measure_of_cell_submodule i + c * l1 i),
    (property_closed_under_division Ω (valuation_theory_main.bounded_hull Ω S (fun i => relative_measure_of_cell_submodule i + c * l1 i)) + monomial_weight Ω S).support, ?_, rfl, ?_, ?_⟩
  ·
    intro z hz h
    have psi_single_dot_v_eq_psi_v : (fun i => relative_measure_of_cell_submodule i + c * l1 i) ⬝ᵥ z = relative_measure_of_cell_submodule ⬝ᵥ z + c * (l1 ⬝ᵥ z) := by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [psi_single_dot_v_eq_psi_v] at h
    have h0 := h_last_bound z (Finset.mem_insert_of_mem hz)
    by_cases h1 : l1 ⬝ᵥ z = 0
    · rw [h1, mul_zero, add_zero] at h
      exact h0 h
    · apply mat_vec_eq_delta
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨z, hz, ?_⟩
      rw [div_eq_iff h1]
      linear_combination -h
  ·
    refine ⟨ha0, ⟨_, rfl⟩, ?_⟩
    ext P
    have co_intertwining : (property_closed_under_division Ω (valuation_theory_main.bounded_hull Ω S (fun i => relative_measure_of_cell_submodule i + c * l1 i)) + monomial_weight Ω S) P =
        P.to_fin_conversion (valuation_theory_main.bounded_hull Ω S (fun i => relative_measure_of_cell_submodule i + c * l1 i)) + monomial_weight Ω S P := by
      rw [Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 ha0]
    have hn := valuation_theory_main.nonneg_order_subring hC ham ha0 P
    have hle : P.to_fin_conversion (valuation_theory_main.bounded_hull Ω S (fun i => relative_measure_of_cell_submodule i + c * l1 i)) + monomial_weight Ω S P ≤ 1 := by
      by_contra hgt
      by_cases h1 : P.val (valuation_theory_main.bounded_hull Ω S l1 * P.frame_K_of_other_place ^ monomial_weight Ω S P) = 0
      · have hP : P ∉ (property_closed_under_division Ω (valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule) + monomial_weight Ω S).support := fun hP =>
          hV1 P hP (by rw [← valuation_theory_main.derivation_linear_combination_val hC hmem l1 P]; exact h1)
        have h0 : P.val (valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule * P.frame_K_of_other_place ^ monomial_weight Ω S P) ≠ 0 := fun h =>
          hP ((h_z_nonneg P).mpr h)
        have h2 := hsplit P
        rw [h1, mul_zero, add_zero] at h2
        have h3 := (valuation_theory_main.val_zero_iff_degree_one hC ham ha0 P).mpr (by omega)
        rw [h2] at h3
        exact h0 h3
      · have h_sum_zero : P.to_fin_conversion (valuation_theory_main.bounded_hull Ω S l1) + monomial_weight Ω S P = 0 := by
          by_contra h
          exact h1 ((valuation_theory_main.val_zero_iff_degree_one hC h_convex_combo hs1 P).mpr h)
        have hdc : valuation_theory_main.bounded_hull Ω S l1 * (valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule / valuation_theory_main.bounded_hull Ω S l1) =
            valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule := mul_div_cancel₀ _ hs1
        have hu : valuation_theory_main.bounded_hull Ω S (fun i => relative_measure_of_cell_submodule i + c * l1 i) = -valuation_theory_main.bounded_hull Ω S l1 *
            (-valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule / valuation_theory_main.bounded_hull Ω S l1 - algebraMap Ω F (algebraMap L Ω c)) := by
          rw [hsum]
          linear_combination -hdc
        have kernel_nonzero : -valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule / valuation_theory_main.bounded_hull Ω S l1 -
            algebraMap Ω F (algebraMap L Ω c) ≠ 0 := by
          intro h
          rw [h, mul_zero] at hu
          exact ha0 hu
        have h4 := hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F P _ _ (neg_ne_zero.mpr hs1) kernel_nonzero
        rw [← hu, P.valuation_neg_symmetry hC.valuation_log_index_multiplicative_height_valuation_decompositio] at h4
        apply h_inner_pair
        show ∃ P : valuation_subring_data_reduced_basis_valuation Ω F, 2 ≤ P.to_fin_conversion (-valuation_theory_main.bounded_hull Ω S relative_measure_of_cell_submodule / valuation_theory_main.bounded_hull Ω S l1 -
          algebraMap Ω F (algebraMap L Ω c))
        exact ⟨P, by omega⟩
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    rw [co_intertwining]
    split_ifs <;> omega
  ·
    intro b
    by_cases hb : b.1 (∑ i, algebraMap L Ω (l1 i) * valuation_theory_main.evaluate_tag S lie_adjoint_and_bilinear_forms i) =
        Finset.univ.sup fun i => b.1 (valuation_theory_main.evaluate_tag S lie_adjoint_and_bilinear_forms i)
    · refine ⟨lie_adjoint_and_bilinear_forms, ?_⟩
      rw [hsplit, (h_z_nonneg lie_adjoint_and_bilinear_forms).mp hP2, zero_add, valuation_theory_main.derivation_linear_combination_val hC hmem l1 lie_adjoint_and_bilinear_forms, map_mul, b.2.1 c hc0,
        one_mul, hb, valuation_theory_main.valuation_preserved_under_equal_residue_field lie_adjoint_and_bilinear_forms (h_forall_k_j lie_adjoint_and_bilinear_forms).1]
    · refine ⟨valuation_subring_matrix_transfer, ?_⟩
      rw [valuation_theory_main.derivation_linear_combination_val hC hmem _ valuation_subring_matrix_transfer, valuation_theory_main.valuation_preserved_under_equal_residue_field valuation_subring_matrix_transfer (h_forall_k_j valuation_subring_matrix_transfer).1]
      by_contra h
      exact first_component ⟨b, hb, h⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
