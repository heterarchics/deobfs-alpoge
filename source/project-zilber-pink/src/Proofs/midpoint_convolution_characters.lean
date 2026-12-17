module

public import Proofs.mobius_one_point_embedding
import Proofs.step_function_integration_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
open normed_smul_metric_space katet_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
  {X Y Z : full_equivalence_data a}

theorem midpoint_containment_slice (h : all_four_evals_vanish Z X) (s) :
    valid_params_probabilistic_independence_bounds ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.half_sum_def s) :=
  (X.V_V_prime_orthogonal.witness_equivalence_under_condition.1 (h.equivalent_pair_V_orthogonality s).1).relation_smul_left _

theorem midpoint_containment_full (h : all_four_evals_vanish Z X) :
    valid_params_probabilistic_independence_bounds ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    valid_params_probabilistic_independence_bounds ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  have k := fun s => (h.equivalent_pair_V_orthogonality s).2
  have eventually_relation_at_top := X.V_V_prime_orthogonal.between_add_closed (k ((0 : ZMod p) : OnePoint (ZMod p))).1 (k OnePoint.infty).1
  have h_mirror_add := X.V_V_prime_orthogonal.between_add_closed (k OnePoint.infty).2 (k ((0 : ZMod p) : OnePoint (ZMod p))).2
  simp only [at_zero_is_e0, H_at_zero_eq_h_one] at eventually_relation_at_top h_mirror_add
  exact ⟨((X.V_V_prime_orthogonal.witness_equivalence_under_condition.1 eventually_relation_at_top).smul _).relation_smul_left _,
    ((X.V_V_prime_orthogonal.witness_equivalence_under_condition.1 h_mirror_add).smul _).relation_smul_left _⟩

def half_sum_definition (Z X : full_equivalence_data a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem slice_sum_decomposition (h : all_four_evals_vanish Z X) (s t) :
    Z.F (one_point_to_finsupp s) ⊞₂ X.H (one_point_embedding t) = (Z.half_sum_def s ⊞₂ X.half_sum_def t) ⊞₂ half_sum_definition Z X := by
  rw [← (Z.half_convolution_decomposition s).1, ← (X.half_convolution_decomposition t).2, valid_params_probabilistic_independence_bounds.parallelogram_law_multilinear_form_constructions (Z.V_V_prime_orthogonal.smul _)
    (X.V_V_prime_orthogonal.symm.smul _) (midpoint_containment_slice Z.reflexive_bounded_linear_combination_extremality s) (midpoint_containment_slice h.symm t) (midpoint_containment_slice h s).symm
    (midpoint_containment_slice X.reflexive_bounded_linear_combination_extremality t).symm (midpoint_containment_full h).1.symm, half_sum_definition]

theorem cross_slice_sum_identity (h : all_four_evals_vanish Z X) {s t} (hst : s ≠ t) :
    (Z.F (one_point_to_finsupp s) ⊞₂ X.H (one_point_embedding t)) ⊞₂ (Z.F (one_point_to_finsupp t) ⊞₂ X.H (one_point_embedding s)) =
      half_sum_definition Z X ⊞₂ half_sum_definition Z X := by
  have o : half_sum_definition Z X ⊞₂ ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V) = 0 :=
    (relation_pair_compatibility (X.V_V_prime_orthogonal.symm.smul _) (Z.V_V_prime_orthogonal.smul _) (midpoint_containment_full h).1.symm (midpoint_containment_full h).2.symm).1
  have k : ∀ s t, valid_params_probabilistic_independence_bounds (half_sum_definition Z X) ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V)
      (Z.half_sum_def s ⊞₂ X.half_sum_def t) := fun s t =>
    (relation_pair_compatibility (X.V_V_prime_orthogonal.symm.smul _) (Z.V_V_prime_orthogonal.smul _) (midpoint_containment_full h).1.symm (midpoint_containment_full h).2.symm).2 _
      (valid_params_probabilistic_independence_bounds.box (X.V_V_prime_orthogonal.smul _) (midpoint_containment_slice h s) (midpoint_containment_slice X.reflexive_bounded_linear_combination_extremality t)).symm
      (valid_params_probabilistic_independence_bounds.box (Z.V_V_prime_orthogonal.smul _) (midpoint_containment_slice Z.reflexive_bounded_linear_combination_extremality s) (midpoint_containment_slice h.symm t))
  rw [slice_sum_decomposition h, slice_sum_decomposition h, valid_params_probabilistic_independence_bounds.parallelogram_law_multilinear_form_constructions o o (k s t) (k t s) (k s t) (k t s) (zero_mem_congruence_set_proved o),
    (relation_pair_compatibility (X.distinct_index_orthogonality hst.symm) (Z.distinct_index_orthogonality hst) (triple_product_cross_index h hst.symm) (triple_product_same_index_combined_element_construction h hst.symm)).1,
    midpoint_zero_left]

theorem constant_on_slice.lift_additivity_formula (hf : constant_on_slice Z X) (h : all_four_evals_vanish Z X) {s t u} (hst : s ≠ t) (transcendence_basis_implies_intermediate_field_generation : s ≠ u) :
    Z.F (one_point_to_finsupp s) ⊞₂ X.H (one_point_embedding t) = Z.F (one_point_to_finsupp s) ⊞₂ X.H (one_point_embedding u) := by
  rw [slice_sum_decomposition h, slice_sum_decomposition h, hf s t u hst transcendence_basis_implies_intermediate_field_generation]

theorem exists_group_element_separating_characters {d : finsupp_zmod_p p} {φ φ' : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) (hφ' : is_nonzero_vanishing_eventually p φ')
    (hd : φ d = 1) (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = d ∧ twist_by_subgroup_element g (dual_eval_map p 0) = φ ∧
      twist_by_subgroup_element g (dual_eval_map p 0 - dual_eval_map p 1) = φ' := by
  obtain ⟨v, boolean_component_weight⟩ := DFunLike.ne_iff.1 (sub_ne_zero.2 ne)
  obtain ⟨w, hw⟩ : ∃ w, φ w - φ' w = 1 := ⟨((φ - φ') v)⁻¹ • v, by
    rw [← LinearMap.sub_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ boolean_component_weight]⟩
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow ![d, w - φ w • d] ![φ, φ - φ'] (fun i => by
      fin_cases i
      exacts [hφ, ⟨sub_ne_zero.2 ne, (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩])
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hd, hd']
      linear_combination hw
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  simpa [LinearMap.sub_comp] using congrArg₂ (· - ·) (hg 0).2 (hg 1).2

theorem constant_on_slice.four_point_cayley_matrix (hf : constant_on_slice Z X) (h : all_four_evals_vanish Z X) {d : finsupp_zmod_p p} {φ φ' : complex_structure_matrix p}
    (hφ : is_nonzero_vanishing_eventually p φ) (hφ' : is_nonzero_vanishing_eventually p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) :
    Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.h_map_smul _ φ (inv_ne_zero hd), ← X.h_map_smul _ φ' (inv_ne_zero hd')]
  by_cases hc : (φ d)⁻¹ • φ = (φ' d)⁻¹ • φ'
  · rw [hc]
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_group_element_separating_characters (d := d) (hφ.smul (inv_ne_zero hd))
    (hφ'.smul (inv_ne_zero hd')) (by simp [hd]) (by simp [hd']) hc
  have key := hf.lift_additivity_formula h zero_point_ne_infty (zero_ne_one' (p := p))
  have e₁ : X.H ((φ d)⁻¹ • φ) = a.to_module_map g (X.H (one_point_embedding OnePoint.infty)) :=
    (congrArg X.H h₁.symm).trans (X.module_map_eq g (one_point_embedding OnePoint.infty) (one_point_pairing_finite_support _)).symm
  have e₂ : X.H ((φ' d)⁻¹ • φ') = a.to_module_map g (X.H (one_point_embedding ((1 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [X.module_map_eq g _ (one_point_pairing_finite_support _), one_point_embedding_at_one_equals_difference]; exact congrArg X.H h₂.symm
  rw [at_zero_is_e0] at key; rw [e₁, e₂, ← h₀, ← Z.module_map_equiv g _ (basis_ne_zero_x 0), ← equivariant_map_additive, ← equivariant_map_additive, key]

def epsilon_choice_nonvanishing (d : finsupp_zmod_p p) : complex_structure_matrix p := Classical.epsilon fun φ => is_nonzero_vanishing_eventually p φ ∧ φ d ≠ 0
theorem canonical_character_nonvanishing {d : finsupp_zmod_p p} (hd : d ≠ 0) : is_nonzero_vanishing_eventually p (epsilon_choice_nonvanishing d) ∧ epsilon_choice_nonvanishing d d ≠ 0 := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hd
  exact Classical.epsilon_spec (p := fun φ : complex_structure_matrix p => is_nonzero_vanishing_eventually p φ ∧ φ d ≠ 0)
    ⟨dual_eval_map p n, basis_vector_is_finite_support n, hn⟩

def combined_element_definition (Z X : full_equivalence_data a) (d : finsupp_zmod_p p) : M.F := Z.F d ⊞₂ X.H (epsilon_choice_nonvanishing d)

section single_map_equivalence_data
variable (hf : constant_on_slice Z X) (h : all_four_evals_vanish Z X)
include hf h
theorem constant_on_slice.convolution_formula_via_character {d : finsupp_zmod_p p} {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) :
    combined_element_definition Z X d = Z.F d ⊞₂ X.H φ :=
  have hd₀ : d ≠ 0 := by rintro rfl; exact hd (map_zero φ)
  hf.four_point_cayley_matrix h (canonical_character_nonvanishing hd₀).1 hφ (canonical_character_nonvanishing hd₀).2 hd

theorem constant_on_slice.convolution_at_basis_elements (i : ℕ) : combined_element_definition Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.convolution_formula_via_character h (basis_vector_is_finite_support i) (by simp)

theorem constant_on_slice.convolution_equivariance_under_group (g : eventually_basis_fixing_subgroup p) (d) (hd : d ≠ 0) :
    a.to_module_map g (combined_element_definition Z X d) = combined_element_definition Z X (g.1 d) := by
  obtain ⟨hφ, h_phi_4⟩ := canonical_character_nonvanishing hd
  rw [combined_element_definition, equivariant_map_additive, Z.module_map_equiv g d hd, X.module_map_eq g _ hφ]
  exact (hf.convolution_formula_via_character h (hφ.twist_by_subgroup_element g) (by simpa using h_phi_4)).symm

theorem constant_on_slice.convolution_invariant_under_scalar (c : ZMod p) (d) (hc : c ≠ 0) : combined_element_definition Z X (c • d) = combined_element_definition Z X d := by
  by_cases hd : d = 0
  · rw [hd, _root_.smul_zero]
  obtain ⟨hφ, h_phi_4⟩ := canonical_character_nonvanishing hd
  rw [hf.convolution_formula_via_character h hφ (by simp [h_phi_4, hc]), Z.f_map_smul c d hc, combined_element_definition]

theorem constant_on_slice.convolution_additive_identity : combined_element_definition Z X (e p 0 + e p 1) ⊞₂ combined_element_definition Z X (e p 1) =
    combined_element_definition Z X (e p 0) ⊞₂ combined_element_definition Z X (e p 1) := by
  have k : ∀ s t, s ≠ t → combined_element_definition Z X (one_point_to_finsupp s) ⊞₂ combined_element_definition Z X (one_point_to_finsupp t) = half_sum_definition Z X ⊞₂ half_sum_definition Z X :=
    fun s t hst => by
      rw [hf.convolution_formula_via_character h (one_point_pairing_finite_support t) (mt bilinear_form_vanishes_iff_eq_public.1 hst.symm),
        hf.convolution_formula_via_character h (one_point_pairing_finite_support s) (mt bilinear_form_vanishes_iff_eq_public.1 hst), cross_slice_sum_identity h hst]
  rw [← one_point_to_finsupp_at_one_equals_sum, ← at_zero_is_e0]
  exact (k _ _ infty_ne_one_point.symm).trans (k _ _ zero_point_ne_infty).symm

end single_map_equivalence_data

theorem dual_pair_predicate_holds (X : full_equivalence_data a) (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f i) (X.h i) :=
  X.F_H_compatibility (basis_vector_is_finite_support i) (by simp)

theorem triple_relation_second_form (h : all_four_evals_vanish Z X) (i j : ℕ) : valid_params_probabilistic_independence_bounds (X.f i) (X.h i) (Z.f j) := by
  refine (dual_pair_predicate_holds X i).witness_equivalence_under_condition.1 (h.equiv_relation_F_H_pairing (basis_vector_is_finite_support i) (by simp) (basis_ne_zero_x j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [hij])]

theorem cross_relation_f_h_with_Zh (h : all_four_evals_vanish Z X) (i j : ℕ) : valid_params_probabilistic_independence_bounds (X.f i) (X.h i) (Z.h j) := by
  refine (dual_pair_predicate_holds X i).witness_equivalence_under_condition.1 (h.equiv_relation_H_H_pairing (basis_vector_is_finite_support i) (by simp) (basis_vector_is_finite_support j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [Ne.symm hij])]

theorem orthogonality_off_diagonal (h : all_four_evals_vanish Z X) {i j : ℕ} (ne : j ≠ i) : fin_sum_inclusion (Z.f i) (X.h j) = 0 := by
  rw [h.f_h_inner_product (basis_vector_is_finite_support j) (basis_ne_zero_x i)]; simp [ne]

theorem pairing_Zf0_Xf1_vanishes (h : all_four_evals_vanish Z X) : fin_sum_inclusion (Z.f 0) (X.f 1) = 0 :=
  h.equiv_F_orthogonality (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using congrArg (dual_eval_map p 0) hst, by simpa using congrArg (dual_eval_map p 1) hst⟩)

theorem pairing_Zh0_Xh1_vanishes (h : all_four_evals_vanish Z X) : fin_sum_inclusion (Z.h 0) (X.h 1) = 0 :=
  h.equiv_H_orthogonality (basis_vector_is_finite_support 0) (basis_vector_is_finite_support 1) (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using LinearMap.congr_fun hst (e p 0),
      by simpa using LinearMap.congr_fun hst (e p 1)⟩)

def constant_on_slice.unit_factor_two (hf : constant_on_slice Z X) (h : all_four_evals_vanish Z X) : single_map_equivalence_data a where
  F := combined_element_definition Z X
  module_map_equiv := hf.convolution_equivariance_under_group h
  f_map_smul := hf.convolution_invariant_under_scalar h
  mean := by rw [hf.convolution_at_basis_elements h, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, Z.mean, X.H_phi_vanishes (basis_vector_is_finite_support 0), add_zero]
  inner_product_zero := by
    rw [hf.convolution_at_basis_elements h, hf.convolution_at_basis_elements h, valid_params_probabilistic_independence_bounds.weight_subadditivity_product (dual_pair_predicate_holds X 0).symm (dual_pair_predicate_holds X 1).symm
      (triple_relation_second_form h 0 0).symm (triple_relation_second_form h 0 1).symm (cross_relation_f_h_with_Zh X.reflexive_bounded_linear_combination_extremality 0 1).symm (triple_relation_second_form h 1 0).symm
      (triple_relation_second_form h 1 1).symm (cross_relation_f_h_with_Zh X.reflexive_bounded_linear_combination_extremality 1 0).symm, Z.inner_product_zero, X.orthogonality_eq, hermitian_trace_form_symmetric,
      orthogonality_off_diagonal h zero_ne_one, orthogonality_off_diagonal h one_ne_zero]; ring
  f_add_indep_swap := hf.convolution_additive_identity h

theorem constant_on_slice.le (hf : constant_on_slice Z X) (h : all_four_evals_vanish Z X) : Le X Z := by
  have hQ : ∀ i, (hf.unit_factor_two h).F (e p i) = Z.f i ⊞₂ X.h i := hf.convolution_at_basis_elements h
  have hQ' : ∀ i, (hf.dual_rep.unit_factor_two h.dual_rep).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.dual_rep.convolution_at_basis_elements h.dual_rep i).trans (by rw [f_eq_h_of_f, h_eq_f_of_h])
  have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (Z.f 0 ⊞₂ X.h 0) (Z.h 0 ⊞₂ X.f 0) :=
    (relation_pair_compatibility (dual_pair_predicate_holds X 0).symm Z.weight_inverse_exists (triple_relation_second_form h 0 0).symm (cross_relation_f_h_with_Zh h 0 0).symm).1
  obtain ⟨D, hF, hH⟩ := extend_Q_to_X_with_H_condition (hf.unit_factor_two h) (hf.dual_rep.unit_factor_two h.dual_rep)
    (by rw [hQ, hQ']; exact o)
    (by
      rw [hQ, hQ', valid_params_probabilistic_independence_bounds.weight_subadditivity_product (dual_pair_predicate_holds X 0).symm (dual_pair_predicate_holds X 1) (triple_relation_second_form h 0 0).symm
        (cross_relation_f_h_with_Zh h 0 1).symm (triple_relation_second_form X.reflexive_bounded_linear_combination_extremality 0 1).symm (triple_relation_second_form h 1 0) (cross_relation_f_h_with_Zh h 1 1)
        (cross_relation_f_h_with_Zh X.reflexive_bounded_linear_combination_extremality 1 0), Z.inner_product_zero_3, pairing_Zh0_Xh1_vanishes h.symm, pairing_Zf0_Xf1_vanishes h, hermitian_trace_form_symmetric (X.h 0),
        orthogonality_off_diagonal X.reflexive_bounded_linear_combination_extremality zero_ne_one]; simp)
  have hD : ∀ i, D.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (hQ i)
  have hD' : ∀ i, D.h i = Z.h i ⊞₂ X.f i := fun i => by
    show D.H (dual_eval_map p i) = _; rw [hH _ (basis_vector_is_finite_support i), inverse_of_pairing_basis, hQ']
  have k : ∀ z, valid_params_probabilistic_independence_bounds (Z.f 0) (Z.h 0) z → valid_params_probabilistic_independence_bounds (X.h 0) (X.f 0) z → D.pairwise_condition_abbreviation 0 z := fun z hz hx => by
    show step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (D.f 0) (D.h 0) z; rw [hD, hD']
    exact o.witness_equivalence_under_condition.2
      ((relation_pair_compatibility (dual_pair_predicate_holds X 0).symm Z.weight_inverse_exists (triple_relation_second_form h 0 0).symm (cross_relation_f_h_with_Zh h 0 0).symm).2 _ hx hz)
  refine ⟨D, ⟨k _ (triple_relation_second_form h.symm 0 0) (triple_relation_second_form X.reflexive_bounded_linear_combination_extremality 0 0).symm,
    k _ (cross_relation_f_h_with_Zh h.symm 0 0) (cross_relation_f_h_with_Zh X.reflexive_bounded_linear_combination_extremality 0 0).symm, k _ (triple_relation_second_form h.symm 0 1)
    (triple_relation_second_form X.reflexive_bounded_linear_combination_extremality 0 1).symm, k _ (cross_relation_f_h_with_Zh h.symm 0 1) (cross_relation_f_h_with_Zh X.reflexive_bounded_linear_combination_extremality 0 1).symm⟩, ?_, ?_⟩
  · rw [hD, op_commutativity (X.f 0), valid_params_probabilistic_independence_bounds.of_stab (dual_pair_predicate_holds X 0).symm (triple_relation_second_form h 0 0).symm]
  · rw [hD', op_commutativity (X.h 0), valid_params_probabilistic_independence_bounds.of_stab (dual_pair_predicate_holds X 0) (cross_relation_f_h_with_Zh h 0 0)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
