module
public import Proofs.cone_defect_estimates
import Proofs.norm_midpoint_interpolation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (N : Finset (OnePoint (ZMod p)))

private theorem cone_sum_le_max (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) (u : M.F) :
    ∑ v ∈ N, fin_sum_inclusion (z v) u ≤ fin_sum_inclusion (fibonacci_map_zmod_p p N z s) u := by
  have h := sum_seminorm_le_seminorm_sum p (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v => z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v))
    (proportional_entries_from (K := positive_valuation_set p) p s) u
  rw [Finset.sum_map] at h
  simpa only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point, fibonacci_map_zmod_p] using h

private theorem cone_foldr_membership {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X} (cone_indep_bounds : convex_hull_like_set 𝒦)
    {x : X} (hx : x ∈ 𝒦) : ∀ l : List X, (∀ y ∈ l, y ∈ 𝒦) →
      l.foldr (· ⊞₂ ·) 0 ∈ 𝒦 ∧ fin_sum_inclusion x (l.foldr (· ⊞₂ ·) 0) = (l.map (fin_sum_inclusion x)).sum
  | [], _ => ⟨cone_indep_bounds.zero, by simp⟩
  | y :: l, hl => by
    have hy : y ∈ 𝒦 := hl y (by simp)
    obtain ⟨hm, he⟩ := cone_foldr_membership cone_indep_bounds hx l fun w hw => hl w (by simp [hw])
    refine ⟨cone_indep_bounds.box y hy _ hm, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [cone_indep_bounds.add y hy _ hm x hx, he]

private theorem norm_foldr_lower_bound {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (z : X) :
    ∀ l : List X, (l.map (fin_sum_inclusion z)).sum ≤ fin_sum_inclusion z (l.foldr (· ⊞₂ ·) 0)
  | [] => by simp
  | y :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (add_le_add (le_refl _) (norm_foldr_lower_bound z l)).trans (additive_pairing z y _)

theorem cone_max_via_embedding (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    (cone_element_from_finset N z).box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p s) = fibonacci_map_zmod_p p N z s := by
  rw [cone_element_from_finset, limit_component_identity]
  rfl

theorem cone_map_composition_cone_evaluation_decomposition (z : OnePoint (ZMod p) → M.F) :
    martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v => z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (cone_element_from_finset N z) :=
  limit_satisfies_property p _ _

theorem cone_sum_bound_via_projection (z : OnePoint (ZMod p) → M.F) (u : M.F) :
    ∑ w ∈ N, fin_sum_inclusion (z w) u ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ u) (cone_element_from_finset N z) := by
  have H := (cone_map_composition_cone_evaluation_decomposition N z).le (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ u) (by simp [martingale_type_via_monotone_linear_growth.martingale_integrable, martingale_type_via_monotone_linear_growth.principal_norm_zero])
  rw [martingale_type_via_monotone_linear_growth.energy_of_embedded, Finset.sum_map] at H
  simpa only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] using H

theorem cone_squared_plus_double_sum_bound (z r : OnePoint (ZMod p) → M.F) :
    p_adic_norm_formula (cone_element_from_finset N z) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, fin_sum_inclusion (z w) (r v) ≤
      martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v => z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂
        r (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (cone_element_from_finset N z) := by
  have e := (cone_map_composition_cone_evaluation_decomposition N z).eq
  unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration at e ⊢
  rw [Finset.sum_map] at e ⊢
  simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] at e ⊢
  have key : ∀ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (z v) (cone_element_from_finset N z) + ∑ w ∈ N, fin_sum_inclusion (z w) (r v) ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (z v ⊞₂ r v) (cone_element_from_finset N z) := fun v _ =>
    (add_le_add (le_refl _) (cone_sum_bound_via_projection N z (r v))).trans (martingale_type_via_monotone_linear_growth.height_subadditivity_limit _ _ _ _)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib] at hs
  linarith

theorem cone_squared_plus_double_sum_bound_direct (z r : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (fibonacci_map_zmod_p p N z s) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, fin_sum_inclusion (z w) (r v) ≤ fin_sum_inclusion (fibonacci_map_zmod_p p N z s) (fibonacci_map_zmod_p p N (fun v => z v ⊞₂ r v) s) := by
  have h1 := cone_squared_plus_double_sum_bound N z r
  have h2 : martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v => z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v) ⊞₂
      r (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) (cone_element_from_finset N z) ≤ fin_sum_inclusion (cone_element_from_finset N z) (cone_element_from_finset N fun v => z v ⊞₂ r v) :=
    (cone_map_composition_cone_evaluation_decomposition N fun v => z v ⊞₂ r v).le (cone_element_from_finset N z) (cone_map_composition_cone_evaluation_decomposition N z).fin
  have h3 := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (cone_element_from_finset N z) (cone_element_from_finset N fun v => z v ⊞₂ r v) (proportional_entries_from (K := positive_valuation_set p) p s)
  rw [cone_max_via_embedding, cone_max_via_embedding] at h3
  have h4 : p_adic_norm_formula (fibonacci_map_zmod_p p N z s) = p_adic_norm_formula (cone_element_from_finset N z) := by rw [← cone_max_via_embedding N z s, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
  rw [h4]
  linarith

theorem cone_sum_distance_inequality (z z' : OnePoint (ZMod p) → M.F) :
    ∑ v ∈ N, ∑ w ∈ N, fin_sum_inclusion (z v) (z' w) ≤ fin_sum_inclusion (cone_element_from_finset N z) (cone_element_from_finset N z') := by
  haveI : Infinite (OnePoint (positive_valuation_set p)) :=
    Infinite.of_injective (fun x : positive_valuation_set p => (x : OnePoint (positive_valuation_set p))) OnePoint.coe_injective
  have existence_special_eigenvector : ∀ s : OnePoint (positive_valuation_set p), ∑ v ∈ N, ∑ w ∈ N, fin_sum_inclusion (z v) (z' w) ≤
      fin_sum_inclusion ((cone_element_from_finset N z).box_sum_over_finite_set s) ((cone_element_from_finset N z').box_sum_over_finite_set s) := by
    intro s
    simp only [cone_element_from_finset, limit_component_identity]
    refine le_trans ?_ (sum_seminorm_le_seminorm_sum p _ _ s _)
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
    have h := sum_seminorm_le_seminorm_sum p (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v => z' (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) s (z v)
    rw [Finset.sum_map] at h
    simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] at h
    rw [Finset.sum_congr rfl fun w _ => hermitian_trace_form_symmetric (z v) (z' w), hermitian_trace_form_symmetric (z v)]
    exact h
  exact ge_of_tendsto (martingale_type_via_monotone_linear_growth.projection_tendsto _ _) (Filter.Eventually.of_forall existence_special_eigenvector)

private theorem zero_vectors_hom_zero (s : OnePoint (positive_valuation_set p)) : (0 : linear_recurrence_and_polynomial_bounds p M).box_sum_over_finite_set s = 0 := by
  simpa using martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice (0 : linear_recurrence_and_polynomial_bounds p M) s 0

private theorem cone_fold_valuation_eq {ι : Type} (t : Finset ι) (ξ : ι → linear_recurrence_and_polynomial_bounds p M) (s : OnePoint (positive_valuation_set p)) {𝒦 : Set M.F}
    (cone_indep_bounds : convex_hull_like_set 𝒦) (hK : ∀ i ∈ t, (ξ i).box_sum_over_finite_set s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → fin_sum_inclusion ((ξ i).box_sum_over_finite_set s) ((ξ j).box_sum_over_finite_set s) ≤ fin_sum_inclusion (ξ i) (ξ j)) :
    ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ t) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).box_sum_over_finite_set s = (l.map fun i => (ξ i).box_sum_over_finite_set s).foldr (· ⊞₂ ·) 0
  | [], _, _ => by simpa using zero_vectors_hom_zero s
  | a :: l, hnd, hl => by
    have ha : a ∈ t := hl a (by simp)
    have hl' : ∀ i ∈ l, i ∈ t := fun i hi => hl i (by simp [hi])
    have ih := cone_fold_valuation_eq t ξ s cone_indep_bounds hK h l (List.nodup_cons.1 hnd).2 hl'
    have hna : a ∉ l := (List.nodup_cons.1 hnd).1
    simp only [List.map_cons, List.foldr_cons]
    rw [martingale_type_via_monotone_linear_growth.map_add_under_bound _ _ _ ?_, ih]
    rw [ih]
    have hmem : ∀ y ∈ l.map (fun i => (ξ i).box_sum_over_finite_set s), y ∈ 𝒦 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hK i (hl' i hi)
    rw [(cone_foldr_membership cone_indep_bounds (hK a ha) _ hmem).2, List.map_map]
    refine le_trans ?_ (norm_foldr_lower_bound (ξ a) (l.map ξ))
    rw [List.map_map]
    refine List.sum_le_sum fun i hi => ?_
    exact h a ha i (hl' i hi) fun e => hna (by rw [e]; exact hi)

theorem cone_finset_sum_valuation_eq {ι : Type} (t : Finset ι) (ξ : ι → linear_recurrence_and_polynomial_bounds p M) (s : OnePoint (positive_valuation_set p))
    (homogeneous_lift_valuation_coefficient_matrix_encoding : ∃ 𝒦 : Set M.F, convex_hull_like_set 𝒦 ∧ ∀ i ∈ t, (ξ i).box_sum_over_finite_set s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → fin_sum_inclusion ((ξ i).box_sum_over_finite_set s) ((ξ j).box_sum_over_finite_set s) ≤ fin_sum_inclusion (ξ i) (ξ j)) :
    (span_of_finset_pairwise t ξ).box_sum_over_finite_set s = span_of_finset_pairwise t fun i => (ξ i).box_sum_over_finite_set s := by
  obtain ⟨𝒦, cone_indep_bounds, hK⟩ := homogeneous_lift_valuation_coefficient_matrix_encoding
  exact cone_fold_valuation_eq t ξ s cone_indep_bounds hK h t.toList t.nodup_toList fun i hi => Finset.mem_toList.1 hi

private theorem cone_list_sum_integral_bound {ι : Type} (ξ : ι → linear_recurrence_and_polynomial_bounds p M) (N' : Finset (OnePoint (positive_valuation_set p))) (z : OnePoint (positive_valuation_set p) → M.F) :
    ∀ l : List ι, (∀ i ∈ l, (ξ i).martingale_integrable) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).martingale_integrable ∧
        (l.map fun i => martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N' z (ξ i)).sum ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N' z ((l.map ξ).foldr (· ⊞₂ ·) 0)
  | [], _ => by
    have h0 : (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) (0 : M.F)).martingale_integrable := by simp [martingale_type_via_monotone_linear_growth.martingale_integrable, martingale_type_via_monotone_linear_growth.principal_norm_zero]
    have hf : (0 : linear_recurrence_and_polynomial_bounds p M).martingale_integrable := by simpa using martingale_type_via_monotone_linear_growth.martingale_integrable.smul h0 0
    refine ⟨hf, ?_⟩
    have hd := martingale_type_via_monotone_linear_growth.energy_smul N' z 0 (0 : linear_recurrence_and_polynomial_bounds p M)
    simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, NNReal.coe_zero, zero_mul] at hd
    simp only [List.map_nil, List.foldr_nil, List.sum_nil]
    exact le_of_eq hd.symm
  | a :: l, hl => by
    obtain ⟨hf, hd⟩ := cone_list_sum_integral_bound ξ N' z l fun i hi => hl i (by simp [hi])
    have ha : (ξ a).martingale_integrable := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨martingale_type_via_monotone_linear_growth.martingale_integrable.box ha hf, (add_le_add (le_refl _) hd).trans (martingale_type_via_monotone_linear_growth.superadditive N' z ha hf)⟩

theorem cone_finset_sum_integral_bound {ι : Type} (t : Finset ι) (ξ : ι → linear_recurrence_and_polynomial_bounds p M) (hfin : ∀ i ∈ t, (ξ i).martingale_integrable)
    (N' : Finset (OnePoint (positive_valuation_set p))) (z : OnePoint (positive_valuation_set p) → M.F) :
    (span_of_finset_pairwise t ξ).martingale_integrable ∧ ∑ i ∈ t, martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N' z (ξ i) ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N' z (span_of_finset_pairwise t ξ) := by
  obtain ⟨hf, hd⟩ := cone_list_sum_integral_bound ξ N' z t.toList fun i hi => hfin i (Finset.mem_toList.1 hi)
  refine ⟨hf, ?_⟩
  rw [← Finset.sum_map_toList]
  exact hd

theorem cone_translation_of_average {z : OnePoint (ZMod p) → M.F} {V : M.F} (s : OnePoint (ZMod p))
    (hV : fin_sum_inclusion V (fibonacci_map_zmod_p p N z s) ≤ ∑ v ∈ N, fin_sum_inclusion V (z v)) :
    fibonacci_map_zmod_p p N (fun v => z v ⊞₂ V) s = fibonacci_map_zmod_p p N z s ⊞₂ (N.card : ℝ≥0) • V := by
  set k : ℝ≥0 := (N.card : ℝ≥0) with hk
  obtain ⟨N', d, V', hd, hbot⟩ := embedding_preserves_sum_unconditional (p := p) V
  have e1 := hbot N z s hV
  have u1 : p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => z v ⊞₂ V) s) ≤ p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => d.to_module_map (z v ⊞₂ V)) s) :=
    valuation_monotone_under_morphism p _ _ _ d _
  have h_filter_eq : ∀ v, d.to_module_map (z v ⊞₂ V) = d.to_module_map (z v) ⊞₂ (1 : ℝ≥0) • d.to_module_map V := fun v => by
    simpa using hd.distribution_additive_scaling (z v) 1
  have double_submodule_via_product : fibonacci_map_zmod_p p N (fun v => d.to_module_map (z v ⊞₂ V)) s = fibonacci_map_zmod_p p N (fun v => d.to_module_map (z v)) s ⊞₂ k • d.to_module_map V := by
    simp only [h_filter_eq]
    have hk' := sum_add_smul_eq p (N.map (proportional_entries_from (K := positive_valuation_set p) p)) (fun v => d.to_module_map (z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)))
      (proportional_entries_from (K := positive_valuation_set p) p s) hd.weight_inverse_exists (fun v _ => hd.transitive_via _) (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one] at hk'
    exact hk'
  have triple_product_of_t_minus_one_is_zero : p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => d.to_module_map (z v)) s ⊞₂ k • d.to_module_map V) = p_adic_norm_formula (fibonacci_map_zmod_p p N z s ⊞₂ k • V) := by
    rw [← e1, ← hd.distribution_additive_scaling, d.determinant_preserves_norm]
  have bound_monotone_exponent : p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => z v ⊞₂ V) s) ≤ p_adic_norm_formula (fibonacci_map_zmod_p p N z s ⊞₂ k • V) := by
    rw [← triple_product_of_t_minus_one_is_zero, ← double_submodule_via_product]
    exact u1
  have t1 := cone_squared_plus_double_sum_bound_direct N z (fun _ => V) s
  simp only [Finset.sum_const, nsmul_eq_mul] at t1
  have t2 := cone_sum_le_max N (fun v => z v ⊞₂ V) s V
  have sum_bounded_by_next_growth : ∀ v ∈ N, fin_sum_inclusion V (z v) + p_adic_norm_formula V ^ 2 ≤ fin_sum_inclusion (z v ⊞₂ V) V := fun v _ => by
    rw [hermitian_trace_form_symmetric (z v ⊞₂ V), ← norm_sq_eq_sq_norm V]
    exact additive_pairing V (z v) V
  have opaque_implication_3 := Finset.sum_le_sum sum_bounded_by_next_growth
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at opaque_implication_3
  have hsq : p_adic_norm_formula (fibonacci_map_zmod_p p N z s ⊞₂ k • V) ^ 2 =
      p_adic_norm_formula (fibonacci_map_zmod_p p N z s) ^ 2 + (k : ℝ) ^ 2 * p_adic_norm_formula V ^ 2 + 2 * (k * fin_sum_inclusion V (fibonacci_map_zmod_p p N z s)) := by
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric]
    ring
  have hsym : ∑ w ∈ N, fin_sum_inclusion (z w) V = ∑ w ∈ N, fin_sum_inclusion V (z w) := Finset.sum_congr rfl fun w _ => hermitian_trace_form_symmetric _ _
  have transition_matrix_existence : (0 : ℝ) ≤ k := k.2
  refine op_characterization bound_monotone_exponent ?_
  rw [hsq, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric (fibonacci_map_zmod_p p N (fun v => z v ⊞₂ V) s) (fibonacci_map_zmod_p p N z s)]
  rw [hsym] at t1
  have : (k : ℝ) = N.card := by simp [hk]
  rw [this] at hsq ⊢ transition_matrix_existence
  nlinarith [mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * N.card),
    mul_le_mul_of_nonneg_left (opaque_implication_3.trans t2) (by positivity : (0 : ℝ) ≤ N.card)]

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem cone_independent_translation_average {Γ Δ : Type} {Z₁ : saturation_set → Γ} {Z₂ : saturation_set → Δ} (hi : Indep Z₁ Z₂) {x : W.M.F} (hx : is_nonpositive_on_special_set x)
    (hx₁ : stabilizer_of_coloring Z₁ x) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z₂ (y v)) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => x ⊞₂ y v) s = (N.card : ℝ≥0) • x ⊞₂ fibonacci_map_zmod_p p N y s := by
  have hfix : stabilizer_of_coloring Z₂ (fibonacci_map_zmod_p p N y s) := by
    refine norm_interpolation_bounds.interpolation_preserves_vanishing (fun v boolean_component_weight => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    simpa only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] using hy w hw
  have h0 : fin_sum_inclusion x (fibonacci_map_zmod_p p N y s) = 0 := inner_indep_families_zero hi hx hx₁ hfix
  have hV : fin_sum_inclusion x (fibonacci_map_zmod_p p N y s) ≤ ∑ v ∈ N, fin_sum_inclusion x (y v) := by
    rw [h0, Finset.sum_eq_zero fun v boolean_component_weight => inner_indep_families_zero hi hx hx₁ (hy v boolean_component_weight)]
  have e := cone_translation_of_average N s hV
  rw [op_commutativity] at e
  simpa only [op_commutativity x] using e

end additive_combinatorics_sieve.Cone
