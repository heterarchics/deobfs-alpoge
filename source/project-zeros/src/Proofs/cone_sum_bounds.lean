module
public import Proofs.cone_integral_bounds
import Proofs.norm_midpoint_interpolation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (N : Finset (OnePoint (ZMod p)))

private theorem cone_sum_le_max (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) (u : M.F) :
    ∑ v ∈ N, inner_product_form (z v) u ≤ inner_product_form (fibonacci_map_zmod_p p N z s) u := by
  have h := sum_seminorm_le_seminorm_sum p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))
    (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) u
  rw [Finset.sum_map] at h
  simpa only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point, fibonacci_map_zmod_p] using h

private theorem cone_foldr_membership {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X} (cone_indep_bounds : convex_hull_like_set 𝒦)
    {x : X} (hx : x ∈ 𝒦) : ∀ l : List X, (∀ y ∈ l, y ∈ 𝒦) →
      l.foldr (· ⊞₂ ·) 0 ∈ 𝒦 ∧ inner_product_form x (l.foldr (· ⊞₂ ·) 0) = (l.map (inner_product_form x)).sum
  | [], _ => ⟨cone_indep_bounds.zero, by simp⟩
  | y :: l, hl => by
    have hy : y ∈ 𝒦 := hl y (by simp)
    obtain ⟨hm, he⟩ := cone_foldr_membership cone_indep_bounds hx l fun w hw => hl w (by simp [hw])
    refine ⟨cone_indep_bounds.box y hy _ hm, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [cone_indep_bounds.add y hy _ hm x hx, he]

private theorem norm_foldr_lower_bound {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (z : X) :
    ∀ l : List X, (l.map (inner_product_form z)).sum ≤ inner_product_form z (l.foldr (· ⊞₂ ·) 0)
  | [] => by simp
  | y :: l => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (add_le_add (le_refl _) (norm_foldr_lower_bound z l)).trans (additive_pairing z y _)

theorem cone_max_via_embedding (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    (cone_element_from_finset N z).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) = fibonacci_map_zmod_p p N z s := by
  rw [cone_element_from_finset, limit_component_identity]
  rfl

theorem cone_map_composition_cone_evaluation_decomposition (z : OnePoint (ZMod p) → M.F) :
    martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (cone_element_from_finset N z) :=
  limit_satisfies_property p _ _

theorem cone_sum_bound_via_projection (z : OnePoint (ZMod p) → M.F) (u : M.F) :
    ∑ w ∈ N, inner_product_form (z w) u ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) (cone_element_from_finset N z) := by
  have H := (cone_map_composition_cone_evaluation_decomposition N z).le (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) (by simp [martingale_type_via_monotone_linear_growth.martingale_integrable, martingale_type_via_monotone_linear_growth.principal_norm_zero])
  rw [martingale_type_via_monotone_linear_growth.energy_of_embedded, Finset.sum_map] at H
  simpa only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] using H

theorem cone_squared_plus_double_sum_bound (z r : OnePoint (ZMod p) → M.F) :
    norm_from_origin (cone_element_from_finset N z) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, inner_product_form (z w) (r v) ≤
      martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂
        r (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (cone_element_from_finset N z) := by
  have e := (cone_map_composition_cone_evaluation_decomposition N z).eq
  unfold martingale_type_via_monotone_linear_growth.divisibility_relation at e ⊢
  rw [Finset.sum_map] at e ⊢
  simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] at e ⊢
  have key : ∀ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z v) (cone_element_from_finset N z) + ∑ w ∈ N, inner_product_form (z w) (r v) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z v ⊞₂ r v) (cone_element_from_finset N z) := fun v _ =>
    (add_le_add (le_refl _) (cone_sum_bound_via_projection N z (r v))).trans (martingale_type_via_monotone_linear_growth.height_subadditivity_limit _ _ _ _)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib] at hs
  linarith

theorem cone_squared_plus_double_sum_bound_direct (z r : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N z s) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, inner_product_form (z w) (r v) ≤ inner_product_form (fibonacci_map_zmod_p p N z s) (fibonacci_map_zmod_p p N (fun v => z v ⊞₂ r v) s) := by
  have h1 := cone_squared_plus_double_sum_bound N z r
  have h2 : martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂
      r (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (cone_element_from_finset N z) ≤ inner_product_form (cone_element_from_finset N z) (cone_element_from_finset N fun v => z v ⊞₂ r v) :=
    (cone_map_composition_cone_evaluation_decomposition N fun v => z v ⊞₂ r v).le (cone_element_from_finset N z) (cone_map_composition_cone_evaluation_decomposition N z).fin
  have h3 := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (cone_element_from_finset N z) (cone_element_from_finset N fun v => z v ⊞₂ r v) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)
  rw [cone_max_via_embedding, cone_max_via_embedding] at h3
  have h4 : norm_from_origin (fibonacci_map_zmod_p p N z s) = norm_from_origin (cone_element_from_finset N z) := by rw [← cone_max_via_embedding N z s, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
  rw [h4]
  linarith

theorem cone_sum_distance_inequality (z z' : OnePoint (ZMod p) → M.F) :
    ∑ v ∈ N, ∑ w ∈ N, inner_product_form (z v) (z' w) ≤ inner_product_form (cone_element_from_finset N z) (cone_element_from_finset N z') := by
  haveI : Infinite (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :=
    Infinite.of_injective (fun x : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p => (x : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) OnePoint.coe_injective
  have existence_special_eigenvector : ∀ s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), ∑ v ∈ N, ∑ w ∈ N, inner_product_form (z v) (z' w) ≤
      inner_product_form ((cone_element_from_finset N z).support_pair s) ((cone_element_from_finset N z').support_pair s) := by
    intro s
    simp only [cone_element_from_finset, limit_component_identity]
    refine le_trans ?_ (sum_seminorm_le_seminorm_sum p _ _ s _)
    rw [Finset.sum_map]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
    have h := sum_seminorm_le_seminorm_sum p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => z' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) s (z v)
    rw [Finset.sum_map] at h
    simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] at h
    rw [Finset.sum_congr rfl fun w _ => inner_symm_normed_cone_structure (z v) (z' w), inner_symm_normed_cone_structure (z v)]
    exact h
  exact ge_of_tendsto (martingale_type_via_monotone_linear_growth.projection_tendsto _ _) (Filter.Eventually.of_forall existence_special_eigenvector)

private theorem cone_zero_valuation (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : (0 : linear_recurrence_and_polynomial_bounds p M).support_pair s = 0 := by
  simpa using martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice (0 : linear_recurrence_and_polynomial_bounds p M) s 0

private theorem cone_fold_valuation_eq {ι : Type} (t : Finset ι) (ξ : ι → linear_recurrence_and_polynomial_bounds p M) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) {𝒦 : Set M.F}
    (cone_indep_bounds : convex_hull_like_set 𝒦) (hK : ∀ i ∈ t, (ξ i).support_pair s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → inner_product_form ((ξ i).support_pair s) ((ξ j).support_pair s) ≤ inner_product_form (ξ i) (ξ j)) :
    ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ∈ t) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).support_pair s = (l.map fun i => (ξ i).support_pair s).foldr (· ⊞₂ ·) 0
  | [], _, _ => by simpa using cone_zero_valuation s
  | a :: l, hnd, hl => by
    have ha : a ∈ t := hl a (by simp)
    have hl' : ∀ i ∈ l, i ∈ t := fun i hi => hl i (by simp [hi])
    have ih := cone_fold_valuation_eq t ξ s cone_indep_bounds hK h l (List.nodup_cons.1 hnd).2 hl'
    have hna : a ∉ l := (List.nodup_cons.1 hnd).1
    simp only [List.map_cons, List.foldr_cons]
    rw [martingale_type_via_monotone_linear_growth.map_add_under_bound _ _ _ ?_, ih]
    rw [ih]
    have hmem : ∀ y ∈ l.map (fun i => (ξ i).support_pair s), y ∈ 𝒦 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hK i (hl' i hi)
    rw [(cone_foldr_membership cone_indep_bounds (hK a ha) _ hmem).2, List.map_map]
    refine le_trans ?_ (norm_foldr_lower_bound (ξ a) (l.map ξ))
    rw [List.map_map]
    refine List.sum_le_sum fun i hi => ?_
    exact h a ha i (hl' i hi) fun e => hna (by rw [e]; exact hi)

theorem cone_finset_sum_valuation_eq {ι : Type} (t : Finset ι) (ξ : ι → linear_recurrence_and_polynomial_bounds p M) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
    (homogeneous_lift_valuation_coefficient_matrix_encoding : ∃ 𝒦 : Set M.F, convex_hull_like_set 𝒦 ∧ ∀ i ∈ t, (ξ i).support_pair s ∈ 𝒦)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → inner_product_form ((ξ i).support_pair s) ((ξ j).support_pair s) ≤ inner_product_form (ξ i) (ξ j)) :
    (span_of_finset_pairwise t ξ).support_pair s = span_of_finset_pairwise t fun i => (ξ i).support_pair s := by
  obtain ⟨𝒦, cone_indep_bounds, hK⟩ := homogeneous_lift_valuation_coefficient_matrix_encoding
  exact cone_fold_valuation_eq t ξ s cone_indep_bounds hK h t.toList t.nodup_toList fun i hi => Finset.mem_toList.1 hi

private theorem cone_list_sum_integral_bound {ι : Type} (ξ : ι → linear_recurrence_and_polynomial_bounds p M) (N' : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (z : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → M.F) :
    ∀ l : List ι, (∀ i ∈ l, (ξ i).martingale_integrable) →
      ((l.map ξ).foldr (· ⊞₂ ·) 0).martingale_integrable ∧
        (l.map fun i => martingale_type_via_monotone_linear_growth.divisibility_relation N' z (ξ i)).sum ≤ martingale_type_via_monotone_linear_growth.divisibility_relation N' z ((l.map ξ).foldr (· ⊞₂ ·) 0)
  | [], _ => by
    have h0 : (martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (0 : M.F)).martingale_integrable := by simp [martingale_type_via_monotone_linear_growth.martingale_integrable, martingale_type_via_monotone_linear_growth.principal_norm_zero]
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
    (N' : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (z : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → M.F) :
    (span_of_finset_pairwise t ξ).martingale_integrable ∧ ∑ i ∈ t, martingale_type_via_monotone_linear_growth.divisibility_relation N' z (ξ i) ≤ martingale_type_via_monotone_linear_growth.divisibility_relation N' z (span_of_finset_pairwise t ξ) := by
  obtain ⟨hf, hd⟩ := cone_list_sum_integral_bound ξ N' z t.toList fun i hi => hfin i (Finset.mem_toList.1 hi)
  refine ⟨hf, ?_⟩
  rw [← Finset.sum_map_toList]
  exact hd

theorem cone_translation_of_average {z : OnePoint (ZMod p) → M.F} {V : M.F} (s : OnePoint (ZMod p))
    (hV : inner_product_form V (fibonacci_map_zmod_p p N z s) ≤ ∑ v ∈ N, inner_product_form V (z v)) :
    fibonacci_map_zmod_p p N (fun v => z v ⊞₂ V) s = fibonacci_map_zmod_p p N z s ⊞₂ (N.card : ℝ≥0) • V := by
  set k : ℝ≥0 := (N.card : ℝ≥0) with hk
  obtain ⟨N', d, V', hd, hbot⟩ := embedding_preserves_sum_unconditional (p := p) V
  have e1 := hbot N z s hV
  have u1 : norm_from_origin (fibonacci_map_zmod_p p N (fun v => z v ⊞₂ V) s) ≤ norm_from_origin (fibonacci_map_zmod_p p N (fun v => d.to_module_map (z v ⊞₂ V)) s) :=
    valuation_monotone_under_morphism p _ _ _ d _
  have h_filter_eq : ∀ v, d.to_module_map (z v ⊞₂ V) = d.to_module_map (z v) ⊞₂ (1 : ℝ≥0) • d.to_module_map V := fun v => by
    simpa using hd.distribution_additive_scaling (z v) 1
  have primrec_snd_unpair : fibonacci_map_zmod_p p N (fun v => d.to_module_map (z v ⊞₂ V)) s = fibonacci_map_zmod_p p N (fun v => d.to_module_map (z v)) s ⊞₂ k • d.to_module_map V := by
    simp only [h_filter_eq]
    have hk' := sum_add_smul_eq p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => d.to_module_map (z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)))
      (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) hd.top_relation (fun v _ => hd.transitive_via _) (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one] at hk'
    exact hk'
  have witt_vector_generator_root_height_bounds_3_2 : norm_from_origin (fibonacci_map_zmod_p p N (fun v => d.to_module_map (z v)) s ⊞₂ k • d.to_module_map V) = norm_from_origin (fibonacci_map_zmod_p p N z s ⊞₂ k • V) := by
    rw [← e1, ← hd.distribution_additive_scaling, d.determinant_preserves_norm]
  have bound_monotone_exponent : norm_from_origin (fibonacci_map_zmod_p p N (fun v => z v ⊞₂ V) s) ≤ norm_from_origin (fibonacci_map_zmod_p p N z s ⊞₂ k • V) := by
    rw [← witt_vector_generator_root_height_bounds_3_2, ← primrec_snd_unpair]
    exact u1
  have t1 := cone_squared_plus_double_sum_bound_direct N z (fun _ => V) s
  simp only [Finset.sum_const, nsmul_eq_mul] at t1
  have t2 := cone_sum_le_max N (fun v => z v ⊞₂ V) s V
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : ∀ v ∈ N, inner_product_form V (z v) + norm_from_origin V ^ 2 ≤ inner_product_form (z v ⊞₂ V) V := fun v _ => by
    rw [inner_symm_normed_cone_structure (z v ⊞₂ V), ← norm_sq_eq_sq_norm V]
    exact additive_pairing V (z v) V
  have symplectic_action_implies_matrix_en := Finset.sum_le_sum bound_on_bind_one_pow_lie_lattice_entry_bounds
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at symplectic_action_implies_matrix_en
  have hsq : norm_from_origin (fibonacci_map_zmod_p p N z s ⊞₂ k • V) ^ 2 =
      norm_from_origin (fibonacci_map_zmod_p p N z s) ^ 2 + (k : ℝ) ^ 2 * norm_from_origin V ^ 2 + 2 * (k * inner_product_form V (fibonacci_map_zmod_p p N z s)) := by
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure]
    ring
  have hsym : ∑ w ∈ N, inner_product_form (z w) V = ∑ w ∈ N, inner_product_form V (z w) := Finset.sum_congr rfl fun w _ => inner_symm_normed_cone_structure _ _
  have transition_matrix_existence : (0 : ℝ) ≤ k := k.2
  refine op_characterization bound_monotone_exponent ?_
  rw [hsq, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure (fibonacci_map_zmod_p p N (fun v => z v ⊞₂ V) s) (fibonacci_map_zmod_p p N z s)]
  rw [hsym] at t1
  have : (k : ℝ) = N.card := by simp [hk]
  rw [this] at hsq ⊢ transition_matrix_existence
  nlinarith [mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 2 * N.card),
    mul_le_mul_of_nonneg_left (symplectic_action_implies_matrix_en.trans t2) (by positivity : (0 : ℝ) ≤ N.card)]

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

theorem cone_independent_translation_average {Γ Δ : Type} {Z₁ : product_finite_type → Γ} {Z₂ : product_finite_type → Δ} (hi : Indep Z₁ Z₂) {x : W.M.F} (hx : is_nonpositive_on_special_set x)
    (hx₁ : stabilizer_of_coloring Z₁ x) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z₂ (y v)) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => x ⊞₂ y v) s = (N.card : ℝ≥0) • x ⊞₂ fibonacci_map_zmod_p p N y s := by
  have hfix : stabilizer_of_coloring Z₂ (fibonacci_map_zmod_p p N y s) := by
    refine norm_interpolation_bounds.interpolation_preserves_vanishing (fun v boolean_component_weight => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    simpa only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] using hy w hw
  have h0 : inner_product_form x (fibonacci_map_zmod_p p N y s) = 0 := inner_indep_families_zero hi hx hx₁ hfix
  have hV : inner_product_form x (fibonacci_map_zmod_p p N y s) ≤ ∑ v ∈ N, inner_product_form x (y v) := by
    rw [h0, Finset.sum_eq_zero fun v boolean_component_weight => inner_indep_families_zero hi hx hx₁ (hy v boolean_component_weight)]
  have e := cone_translation_of_average N s hV
  rw [op_commutativity] at e
  simpa only [op_commutativity x] using e

end additive_combinatorics_sieve.Cone
