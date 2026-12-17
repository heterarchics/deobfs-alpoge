module

public import Proofs.one_point_embedding_gl
public import Proofs.euler_factorial_one_point

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
namespace one_point_action_gl_transform
section valuation_linear_combination_transcendence
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem dist_additivity_error_bound (d : finite_strict_complete_distance.chain_transfer_class M N) (x y : M.F) :
    dist (d.to_module_map (x ⊞₂ y)) (d.to_module_map x ⊞₂ d.to_module_map y) ^ 2 ≤ 2 * (fin_sum_inclusion (d.to_module_map x) (d.to_module_map y) - fin_sum_inclusion x y) := by
  simp only [dist_sq_expansion_normed_cone_structure, finite_strict_complete_distance.chain_transfer_class.determinant_preserves_norm, norm_sq_expansion]
  linarith [additive_pairing (d.to_module_map (x ⊞₂ y)) (d.to_module_map x) (d.to_module_map y), d.determinant_increases_distance (x ⊞₂ y) x, d.determinant_increases_distance (x ⊞₂ y) y,
    additive_pairing x x y, additive_pairing y x y, norm_sq_eq_sq_norm x, norm_sq_eq_sq_norm y, hermitian_trace_form_symmetric x (x ⊞₂ y), hermitian_trace_form_symmetric y (x ⊞₂ y),
    hermitian_trace_form_symmetric x y]
variable (c : pair_with_step_bound M) {x x' : M.F} (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' x) (hx' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' x')
  (y : M.F)
include hx
theorem inner_product_monotone_under_map : fin_sum_inclusion y x ≤ fin_sum_inclusion (c.map_gen_x.to_module_map y) x := by
  simpa only [projection_fixes_agreement_point c hx] using c.map_gen_x.determinant_increases_distance y x
include hx'
theorem distance_decrease_under_map : codimension_irreducible_component_dimension_3 x x' (c.map_gen_x.to_module_map y) ≤ codimension_irreducible_component_dimension_3 x x' y := by
  unfold codimension_irreducible_component_dimension_3; linarith [inner_product_monotone_under_map c hx y, inner_product_monotone_under_map c hx' y]
omit hx in
theorem triangle_inequality_with_map (weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : fin_sum_inclusion (c.map_gen_x.to_module_map y) x ≤ fin_sum_inclusion y x + codimension_irreducible_component_dimension_3 x x' y := by
  unfold codimension_irreducible_component_dimension_3; linarith [inner_product_monotone_under_map c hx' y, antipodal_inner_product_nonpos weight_inverse_exists (c.map_gen_x.to_module_map y)]
end valuation_linear_combination_transcendence
structure good_configuration_one_point_action_gl_transform (X : full_equivalence_data a) (c : pair_with_step_bound M) : Prop where
  inv : ∀ g, a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z = c.z ∧ a.to_module_map (reindex_hom_x p nat_succ_embedding g) c.z' = c.z'
  transitive_via : ∀ i ≤ 1, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.f i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.h i)
namespace good_configuration_one_point_action_gl_transform
variable {X : full_equivalence_data a} {c : pair_with_step_bound M} (h : good_configuration_one_point_action_gl_transform X c) {η : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem map_commutes_with_reindex_action (g : eventually_basis_fixing_subgroup p) (y : M.F) :
    a.to_module_map (reindex_hom_x p nat_succ_embedding g) (c.map_gen_x.to_module_map y) = c.map_gen_x.to_module_map (a.to_module_map (reindex_hom_x p nat_succ_embedding g) y) :=
  projection_commutes_with_morphism c (a.hom _) (a.theta_log_map _ Unit) c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem holds_for_f_and_h (i : ℕ) (hi : i ≤ 2) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.f i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (X.h i) := by
  interval_cases i
  · exact h.transitive_via 0 (by norm_num)
  · exact h.transitive_via 1 le_rfl
  have hz := h.inv (swap_as_eventually_basis_fixing_element p 0 1)
  rw [restriction_transvection, nat_succ_embedding_apply, nat_succ_embedding_apply] at hz
  have k := h.transitive_via 1 le_rfl
  rw [← Equiv.swap_apply_left 1 2, ← swap_action_on_X_f, ← swap_action_on_h, ← hz.1, ← hz.2]
  exact ⟨(preserves_relation_matroid_filtration_valuation_3 _ _).2 k.1, (preserves_relation_matroid_filtration_valuation_3 _ _).2 k.2⟩
theorem phi_from_scaled (i : ℕ) (hi : i ≤ 2) : codimension_irreducible_component_dimension_3 (X.f i) (X.h i) (c.map_gen_x.to_module_map Φ.H₀) ≤ η :=
  (distance_decrease_under_map c (h.holds_for_f_and_h i hi).1 (h.holds_for_f_and_h i hi).2 Φ.H₀).trans (Φ.phi_from_scaled i hi)
theorem abs_sum_minus_norm_sq_bound :
    |fin_sum_inclusion (c.map_gen_x.to_module_map Φ.H₀) (X.f 0) + fin_sum_inclusion (c.map_gen_x.to_module_map Φ.H₀) (X.f 1) - (p + 1) * p_adic_norm_formula (X.f 0) ^ 2| ≤
      3 * η := by
  have kappa_injective := h.transitive_via 0 (by norm_num)
  have matrix_right_inverse := h.transitive_via 1 le_rfl
  have one_le_I_one : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f 1) (X.h 1) := by
    rw [← Equiv.swap_apply_left 0 1, ← swap_action_on_X_f, ← swap_action_on_h]
    exact (map_preserves_relation_matroid_filtration_valuation _ _).2 X.weight_inverse_exists
  have := abs_le.1 Φ.h_bound_13; rw [abs_le]
  constructor <;> linarith [inner_product_monotone_under_map c kappa_injective.1 Φ.H₀, inner_product_monotone_under_map c matrix_right_inverse.1 Φ.H₀,
    triangle_inequality_with_map c kappa_injective.2 Φ.H₀ X.weight_inverse_exists, triangle_inequality_with_map c matrix_right_inverse.2 Φ.H₀ one_le_I_one, Φ.phi_from_scaled 0 (by norm_num),
    Φ.phi_from_scaled 1 (by norm_num), (abs_nonneg _).trans Φ.h_bound_13]
omit h in
theorem distance_and_norm_bound_for_H (s) :
    codimension_irreducible_component_dimension_3 (X.f 0) (X.h 0) (Φ.H (one_point_to_finsupp s)) ≤ η ∧ p_adic_norm_formula (Φ.H (one_point_to_finsupp s)) ≤ p_adic_norm_formula X.compose_with_map + η := by
  obtain ⟨g, hg⟩ := galois_element_at_one_point s
  rw [← hg, ← Φ.module_map_eq g _ (basis_ne_zero_x 0)]
  have e : ∀ u w, fin_sum_inclusion (a.to_module_map (reindex_hom_x p nat_succ_embedding g) u) (a.to_module_map (reindex_hom_x p nat_succ_embedding g) w) = fin_sum_inclusion u w :=
    fun u w => preserves_inner_product _ _ u w
  have n : p_adic_norm_formula (a.to_module_map (reindex_hom_x p nat_succ_embedding g) Φ.H₀) = p_adic_norm_formula Φ.H₀ := isometry_preserves_norm_probabilistic_independence_bounds_4 _ _ _
  refine ⟨?_, n ▸ by linarith [(abs_le.1 Φ.norm).2]⟩
  conv_lhs => rw [← embedding_fixes_X_f_zero X g, ← embedding_fixes_X_h_zero X g]
  simpa only [codimension_irreducible_component_dimension_3, e] using Φ.phi_from_scaled 0 (by norm_num)
theorem dist_bound_under_translation_proximity_variance_distance_bounds {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.map_gen_x.to_module_map (Φ.H (one_point_to_finsupp s) ⊞₂ t • X.h 0)) (c.map_gen_x.to_module_map (Φ.H (one_point_to_finsupp s)) ⊞₂ t • X.h 0) ≤
      √(2 * η) := by
  have kappa_injective := h.transitive_via 0 (by norm_num)
  have key := dist_additivity_error_bound c.map_gen_x (Φ.H (one_point_to_finsupp s)) (t • X.h 0)
  rw [finite_strict_complete_distance.chain_transfer_class.equivariant_map_smul, projection_fixes_agreement_point c kappa_injective.2, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure] at key
  have up := triangle_inequality_with_map c kappa_injective.1 (Φ.H (one_point_to_finsupp s)) ((op_commutativity _ _).trans X.weight_inverse_exists)
  have hd := (distance_and_norm_bound_for_H Φ s).1
  unfold codimension_irreducible_component_dimension_3 at up hd
  have m := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ 1 from ht)
    (sub_nonneg.2 (inner_product_monotone_under_map c kappa_injective.2 (Φ.H (one_point_to_finsupp s))))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
variable [IsAlgClosed K]
theorem lift_additivity_formula (hM : M.lift_sum_formula = 1) : (p ^ 2 + p + 1) * (X.scaled_length - p * p_adic_norm_formula (X.f 0) ^ 2) ≤
    norm_at_infty (fun s => c.map_gen_x.to_module_map (Φ.H (one_point_to_finsupp s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (p_adic_norm_formula X.compose_with_map + η + p_adic_norm_formula (X.f 0)))) := by
  have hP := Φ.lift_additivity_formula
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have box_monotonicity : ∀ u v : M.F, p_adic_norm_formula (u ⊞₂ v) ≤ p_adic_norm_formula u + p_adic_norm_formula v := fun u v => by
    simpa only [p_adic_norm_formula, op_zero_right] using shift_preserves_distance_orthogonal_shift_algebra u v 0 0
  have nb : ∀ s, p_adic_norm_formula (Φ.H (one_point_to_finsupp s)) + p_adic_norm_formula (t • X.h 0) ≤ p_adic_norm_formula X.compose_with_map + η + p_adic_norm_formula (X.f 0) :=
    fun s => by
    rw [norm_smul_nnreal, (antipodal_properties X.weight_inverse_exists).1]
    nlinarith [(distance_and_norm_bound_for_H Φ s).2, norm_nonneg_normed_cone_structure_3 (X.f 0), (show (t : ℝ) ≤ 1 from ht)]
  set F := fun s => Φ.H (one_point_to_finsupp s) ⊞₂ t • X.h 0
  set G := fun s => c.map_gen_x.to_module_map (Φ.H (one_point_to_finsupp s)) ⊞₂ t • X.h 0
  have hA := (height_monotone_under_map_probabilistic_independence_bounds hM c.map_gen_x F).trans ((norm_le_sum_dist _ G).trans
    (add_le_add le_rfl ((Finset.sum_le_sum fun s _ => dist_bound_under_translation_proximity_variance_distance_bounds h Φ ht s).trans
      (one_point_zmod_sum_const _).le)))
  have hAC := (le_sum_x F).trans ((Finset.sum_le_sum fun s _ => (box_monotonicity _ _).trans (nb s)).trans
    (one_point_zmod_sum_const _).le)
  have hBC := (le_sum_x G).trans ((Finset.sum_le_sum fun s _ => (box_monotonicity _ _).trans
    (by rw [finite_strict_complete_distance.chain_transfer_class.determinant_preserves_norm]; exact nb s)).trans (one_point_zmod_sum_const _).le)
  have h_poly_coeff_nonneg : 0 ≤ norm_at_infty F := norm_nonneg_normed_cone_structure_3 _
  have hB0 : 0 ≤ norm_at_infty G := norm_nonneg_normed_cone_structure_3 _
  have hδ : 0 ≤ ((p : ℝ) + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hA (add_nonneg h_poly_coeff_nonneg hB0), mul_le_mul_of_nonneg_left hAC hδ,
    mul_le_mul_of_nonneg_left hBC hδ]
end good_configuration_one_point_action_gl_transform
theorem monotone_map_preserves_distance (c : pair_with_step_bound M) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) {n n' : N.F}
    (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hk : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x)) (y : M.F) :
    fin_sum_inclusion (finite_strict_complete_distance.lift_filter_from_submodule φ hφ y) n ≤ fin_sum_inclusion (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (c.map_gen_x.to_module_map y)) n := by
  obtain ⟨c', hz, hz'⟩ := pair_transport_exists c φ hφ
  rw [projection_commutes_with_morphism c φ hφ c' hz hz' y]
  exact inner_product_monotone_under_map c' (relation_symmetric_exchange c'.weight_inverse_exists hn (by rw [hz]; exact hk c.z)
    (by rw [hz']; exact hk c.z')).1 _
theorem continuous_vanishing_at_zero {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε := by
  have : Tendsto E (𝓝 0) (𝓝 0) := by simpa [h0] using hE.tendsto 0
  exact nhdsWithin_le_nhds (this.eventually (eventually_le_nhds hε))
end one_point_action_gl_transform
end entropy_decomposition_determinant.probabilistic_independence_bounds
