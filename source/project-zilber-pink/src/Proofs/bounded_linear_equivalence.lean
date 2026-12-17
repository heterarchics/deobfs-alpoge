module
public import Proofs.equivariant_map_equivalence
import Proofs.equivariant_dual_pair
import Proofs.row_update_invariants
import Proofs.step_function_integration_2
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space duality_and_group_action
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : finite_strict_complete_distance.{0} K}
variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} {c : group_action_on_matroid (eventually_basis_fixing_subgroup p) P}
structure good_pair_structure_probabilistic_independence_bounds (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (F : finsupp_zmod_p p → M.F) (H : complex_structure_matrix p → M.F) : Prop where
  module_map_equiv : ∀ (g : eventually_basis_fixing_subgroup p) d, d ≠ 0 → a.to_module_map g (F d) = F (g.1 d)
  module_map_eq : ∀ (g : eventually_basis_fixing_subgroup p) φ, is_nonzero_vanishing_eventually p φ → a.to_module_map g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  f_map_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  h_map_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).step_mean = 0
  weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (F (e p 0)) (H (dual_eval_map p 0))
  inner_product_zero : fin_sum_inclusion (F (e p 0)) (F (e p 1)) = 0
  inner_product_zero_3 : fin_sum_inclusion (F (e p 0)) (H (dual_eval_map p 1)) = 0
  orthogonality_eq : fin_sum_inclusion (H (dual_eval_map p 0)) (H (dual_eval_map p 1)) = 0
  f_add_indep_swap : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  h_entropy_sum_eq : H (dual_eval_map p 0 + dual_eval_map p 1) ⊞₂ H (dual_eval_map p 1) = H (dual_eval_map p 0) ⊞₂ H (dual_eval_map p 1)
def good_pair_structure_probabilistic_independence_bounds.dense_embedding_construction_dense_module_evaluation_3 {F H} (h : good_pair_structure_probabilistic_independence_bounds a F H) : full_equivalence_data a := { h with F := F, H := H }
def equivariant_matroid_morphism.good_matrix_predicate (d : equivariant_matroid_morphism a b) (X : full_equivalence_data a) : Prop := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (X.f 0)) (d.to_module_map (X.h 0))
def equivariant_matroid_morphism.perm_preserves_agreement_sets (d : equivariant_matroid_morphism a b) (X : full_equivalence_data a) (Y : full_equivalence_data b) : Prop :=
  Y.f 0 = d.to_module_map (X.f 0) ∧ Y.h 0 = d.to_module_map (X.h 0)
namespace full_equivalence_data
variable {X Y Z : full_equivalence_data a}
private theorem eq_of_F_H_eq (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X; cases Y; simp only [full_equivalence_data.mk.injEq]; exact ⟨funext hF, funext hH⟩
theorem smul_bounded_linear_combination_extremality_5 (t : ℝ≥0) (X : full_equivalence_data a) : good_pair_structure_probabilistic_independence_bounds a (fun d => t • X.F d) fun φ => t • X.H φ
    where
  module_map_equiv g d hd := by rw [equivariant_map_smul, X.module_map_equiv g d hd]
  module_map_eq g φ hφ := by rw [equivariant_map_smul, X.module_map_eq g φ hφ]
  f_map_smul c d hc := by rw [X.f_map_smul c d hc]
  h_map_smul c φ hc := by rw [X.h_map_smul c φ hc]
  mean := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, X.mean, mul_zero]
  weight_inverse_exists := X.weight_inverse_exists.smul t
  inner_product_zero := by rw [bracket_group_invariant, X.inner_product_zero, mul_zero]
  inner_product_zero_3 := by rw [bracket_group_invariant, X.inner_product_zero_3, mul_zero]
  orthogonality_eq := by rw [bracket_group_invariant, X.orthogonality_eq, mul_zero]
  f_add_indep_swap := by rw [← box_equivariant, ← box_equivariant, X.f_add_indep_swap]
  h_entropy_sum_eq := by rw [← box_equivariant, ← box_equivariant, X.h_entropy_sum_eq]
def smul (t : ℝ≥0) (X : full_equivalence_data a) : full_equivalence_data a := (smul_bounded_linear_combination_extremality_5 t X).dense_embedding_construction_dense_module_evaluation_3
instance : SMul ℝ≥0 (full_equivalence_data a) := ⟨smul⟩
@[simp] theorem smul_F_component (t : ℝ≥0) (X : full_equivalence_data a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem smul_H_component (t : ℝ≥0) (X : full_equivalence_data a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem add_bounded_linear_combination_extremality (h : all_four_evals_vanish X Y) : good_pair_structure_probabilistic_independence_bounds a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H
    φ where
  module_map_equiv g d hd := by rw [equivariant_map_additive, X.module_map_equiv g d hd, Y.module_map_equiv g d hd]
  module_map_eq g φ hφ := by rw [equivariant_map_additive, X.module_map_eq g φ hφ, Y.module_map_eq g φ hφ]
  f_map_smul c d hc := by rw [X.f_map_smul c d hc, Y.f_map_smul c d hc]
  h_map_smul c φ hc := by rw [X.h_map_smul c φ hc, Y.h_map_smul c φ hc]
  mean := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, X.mean, Y.mean, add_zero]
  weight_inverse_exists := Y.weight_inverse_exists.box X.weight_inverse_exists h.1 h.2.1
  inner_product_zero := orthogonality_preserved_under_addition X.weight_inverse_exists Y.weight_inverse_exists h.1 (triple_relation_first_form X.reflexive_bounded_linear_combination_extremality 0 1) (triple_relation_first_form h.symm 0 1)
    (triple_relation_first_form h 0 1) (triple_relation_first_form Y.reflexive_bounded_linear_combination_extremality 0 1) X.inner_product_zero (dual_pair_f_f_orthogonal h zero_ne_one) (dual_pair_f_f_orthogonal h.symm
        zero_ne_one) Y.inner_product_zero
  inner_product_zero_3 := orthogonality_preserved_under_addition X.weight_inverse_exists Y.weight_inverse_exists h.1 (dual_pair_Y_predicate_of_X_h X.reflexive_bounded_linear_combination_extremality 0 1) (dual_pair_Y_predicate_of_X_h h.symm 0 1)
    (dual_pair_Y_predicate_of_X_h h 0 1) (dual_pair_Y_predicate_of_X_h Y.reflexive_bounded_linear_combination_extremality 0 1) X.inner_product_zero_3 (dual_pair_cross_f_h_orthogonal h zero_ne_one) (dual_pair_cross_f_h_orthogonal h.symm
        zero_ne_one) Y.inner_product_zero_3
  orthogonality_eq := orthogonality_preserved_under_addition X.weight_inverse_exists.symm Y.weight_inverse_exists.symm h.2.1.symm (dual_pair_Y_predicate_of_X_h X.reflexive_bounded_linear_combination_extremality 0 1).symm
    (dual_pair_Y_predicate_of_X_h h.symm 0 1).symm (dual_pair_Y_predicate_of_X_h h 0 1).symm (dual_pair_Y_predicate_of_X_h Y.reflexive_bounded_linear_combination_extremality 0 1).symm X.orthogonality_eq
    (dual_pair_h_h_orthogonal h zero_ne_one) (dual_pair_h_h_orthogonal h.symm zero_ne_one) Y.orthogonality_eq
  f_add_indep_swap := by
    rw [dual_pair_F_rearrangement h (basis_vector_is_finite_support 0) (u := e p 0 + e p 1) (by simp) (basis_ne_zero_x 1) (by simp),
        X.f_add_indep_swap,
      Y.f_add_indep_swap, ← dual_pair_F_rearrangement h (basis_vector_is_finite_support 0) (eval_at_eigenvalue_nonzero 0) (basis_ne_zero_x 1) (by simp)]
  h_entropy_sum_eq := by
    rw [dual_pair_H_rearrangement h sum_of_two_basis_elements_satisfies_property (u := e p 0) (by simp) (basis_vector_is_finite_support 1) (by simp),
        X.h_entropy_sum_eq,
      Y.h_entropy_sum_eq, ← dual_pair_H_rearrangement h (basis_vector_is_finite_support 0) (eval_at_eigenvalue_nonzero 0) (basis_vector_is_finite_support 1) (by simp)]
def box (X Y : full_equivalence_data a) (h : all_four_evals_vanish X Y) : full_equivalence_data a := (add_bounded_linear_combination_extremality h).dense_embedding_construction_dense_module_evaluation_3
@[simp] theorem box_F_eq (h : all_four_evals_vanish X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem box_H_eq (h : all_four_evals_vanish X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def structured_height_bound (X Y Z : full_equivalence_data a) : Prop := all_four_evals_vanish X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : full_equivalence_data a) : Prop := ∃ Y, structured_height_bound X Y Z
theorem box_is_box_of (h : all_four_evals_vanish X Y) : structured_height_bound X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem comp_reindex (X : full_equivalence_data a) :
    good_pair_structure_probabilistic_independence_bounds (a.comp (delta_i p)) (fun d => X.H (finsupp_to_character d))
      fun φ => open Classical in if is_nonzero_vanishing_eventually p φ then X.F (choose_preimage_of_linear_map φ) else 0 where
  module_map_equiv g d hd := by
    rw [group_action_on_matroid.comp_coe_x, X.module_map_eq _ _ (nonzero_finsupp_gives_nontrivial_character hd)]; exact congrArg X.H (explicit_lift_action_on_reduction g d)
  module_map_eq g φ hφ := by
    rw [if_pos hφ, if_pos (hφ.twist_by_subgroup_element g), group_action_on_matroid.comp_coe_x, X.module_map_equiv _ _ (nontrivial_character_preimage_nonzero hφ), galois_action_compat_phi g hφ]
  f_map_smul c d hc := by rw [finsupp_to_character_smul, X.h_map_smul c _ hc]
  h_map_smul c φ hc := by
    by_cases hφ : is_nonzero_vanishing_eventually p φ
    · rw [if_pos (hφ.smul hc), if_pos hφ, scalar_mult_commutes_with_map hc hφ, X.f_map_smul c _ hc]
    · rw [if_neg (mt (scalar_mult_invariance hc).1 hφ), if_neg hφ]
  mean := by rw [finsupp_to_character_of_basis]; exact X.H_phi_vanishes (basis_vector_is_finite_support 0)
  weight_inverse_exists := by rw [finsupp_to_character_of_basis, if_pos (basis_vector_is_finite_support 0), inverse_of_pairing_basis]; exact X.weight_inverse_exists.symm
  inner_product_zero := by rw [finsupp_to_character_of_basis, finsupp_to_character_of_basis]; exact X.orthogonality_eq
  inner_product_zero_3 := by rw [finsupp_to_character_of_basis, if_pos (basis_vector_is_finite_support 1), inverse_of_pairing_basis,
      hermitian_trace_form_symmetric];  exact dual_pair_cross_f_h_orthogonal X.reflexive_bounded_linear_combination_extremality one_ne_zero
  orthogonality_eq := by rw [if_pos (basis_vector_is_finite_support 0), if_pos (basis_vector_is_finite_support 1), inverse_of_pairing_basis,
      inverse_of_pairing_basis];  exact X.inner_product_zero
  f_add_indep_swap := by rw [linear_map_sum_decomposition, finsupp_to_character_of_basis, finsupp_to_character_of_basis]; exact X.h_entropy_sum_eq
  h_entropy_sum_eq := by
    rw [if_pos sum_of_two_basis_elements_satisfies_property, if_pos (basis_vector_is_finite_support 1), if_pos (basis_vector_is_finite_support 0),
        inverse_map_sum_identity, inverse_of_pairing_basis,
      inverse_of_pairing_basis]
    exact X.f_add_indep_swap
def dual_rep (X : full_equivalence_data a) : full_equivalence_data (a.comp (delta_i p)) := (comp_reindex X).dense_embedding_construction_dense_module_evaluation_3
theorem swap_F_eq (X : full_equivalence_data a) (d) : X.dual_rep.F d = X.H (finsupp_to_character d) := rfl
theorem H_eq_F (X : full_equivalence_data a) {φ} (h : is_nonzero_vanishing_eventually p φ) : X.dual_rep.H φ = X.F (choose_preimage_of_linear_map φ) := if_pos h
private theorem h_component_vanishes_when_not_le_p (X : full_equivalence_data a) {φ} (h : ¬is_nonzero_vanishing_eventually p φ) : X.dual_rep.H φ = 0 := if_neg h
@[simp] theorem f_eq_h_of_f (X : full_equivalence_data a) (i) : X.dual_rep.f i = X.h i := congrArg X.H (finsupp_to_character_of_basis i)
@[simp] theorem h_eq_f_of_h (X : full_equivalence_data a) (i) : X.dual_rep.h i = X.f i :=
  (H_eq_F X (basis_vector_is_finite_support i)).trans (congrArg X.F (inverse_of_pairing_basis i))
theorem reindex_preserves_relation (X : full_equivalence_data a) (ι : ℕ ↪ ℕ) :
    good_pair_structure_probabilistic_independence_bounds (a.comp (reindex_hom_x p ι)) (fun d => X.F (lmap_domain_finsupp ι d)) fun φ => X.H (comap_domain_linear ι φ) := by
  obtain ⟨g, boolean_component_weight, hφ⟩ := exists_valid_set_orthogonality (p := p) ι
  exact
  { module_map_equiv := fun g d hd => by
      rw [group_action_on_matroid.comp_coe_x, X.module_map_equiv _ _ ((map_ne_zero_iff _ (shift_embedding_injective ι)).2 hd), reindex_hom_intertwines_embed]
    module_map_eq := fun g φ hφ => by rw [group_action_on_matroid.comp_coe_x,
                  X.module_map_eq _ _ (hφ.comap_domain_linear ι)]; exact congrArg X.H (restriction_action_commute ι g φ)
    f_map_smul := fun c d hc => by rw [map_smul, X.f_map_smul c _ hc]
    h_map_smul := fun c φ hc => by rw [map_commutes_with_smul_duality_and_group_action, X.h_map_smul c _ hc]
    mean := by rw [embed_shift_commutes]; exact X.F_d_vanishes (basis_ne_zero_x _)
    weight_inverse_exists := by rw [embed_shift_commutes, shift_embedding_commute]; exact dual_pair_predicate_holds X _
    inner_product_zero := by rw [embed_shift_commutes, embed_shift_commutes]; exact dual_pair_f_f_orthogonal X.reflexive_bounded_linear_combination_extremality (ι.injective.ne zero_ne_one)
    inner_product_zero_3 := by rw [embed_shift_commutes, shift_embedding_commute]; exact dual_pair_cross_f_h_orthogonal X.reflexive_bounded_linear_combination_extremality (ι.injective.ne zero_ne_one)
    orthogonality_eq := by rw [shift_embedding_commute, shift_embedding_commute]; exact dual_pair_h_h_orthogonal X.reflexive_bounded_linear_combination_extremality (ι.injective.ne zero_ne_one)
    f_add_indep_swap := by
      rw [← boolean_component_weight _ (by simp), ← boolean_component_weight (e p 1) (by simp), ← boolean_component_weight (e p 0) (by simp),
          ← X.module_map_equiv g _ eval_sum_nonzero,
        ← X.module_map_equiv g _ (basis_ne_zero_x 1), ← X.module_map_equiv g _ (basis_ne_zero_x 0), ← equivariant_map_additive, ← equivariant_map_additive, X.f_add_indep_swap]
    h_entropy_sum_eq := by
      rw [← hφ _ (by simp), ← hφ (dual_eval_map p 1) (by simp), ← hφ (dual_eval_map p 0) (by simp),
        ← X.module_map_eq g _ sum_of_two_basis_elements_satisfies_property, ← X.module_map_eq g _ (basis_vector_is_finite_support 1),
            ← X.module_map_eq g _ (basis_vector_is_finite_support 0), ← equivariant_map_additive,
        ← equivariant_map_additive, X.h_entropy_sum_eq] }
def lift_zmod_equidistribution_approximation (X : full_equivalence_data a) (ι : ℕ ↪ ℕ) : full_equivalence_data (a.comp (reindex_hom_x p ι)) := (reindex_preserves_relation X ι).dense_embedding_construction_dense_module_evaluation_3
@[simp] theorem reindex_f_eq (X : full_equivalence_data a) (ι i) : (X.lift_zmod_equidistribution_approximation ι).f i = X.f (ι i) := congrArg X.F (embed_shift_commutes ι i)
@[simp] theorem reindex_h_commutes (X : full_equivalence_data a) (ι i) : (X.lift_zmod_equidistribution_approximation ι).h i = X.h (ι i)
    := congrArg X.H (shift_embedding_commute ι i)
theorem div_preserves_relation (d : equivariant_matroid_morphism a b) (h : d.good_matrix_predicate X) :
    good_pair_structure_probabilistic_independence_bounds b (fun v => d.to_module_map (X.F v)) fun φ => d.to_module_map (X.H φ) := by
  have k := fun {z} (hz : X.pairwise_condition_abbreviation 0 z) => relation_triple_preserved_under_embedding d.tochain_transfer_class h hz
  exact
  { module_map_equiv := fun g v boolean_component_weight => by rw [← d.morphism_equivariance, X.module_map_equiv g v boolean_component_weight]
    module_map_eq := fun g φ hφ => by rw    [← d.morphism_equivariance, X.module_map_eq g φ hφ]
    f_map_smul := fun c v hc => by       rw [X.f_map_smul c v hc]
    h_map_smul := fun c φ hc => by       rw [X.h_map_smul c φ hc]
    mean := (inverse_isometry_preserves_probabilistic_independence_bounds_2 d.tochain_transfer_class      _).trans X.mean
    weight_inverse_exists := h
    inner_product_zero := (hermitian_trace_form_symmetric _ _).trans    ((k (triple_relation_first_form X.reflexive_bounded_linear_combination_extremality 0 1)).2.1.trans ((hermitian_trace_form_symmetric _ _).trans
        X.inner_product_zero))
    inner_product_zero_3 := (hermitian_trace_form_symmetric _ _).trans    ((k (dual_pair_Y_predicate_of_X_h X.reflexive_bounded_linear_combination_extremality 0 1)).2.1.trans ((hermitian_trace_form_symmetric _ _).trans
        X.inner_product_zero_3))
    orthogonality_eq := (hermitian_trace_form_symmetric _ _).trans    ((k (dual_pair_Y_predicate_of_X_h X.reflexive_bounded_linear_combination_extremality 0 1)).2.2.trans ((hermitian_trace_form_symmetric _ _).trans
        X.orthogonality_eq))
    f_add_indep_swap := by
      rw [op_commutativity, ← d_map_additive_on_span          d h (basis_vector_is_finite_support 0) (v := e p 0 + e p 1) (by simp)
        (X.reflexive_bounded_linear_combination_extremality.equiv_relation_F_H_pairing            (basis_vector_is_finite_support 0) (by simp) (basis_ne_zero_x 1) (.inl (by simp))),
            op_commutativity (d.to_module_map _),
        ← d_map_additive_on_span d h (basis_vector_is_finite_support        0) (eval_at_eigenvalue_nonzero 0) (triple_relation_first_form X.reflexive_bounded_linear_combination_extremality 0 1),
            op_commutativity _ (X.F _),
        X.f_add_indep_swap, op_commutativity]
    h_entropy_sum_eq := by
      rw [op_commutativity, ← degree_add_hom_eq_add_degree          d h sum_of_two_basis_elements_satisfies_property (v := e p 0) (by simp)
        (X.reflexive_bounded_linear_combination_extremality.equiv_relation_H_H_pairing            sum_of_two_basis_elements_satisfies_property (by simp) (basis_vector_is_finite_support 1) (.inl (by simp))),
        op_commutativity (d.to_module_map _),
            ← degree_add_hom_eq_add_degree d h             (basis_vector_is_finite_support 0) (eval_at_eigenvalue_nonzero 0) (dual_pair_Y_predicate_of_X_h X.reflexive_bounded_linear_combination_extremality 0 1),
        op_commutativity _ (X.H _), X.h_entropy_sum_eq, op_commutativity] }
def map (X : full_equivalence_data a) (d : equivariant_matroid_morphism a b) (h : d.good_matrix_predicate X) : full_equivalence_data b := (div_preserves_relation d h).dense_embedding_construction_dense_module_evaluation_3
theorem embedding_divides (i : equivariant_morphism_structure a b) (X : full_equivalence_data a) : i.map_gen_x.good_matrix_predicate X :=
  (map_preserves_relation_matroid_filtration_valuation i.hom (i.theta_log_map Unit)).2 X.weight_inverse_exists
def map_isometry_bounded_linear_combination_extremality_2 (X : full_equivalence_data a) (i : equivariant_morphism_structure a b) : full_equivalence_data b := X.map i.map_gen_x (embedding_divides i X)
@[simp] theorem map_isometry_F (X : full_equivalence_data a) (i : equivariant_morphism_structure a b) (v) : (X.map_isometry_bounded_linear_combination_extremality_2 i).F v = i.to_module_map (X.F v) := rfl
@[simp] theorem map_isometry_H (X : full_equivalence_data a) (i : equivariant_morphism_structure a b) (φ) : (X.map_isometry_bounded_linear_combination_extremality_2 i).H φ = i.to_module_map (X.H φ) := rfl
theorem map_is_related_to_image_under_distance_map (d : equivariant_matroid_morphism a b) (h : d.good_matrix_predicate X) : d.perm_preserves_agreement_sets X (X.map d h) := ⟨rfl, rfl⟩
theorem isometry_map_preserves_relation (i : equivariant_morphism_structure a b) (X : full_equivalence_data a) : i.map_gen_x.perm_preserves_agreement_sets X (X.map_isometry_bounded_linear_combination_extremality_2 i) := ⟨rfl, rfl⟩
theorem map_isometry_smul (i : equivariant_morphism_structure a b) (t : ℝ≥0) (X : full_equivalence_data a) : (t • X).map_isometry_bounded_linear_combination_extremality_2 i = t • X.map_isometry_bounded_linear_combination_extremality_2 i :=
  eq_of_F_H_eq (fun _ => map_preserves_smul i.hom (i.theta_log_map Unit) t _) fun _ => map_preserves_smul i.hom (i.theta_log_map Unit) t _
theorem reindex_commutes_2 (i : equivariant_morphism_structure a b) (X : full_equivalence_data a) : X.dual_rep.map_isometry_bounded_linear_combination_extremality_2 (i.lift_zmod_equidistribution_approximation (delta_i p)) = (X.map_isometry_bounded_linear_combination_extremality_2 i).dual_rep
    := by
  refine eq_of_F_H_eq (fun _ => rfl) fun φ => ?_
  by_cases hφ : is_nonzero_vanishing_eventually p φ
  · rw [map_isometry_H, H_eq_F _ hφ, H_eq_F _ hφ, map_isometry_F]; rfl
  · rw [map_isometry_H, h_component_vanishes_when_not_le_p _ hφ, h_component_vanishes_when_not_le_p _ hφ]; exact map_preserves_zero_matroid_filtration_valuation _ _
theorem smul_commutes (t : ℝ≥0) (X : full_equivalence_data a) : (t • X).dual_rep = t • X.dual_rep := by
  refine eq_of_F_H_eq (fun _ => rfl) fun φ => ?_
  by_cases hφ : is_nonzero_vanishing_eventually p φ
  · rw [smul_H_component, H_eq_F _ hφ, H_eq_F _ hφ]; rfl
  · rw [smul_H_component, h_component_vanishes_when_not_le_p _ hφ, h_component_vanishes_when_not_le_p _ hφ, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
theorem smul_reindex_commutes (t : ℝ≥0) (X : full_equivalence_data a) (ι) : (t • X).lift_zmod_equidistribution_approximation ι = t • X.lift_zmod_equidistribution_approximation ι := rfl
theorem all_four_evals_vanish.smul (h : all_four_evals_vanish X Y) (s t : ℝ≥0) : all_four_evals_vanish (s • X) (t • Y) :=
  have k := fun {z} (hz : Y.pairwise_condition_abbreviation 0 z) => Y.weight_inverse_exists.mirror_smul_pair (Y.weight_inverse_exists.mirror_smul_x hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem structured_height_bound.box_eqv (h : structured_height_bound X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem structured_height_bound.box_f_component (h : structured_height_bound X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.box_eqv.F (basis_ne_zero_x i)
private theorem structured_height_bound.sub_h_component (h : structured_height_bound X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i
    := h.box_eqv.H (basis_vector_is_finite_support i)
private theorem structured_height_bound.sub_f_h_decomposition (h : structured_height_bound X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f
    i :=
  ⟨by rw [h.box_f_component, op_commutativity (X.f i), (dual_pair_predicate_holds X i).between_add_n_identity (triple_relation_first_form h.1.symm i i)],
    by rw [h.sub_h_component, op_commutativity (X.h i), (dual_pair_predicate_holds X i).symm.between_add_n_identity (dual_pair_Y_predicate_of_X_h h.1.symm i i).symm]⟩
theorem structured_height_bound.sub_right_in {W} (h : structured_height_bound X Y Z) (hX : all_four_evals_vanish X W) (hY : all_four_evals_vanish Y W) : all_four_evals_vanish Z W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.box_f_component]; exact W.weight_inverse_exists.between_add_closed hX.1 hY.1
  · rw [h.sub_h_component]; exact W.weight_inverse_exists.between_add_closed hX.2.1 hY.2.1
  · rw [h.box_f_component]; exact W.weight_inverse_exists.between_add_closed hX.2.2.1 hY.2.2.1
  · rw [h.sub_h_component]; exact W.weight_inverse_exists.between_add_closed hX.2.2.2 hY.2.2.2
theorem structured_height_bound.sub_left_in {W} (h : structured_height_bound X Y Z) (hX : all_four_evals_vanish X W) (one_point_weighted_sum_probabilistic_independence_bounds : all_four_evals_vanish Z W) : all_four_evals_vanish Y W
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(h.sub_f_h_decomposition 0).1]; exact W.weight_inverse_exists.between_add_closed one_point_weighted_sum_probabilistic_independence_bounds.1 hX.2.1
  · rw [(h.sub_f_h_decomposition 0).2]; exact W.weight_inverse_exists.between_add_closed one_point_weighted_sum_probabilistic_independence_bounds.2.1 hX.1
  · rw [(h.sub_f_h_decomposition 1).1]; exact W.weight_inverse_exists.between_add_closed one_point_weighted_sum_probabilistic_independence_bounds.2.2.1 hX.2.2.2
  · rw [(h.sub_f_h_decomposition 1).2]; exact W.weight_inverse_exists.between_add_closed one_point_weighted_sum_probabilistic_independence_bounds.2.2.2 hX.2.2.1
theorem structured_height_bound.symm (h : structured_height_bound X Y Z) : structured_height_bound Y X Z := ⟨h.1.symm, by rw [h.2.1, op_commutativity],
    by rw [h.2.2, op_commutativity]⟩
theorem structured_height_bound.F (h : structured_height_bound X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.box_eqv.F hd
theorem structured_height_bound.H (h : structured_height_bound X Y Z) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.box_eqv.H hφ
theorem structured_height_bound.half_sum_def (h : structured_height_bound X Y Z) (s) : Z.half_sum_def s = X.half_sum_def s ⊞₂ Y.half_sum_def s := by
  rw [full_equivalence_data.half_sum_def, full_equivalence_data.half_sum_def, full_equivalence_data.half_sum_def, h.F (one_point_embedding_nonzero s), h.H (one_point_pairing_finite_support s),
    dual_pair_F_H_rearrangement h.1 (one_point_embedding_nonzero s) (one_point_pairing_finite_support s) (bilinear_form_vanishes_iff_eq_public.2 rfl), box_equivariant]
theorem structured_height_bound.f_zero_distance {W} (h : structured_height_bound X Y Z) (hX : all_four_evals_vanish X W) (hY : all_four_evals_vanish Y W) :
    f_zero_distance Z W = f_zero_distance X W + f_zero_distance Y W := by
  show fin_sum_inclusion (Z.f 0) (W.f 0) = fin_sum_inclusion (X.f 0) (W.f 0) + fin_sum_inclusion (Y.f 0) (W.f 0)
  rw [h.2.1, hermitian_trace_form_symmetric, W.weight_inverse_exists.bilinear_addition_formula hX.1 hY.1, hermitian_trace_form_symmetric, hermitian_trace_form_symmetric (W.f 0)]
theorem structured_height_bound.weight_dot_eq_quadratic (h : structured_height_bound X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0
    := h.sub_f_h_decomposition 0
theorem structured_height_bound.smul (h : structured_height_bound X Y Z) (t : ℝ≥0) : structured_height_bound (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, by show t • Z.f 0 = _; rw [h.2.1, box_equivariant]; rfl,
    by show t • Z.h 0 = _; rw [h.2.2, box_equivariant]; rfl⟩
theorem triangle_smul_additivity (X : full_equivalence_data a) (s t : ℝ≥0) : structured_height_bound (s • X) (t • X) ((s + t) • X) :=
  ⟨X.reflexive_bounded_linear_combination_extremality.smul s t, (op_smul_add s t _).symm, (op_smul_add s t _).symm⟩
theorem smul_measure_commute (t : ℝ≥0) (X : full_equivalence_data a) (s) : (t • X).half_sum_def s = t • X.half_sum_def s := by
  unfold full_equivalence_data.half_sum_def
  rw [smul_F_component, smul_H_component, ← box_equivariant, _root_.smul_smul, _root_.smul_smul, mul_comm]
theorem smul_smul_assoc_bounded_linear_combination_extremality_3 (s t : ℝ≥0) (X : full_equivalence_data a) : s • t • X = (s * t) • X :=
  eq_of_F_H_eq (fun _ => _root_.smul_smul _ _ _) fun _ => _root_.smul_smul _ _ _
theorem one_smul_eq_bounded_linear_combination_extremality_3 (X : full_equivalence_data a) : (1 : ℝ≥0) • X = X :=
  eq_of_F_H_eq (fun _ => _root_.one_smul _ _) fun _ => _root_.one_smul _ _
theorem Le.sub_right_in (h : Le X Y) : all_four_evals_vanish X Y :=
  h.elim fun _ hW => (hW.sub_right_in X.reflexive_bounded_linear_combination_extremality hW.1.symm).symm
theorem Le.identity_2 (X : full_equivalence_data a) : Le X X := by
  have := triangle_smul_additivity X 1 0
  rw [add_zero, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] at this
  exact ⟨_, this⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : all_four_evals_vanish X Z) : Le X Z := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  have hBX : all_four_evals_vanish B X := hB.sub_left_in (hA.sub_right_in X.reflexive_bounded_linear_combination_extremality hA.1.symm) hc.symm
  have hAB : all_four_evals_vanish A B := hA.sub_left_in hBX.symm hB.1
  refine ⟨A.box B hAB, ((box_is_box_of hAB).sub_right_in hA.1.symm hBX).symm, ?_, ?_⟩
  · show Z.f 0 = X.f 0 ⊞₂ (A.f 0 ⊞₂ B.f 0)
    rw [hB.2.1, hA.2.1, B.weight_inverse_exists.smooth_add_assoc hBX.symm.1 hAB.1]
  · show Z.h 0 = X.h 0 ⊞₂ (A.h 0 ⊞₂ B.h 0)
    rw [hB.2.2, hA.2.2, B.weight_inverse_exists.symm.smooth_add_assoc hBX.symm.2.1.symm hAB.2.1.symm]
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) :=
  h.elim fun W hW => ⟨t • W, hW.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hW => ⟨hW.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, hW.2.1, hX.1], by rw [← hY.2, hW.2.2,
    hX.2]⟩
theorem smul_le_mono (X : full_equivalence_data a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) := by
  have := triangle_smul_additivity X s (t - s)
  rw [add_tsub_cancel_of_le h] at this
  exact ⟨_, this⟩
theorem all_four_evals_vanish.dual_rep (h : all_four_evals_vanish X Y) : all_four_evals_vanish X.dual_rep Y.dual_rep := by
  rw [all_four_evals_vanish, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation]
  simp only [f_eq_h_of_f, h_eq_f_of_h]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem all_four_evals_vanish.lift_zmod_equidistribution_approximation (h : all_four_evals_vanish X Y) (ι) : all_four_evals_vanish (X.lift_zmod_equidistribution_approximation ι) (Y.lift_zmod_equidistribution_approximation ι) := by
  rw [all_four_evals_vanish, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation]
  simp only [reindex_f_eq, reindex_h_commutes]
  exact ⟨triple_relation_first_form h _ _, dual_pair_Y_predicate_of_X_h h _ _, triple_relation_first_form h _ _, dual_pair_Y_predicate_of_X_h h _ _⟩
theorem Le.dual_rep (h : Le X Y) : Le X.dual_rep Y.dual_rep :=
  h.elim fun W hW => ⟨W.dual_rep, hW.1.dual_rep, by rw [f_eq_h_of_f, f_eq_h_of_f, f_eq_h_of_f]; exact hW.2.2,
    by rw [h_eq_f_of_h, h_eq_f_of_h, h_eq_f_of_h]; exact hW.2.1⟩
private theorem equiv_under_bounded_linear_combination_extremality (i : equivariant_morphism_structure a b) : all_four_evals_vanish (X.map_isometry_bounded_linear_combination_extremality_2 i) (Y.map_isometry_bounded_linear_combination_extremality_2 i) ↔ all_four_evals_vanish X Y := by
  simp only [all_four_evals_vanish, pairwise_condition_abbreviation, f, h, map_isometry_F, map_isometry_H, equivariant_morphism_structure.to_module_map, preserves_relation_matroid_filtration_valuation_3]
theorem Le.map_isometry_bounded_linear_combination_extremality_2 (h : Le X Y) (i : equivariant_morphism_structure a b) : Le (X.map_isometry_bounded_linear_combination_extremality_2 i) (Y.map_isometry_bounded_linear_combination_extremality_2 i) := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W.map_isometry_bounded_linear_combination_extremality_2 i, (equiv_under_bounded_linear_combination_extremality i).2 hW.1,
      by show i.to_module_map (Y.f 0) = i.to_module_map (X.f 0) ⊞₂ i.to_module_map (W.f 0); rw [hW.2.1]; exact map_preserves_addition_matroid_filtration_valuation _ _ _ _,
    by show i.to_module_map (Y.h 0) = i.to_module_map (X.h 0) ⊞₂ i.to_module_map (W.h 0); rw [hW.2.2]; exact map_preserves_addition_matroid_filtration_valuation _ _ _ _⟩
theorem equiv_iff_alt (i : equivariant_morphism_structure a b) : all_four_evals_vanish (X.map_isometry_bounded_linear_combination_extremality_2 i) (Y.map_isometry_bounded_linear_combination_extremality_2 i) ↔ all_four_evals_vanish X Y := equiv_under_bounded_linear_combination_extremality i
theorem commute_bounded_linear_combination_extremality_3 (i : equivariant_morphism_structure a b) (X : full_equivalence_data a) (s) : (X.map_isometry_bounded_linear_combination_extremality_2 i).half_sum_def s = i.to_module_map (X.half_sum_def s) := by
  unfold full_equivalence_data.half_sum_def
  simp only [map_isometry_F, map_isometry_H, equivariant_morphism_structure.to_module_map, map_preserves_smul, map_preserves_addition_matroid_filtration_valuation]
private def gl2_neg_one : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])
private theorem proportional_to_via_gl2_bounded_linear_combination_extremality_2 (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ finsupp_to_character (one_point_to_finsupp s) = c • one_point_embedding (gl2_neg_one (p := p) • s) := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
    rw [OnePoint.smul_infty_eq_ite]
    simp [gl2_neg_one, Matrix.GeneralLinearGroup.mkOfDetNeZero, one_point_to_finsupp, one_point_embedding, finsupp_to_character_of_basis]
  | coe t =>
    by_cases ht : t = 0
    · subst ht
      refine ⟨1, one_ne_zero, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp [gl2_neg_one, Matrix.GeneralLinearGroup.mkOfDetNeZero, one_point_to_finsupp, one_point_embedding, finsupp_to_character_of_basis]
    · refine ⟨-t, neg_ne_zero.2 ht, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp only [gl2_neg_one, Matrix.GeneralLinearGroup.mkOfDetNeZero, one_point_to_finsupp, one_point_embedding]
      simp [ht, finsupp_to_character_preserves_addition, finsupp_to_character_smul, finsupp_to_character_of_basis, smul_sub, _root_.smul_smul, div_eq_mul_inv]
private theorem gl2_neg_one_squared_is_identity (s : OnePoint (ZMod p)) : gl2_neg_one (p := p) • gl2_neg_one (p := p) • s = s
    := by
  rw [_root_.smul_smul]
  induction s using OnePoint.rec <;>
    simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, gl2_neg_one,
        Matrix.GeneralLinearGroup.mkOfDetNeZero]
private theorem proportional_to_via_gl2_bounded_linear_combination_extremality_3 (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ choose_preimage_of_linear_map (one_point_embedding s) = c • one_point_to_finsupp (gl2_neg_one (p := p) • s) := by
  obtain ⟨c, hc, h⟩ := proportional_to_via_gl2_bounded_linear_combination_extremality_2 (gl2_neg_one (p := p) • s)
  rw [gl2_neg_one_squared_is_identity] at h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [← choose_preimage_involutive_on_nonzero (one_point_embedding_nonzero (gl2_neg_one • s)), h, scalar_mult_commutes_with_map hc (one_point_pairing_finite_support s),
      inv_smul_smul₀ hc]
theorem exists_GL2_element_commutes_with : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (X : full_equivalence_data a) s, X.dual_rep.half_sum_def s = X.half_sum_def (γ • s) := by
  refine ⟨gl2_neg_one, fun X s => ?_⟩
  obtain ⟨c, hc, hF⟩ := proportional_to_via_gl2_bounded_linear_combination_extremality_2 (p := p) s
  obtain ⟨c', hc', hH⟩ := proportional_to_via_gl2_bounded_linear_combination_extremality_3 (p := p) s
  unfold full_equivalence_data.half_sum_def
  rw [swap_F_eq, H_eq_F X (one_point_pairing_finite_support s), hF, hH, X.h_map_smul c _ hc, X.f_map_smul c' _ hc', op_commutativity]
private theorem limit_preserves_bounded_linear_combination_extremality (X : ℕ → full_equivalence_data a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0)
    atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    good_pair_structure_probabilistic_independence_bounds a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X
        n).H φ := by
  have q_parameter := fun {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) =>
    tendsto_nhds_limUnder ⟨_, (exists_limit_F_v_of_limit_f_zero hx boolean_component_weight).choose_spec.1⟩
  have quadruple_a_plus_eight_b_plus_five := fun {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) =>
    tendsto_nhds_limUnder ⟨_, (exists_limit_H_phi_of_limit_h_zero hx' hφ).choose_spec.1⟩
  exact
  { module_map_equiv := fun g d hd => tendsto_nhds_unique (((group_action_continuous_duality_and_group_action a g).tendsto _).comp (q_parameter hd))
      ((q_parameter (by simpa using hd)).congr fun n => ((X n).module_map_equiv g d hd).symm)
    module_map_eq := fun g φ hφ => tendsto_nhds_unique (((group_action_continuous_duality_and_group_action a g).tendsto _).comp (quadruple_a_plus_eight_b_plus_five hφ))
      ((quadruple_a_plus_eight_b_plus_five (hφ.twist_by_subgroup_element g)).congr fun n => ((X n).module_map_eq g φ hφ).symm)
    f_map_smul := fun c d hc => congrArg (limUnder atTop) (funext fun n => (X n).f_map_smul c d hc)
    h_map_smul := fun c φ hc => congrArg (limUnder atTop) (funext fun n => (X n).h_map_smul c φ hc)
    mean := by
      rw [← step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm]
      exact binary_op_zero_preserved_under_limits_duality_and_group_action_3 tendsto_const_nhds (q_parameter (basis_ne_zero_x 0)) fun n => (step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm _).trans
          (X n).mean
    weight_inverse_exists := tendsto_nhds_unique (op_box_continuous (q_parameter (basis_ne_zero_x 0)) (quadruple_a_plus_eight_b_plus_five (basis_vector_is_finite_support 0)))
      (tendsto_const_nhds.congr fun n => Eq.symm (X n).weight_inverse_exists)
    inner_product_zero := binary_op_zero_preserved_under_limits_duality_and_group_action_3 (q_parameter (basis_ne_zero_x 0)) (q_parameter (basis_ne_zero_x 1)) fun n => (X n).inner_product_zero
    inner_product_zero_3 := binary_op_zero_preserved_under_limits_duality_and_group_action_3 (q_parameter (basis_ne_zero_x 0)) (quadruple_a_plus_eight_b_plus_five (basis_vector_is_finite_support 1)) fun n => (X n).inner_product_zero_3
    orthogonality_eq := binary_op_zero_preserved_under_limits_duality_and_group_action_3 (quadruple_a_plus_eight_b_plus_five (basis_vector_is_finite_support 0)) (quadruple_a_plus_eight_b_plus_five (basis_vector_is_finite_support 1)) fun n => (X n).orthogonality_eq
    f_add_indep_swap := tendsto_nhds_unique (op_box_continuous (q_parameter eval_sum_nonzero) (q_parameter (basis_ne_zero_x 1)))
      ((op_box_continuous (q_parameter (basis_ne_zero_x 0)) (q_parameter (basis_ne_zero_x 1))).congr fun n => (X n).f_add_indep_swap.symm)
    h_entropy_sum_eq := tendsto_nhds_unique (op_box_continuous (quadruple_a_plus_eight_b_plus_five sum_of_two_basis_elements_satisfies_property) (quadruple_a_plus_eight_b_plus_five (basis_vector_is_finite_support 1)))
      ((op_box_continuous (quadruple_a_plus_eight_b_plus_five (basis_vector_is_finite_support 0)) (quadruple_a_plus_eight_b_plus_five (basis_vector_is_finite_support 1))).congr fun n => (X n).h_entropy_sum_eq.symm)
          }
theorem existence_of_phi_good_function_structure (X : ℕ → full_equivalence_data a) (hc : ∀ m n,
    all_four_evals_vanish (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : full_equivalence_data a,
        Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (Y.h 0)) ∧
      ∀ W, (∀ n, all_four_evals_vanish (X n) W) → all_four_evals_vanish Y W := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1 h ε hε).imp fun N hN m hm n hn => by
      rw [dist_preserved_under (hc m n)]; exact hN m hm n hn)
  have hf := tendsto_nhds_limUnder ⟨x, hx⟩
  have hh := tendsto_nhds_limUnder ⟨x', hx'⟩
  exact ⟨(limit_preserves_bounded_linear_combination_extremality X hx hx').dense_embedding_construction_dense_module_evaluation_3, hf, hh, fun W hW => relation_preserved_under_limits hf hh hW⟩
theorem Le.approx_limit_filtration_pair_tov_chain_3 {X Y : ℕ → full_equivalence_data a} {X' Y' : full_equivalence_data a} (h : ∀ n, Le (X n) (Y n))
    (h_idempotent_eq : ∀ m n, all_four_evals_vanish (X m) (X n)) (hXY : ∀ m n, all_four_evals_vanish (X m) (Y n)) (h_le_y_prime : ∀ m n,
        all_four_evals_vanish (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝
        (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have list_to_fin_function := (op_box_continuous hY.1 hX.2).congr fun n => ((hD n).weight_dot_eq_quadratic.1).symm
  have coefficient_true_branch := (op_box_continuous hY.2 hX.1).congr fun n => ((hD n).weight_dot_eq_quadratic.2).symm
  set L := (limit_preserves_bounded_linear_combination_extremality D list_to_fin_function coefficient_true_branch).dense_embedding_construction_dense_module_evaluation_3
  have morphism_data_spectral_diophantine_framework : L.f 0 = Y'.f 0 ⊞₂ X'.h 0 := list_to_fin_function.limUnder_eq
  have commutes_with_ad : L.h 0 = Y'.h 0 ⊞₂ X'.f 0 := coefficient_true_branch.limUnder_eq
  have hYX : all_four_evals_vanish Y' X' :=
    relation_preserved_under_limits hY.1 hY.2 fun n => (relation_preserved_under_limits hX.1 hX.2 fun m => hXY m n).symm
  refine ⟨L, relation_preserved_under_limits hX.1 hX.2 fun n => (relation_preserved_under_limits (morphism_data_spectral_diophantine_framework ▸ list_to_fin_function) (commutes_with_ad ▸ coefficient_true_branch) fun m =>
    (hD m).sub_left_in (h_idempotent_eq m n) (hXY n m).symm).symm, ?_, ?_⟩
  · rw [morphism_data_spectral_diophantine_framework, op_commutativity, X'.weight_inverse_exists.symm.between_add_n_identity hYX.1.symm]
  · rw [commutes_with_ad, op_commutativity, X'.weight_inverse_exists.between_add_n_identity hYX.2.1]
theorem extend_Q_to_X_with_H_condition (Q : single_map_equivalence_data a) (Q' : single_map_equivalence_data (a.comp (delta_i p))) (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (Q.F (e p 0)) (Q'.F
    (e p 0)))
    (h' : fin_sum_inclusion (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : full_equivalence_data a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, is_nonzero_vanishing_eventually p φ → X.H φ = Q'.F (choose_preimage_of_linear_map φ) := by
  classical
  have m : good_pair_structure_probabilistic_independence_bounds a Q.F fun φ => if is_nonzero_vanishing_eventually p φ then Q'.F (choose_preimage_of_linear_map φ) else 0 :=
  { module_map_equiv := Q.module_map_equiv, f_map_smul := Q.f_map_smul, mean := Q.mean, inner_product_zero := Q.inner_product_zero, f_add_indep_swap := Q.f_add_indep_swap
    module_map_eq := fun g φ hφ => by
      rw [if_pos hφ, if_pos (hφ.twist_by_subgroup_element g), ← galois_action_compat_phi g hφ, ← Q'.module_map_equiv _ _ (nontrivial_character_preimage_nonzero hφ),
          group_action_on_matroid.comp_coe_x,
        galois_action_involutive]
    h_map_smul := fun c φ hc => by
      by_cases hφ : is_nonzero_vanishing_eventually p φ
      · rw [if_pos (hφ.smul hc), if_pos hφ, scalar_mult_commutes_with_map hc hφ, Q'.f_map_smul c _ hc]
      · rw [if_neg (mt (scalar_mult_invariance hc).1 hφ), if_neg hφ]
    weight_inverse_exists := by rw [if_pos (basis_vector_is_finite_support 0), inverse_of_pairing_basis]; exact h
    inner_product_zero_3 := by rw [if_pos (basis_vector_is_finite_support 1), inverse_of_pairing_basis]; exact h'
    orthogonality_eq := by rw [if_pos (basis_vector_is_finite_support 0), if_pos (basis_vector_is_finite_support 1), inverse_of_pairing_basis,
        inverse_of_pairing_basis];  exact Q'.inner_product_zero
    h_entropy_sum_eq := by
      rw [if_pos sum_of_two_basis_elements_satisfies_property, if_pos (basis_vector_is_finite_support 1), if_pos (basis_vector_is_finite_support 0),
          inverse_map_sum_identity,
        inverse_of_pairing_basis, inverse_of_pairing_basis]
      exact Q'.f_add_indep_swap }
  exact ⟨m.dense_embedding_construction_dense_module_evaluation_3, fun _ => rfl, fun φ hφ => if_pos hφ⟩
end full_equivalence_data
namespace equivariant_matroid_morphism.perm_preserves_agreement_sets
open full_equivalence_data
variable {d : equivariant_matroid_morphism a b} {X Y Z : full_equivalence_data a} {X' Y' Z' : full_equivalence_data b}
theorem transitive_via (h : d.perm_preserves_agreement_sets X X') : d.good_matrix_predicate X := by
  unfold equivariant_matroid_morphism.good_matrix_predicate; rw [← h.1, ← h.2]; exact X'.weight_inverse_exists
theorem F (h : d.perm_preserves_agreement_sets X X') {v} (boolean_component_weight : v ≠ 0) : X'.F v = d.to_module_map (X.F v) :=
  (show Eqv X' (X.map d h.transitive_via) from h).F boolean_component_weight
theorem H (h : d.perm_preserves_agreement_sets X X') {φ} (hφ : is_nonzero_vanishing_eventually p φ) : X'.H φ = d.to_module_map (X.H φ) :=
  (show Eqv X' (X.map d h.transitive_via) from h).H hφ
theorem half_sum_def (h : d.perm_preserves_agreement_sets X X') (s) : X'.half_sum_def s = d.to_module_map (X.half_sum_def s) := by
  have z : ∀ {N : finite_strict_complete_distance.{0} K} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (W : full_equivalence_data b),
      fin_sum_inclusion (W.F (one_point_to_finsupp s)) (W.H (one_point_embedding s)) = 0 :=
    fun W => by rw [W.reflexive_bounded_linear_combination_extremality.f_h_inner_product (one_point_pairing_finite_support s) (one_point_embedding_nonzero s),
        if_pos (bilinear_form_vanishes_iff_eq_public.2 rfl)]
  have e : fin_sum_inclusion (d.to_module_map (X.F (one_point_to_finsupp s))) (d.to_module_map (X.H (one_point_embedding s))) ≤ fin_sum_inclusion (X.F (one_point_to_finsupp s)) (X.H (one_point_embedding
      s)) := by
    rw [← h.F (one_point_embedding_nonzero s), ← h.H (one_point_pairing_finite_support s), z, z]
  unfold full_equivalence_data.half_sum_def
  rw [h.F (one_point_embedding_nonzero s), h.H (one_point_pairing_finite_support s)]
  exact (congrArg ((1 / 2 : ℝ≥0) • ·) (inverse_isometry_additive_under_condition d.tochain_transfer_class e)).symm.trans (inverse_isometry_preserves_smul d.tochain_transfer_class _
      _).symm
theorem trans {d' : equivariant_matroid_morphism b c} {X'' : full_equivalence_data c} (h : d.perm_preserves_agreement_sets X X') (h' : d'.perm_preserves_agreement_sets X' X'') :
    (d.trans d').perm_preserves_agreement_sets X X'' :=
  ⟨by rw [equivariant_matroid_morphism.bounded_lattice_equiv_trans_coe, ← h.1, ← h'.1], by rw [equivariant_matroid_morphism.bounded_lattice_equiv_trans_coe, ← h.2, ← h'.2]⟩
theorem congr (h : d.perm_preserves_agreement_sets X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.perm_preserves_agreement_sets Y Y' :=
  ⟨by rw [← hY.1, ← hX.1]; exact h.1, by rw [← hY.2, ← hX.2]; exact h.2⟩
theorem sub_right_in (h : d.perm_preserves_agreement_sets X X') (h' : d.perm_preserves_agreement_sets Y Y') (hc : all_four_evals_vanish X Y) :
    all_four_evals_vanish X' Y' ∧ f_zero_distance X' Y' = f_zero_distance X Y := by
  have k := fun {z} (hz : Y.pairwise_condition_abbreviation 0 z) => relation_triple_preserved_under_embedding d.tochain_transfer_class h'.transitive_via hz
  have f₁ : X'.f 1 = d.to_module_map (X.f 1) := h.F (basis_ne_zero_x 1)
  have h₁ : X'.h 1 = d.to_module_map (X.h 1) := h.H (basis_vector_is_finite_support 1)
  rw [all_four_evals_vanish, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation, f_zero_distance, f_zero_distance, h'.1, h'.2, h.1, h.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.perm_preserves_agreement_sets X X') (t : ℝ≥0) : d.perm_preserves_agreement_sets (t • X) (t • X') :=
  ⟨by show t • X'.f 0 = d.to_module_map (t • X.f 0); rw [h.1]; exact (inverse_isometry_preserves_smul d.tochain_transfer_class t _).symm,
    by show t • X'.h 0 = d.to_module_map (t • X.h 0); rw [h.2]; exact (inverse_isometry_preserves_smul d.tochain_transfer_class t _).symm⟩
theorem height_sum_le_bounded_arithmetic_instances_3 (h : d.perm_preserves_agreement_sets X X') (h' : d.perm_preserves_agreement_sets Y Y') (hs : structured_height_bound X Y Z) (hs' : structured_height_bound X' Y' Z') :
    d.perm_preserves_agreement_sets Z Z' := by
  have k := fun {z} (hz : Y.pairwise_condition_abbreviation 0 z) => relation_triple_preserved_under_embedding d.tochain_transfer_class h'.transitive_via hz
  exact ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1]; exact (inverse_isometry_additive_under_condition d.tochain_transfer_class (k hs.1.1).2.1.le).symm,
    by rw [hs'.2.2, hs.2.2, h.2, h'.2]; exact (inverse_isometry_additive_under_condition d.tochain_transfer_class (k hs.1.2.1).2.2.le).symm⟩
theorem weight_dot_eq_quadratic (h : d.perm_preserves_agreement_sets X X') (h' : d.perm_preserves_agreement_sets Z Z') (hs : structured_height_bound X Y Z) (hs' : structured_height_bound X' Y' Z') :
    d.perm_preserves_agreement_sets Y Y' := by
  have kf : X.pairwise_condition_abbreviation 0 (Z.f 0)
      := by rw [hs.2.1]; exact X.weight_inverse_exists.between_add_closed X.weight_inverse_exists.mirror_point_n hs.1.symm.1
  have uniform_zero_bound_2 : X.pairwise_condition_abbreviation 0 (Z.h 0)
      := by rw [hs.2.2]; exact X.weight_inverse_exists.between_add_closed X.weight_inverse_exists.between_self hs.1.symm.2.1
  exact ⟨by rw [hs'.weight_dot_eq_quadratic.1, hs.weight_dot_eq_quadratic.1, h.2, h'.1,
      degree_add_hom_eq_add_degree d h.transitive_via (basis_vector_is_finite_support 0) (eval_at_eigenvalue_nonzero 0) kf],
    by rw [hs'.weight_dot_eq_quadratic.2, hs.weight_dot_eq_quadratic.2, h.1, h'.2,
        d_map_additive_on_span d h.transitive_via (basis_vector_is_finite_support 0) (eval_at_eigenvalue_nonzero 0) uniform_zero_bound_2]⟩
theorem dual_rep (h : d.perm_preserves_agreement_sets X X') : (d.lift_zmod_equidistribution_approximation (delta_i p)).perm_preserves_agreement_sets X.dual_rep X'.dual_rep := by
  unfold equivariant_matroid_morphism.perm_preserves_agreement_sets
  rw [f_eq_h_of_f, f_eq_h_of_f, h_eq_f_of_h, h_eq_f_of_h, equivariant_matroid_morphism.group_lattice_iso_reindex_coe, equivariant_matroid_morphism.group_lattice_iso_reindex_coe]
  exact ⟨h.2, h.1⟩
theorem lift_zmod_equidistribution_approximation (h : d.perm_preserves_agreement_sets X X') (ι) : (d.lift_zmod_equidistribution_approximation (reindex_hom_x p ι)).perm_preserves_agreement_sets (X.lift_zmod_equidistribution_approximation ι) (X'.lift_zmod_equidistribution_approximation ι) :=
  ⟨by rw [reindex_f_eq, reindex_f_eq, equivariant_matroid_morphism.group_lattice_iso_reindex_coe]; exact h.F (basis_ne_zero_x _),
    by rw [reindex_h_commutes, reindex_h_commutes, equivariant_matroid_morphism.group_lattice_iso_reindex_coe]; exact h.H (basis_vector_is_finite_support _)⟩
end equivariant_matroid_morphism.perm_preserves_agreement_sets
def single_map_equivalence_data.bounded_pairwise_condition (Q : single_map_equivalence_data a) (G : full_equivalence_data a) : Prop
    := G.pairwise_condition_abbreviation 0 (Q.F (e p 0)) ∧ G.pairwise_condition_abbreviation 0 (Q.F (e p 1))
def single_map_equivalence_data.support_function_maximizer_membership (Q : single_map_equivalence_data a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) ξ = ξ) → fin_sum_inclusion (Q.F (e p 0)) ξ ≤ 0
theorem full_equivalence_data.equiv_implies_probabilistic_independence_bounds {X G : full_equivalence_data a} {Q : single_map_equivalence_data a} {Q' : single_map_equivalence_data (a.comp (delta_i p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i,
        X.h i = Q'.F (e p i)) (hQ : Q.bounded_pairwise_condition G) (hQ' : Q'.bounded_pairwise_condition G.dual_rep) :
    X.all_four_evals_vanish G :=
  ⟨by rw [h 0]; exact hQ.1, by rw [h' 0]; simpa using hQ'.1.symm, by rw [h 1]; exact hQ.2,
    by rw [h' 1]; simpa using hQ'.2.symm⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
