module

public import Proofs.equivariant_map_data
import Proofs.group_action_duality
import Proofs.row_update_invariants
import Proofs.step_function_copair_integral

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space duality_and_group_action

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : finite_strict_complete_distance.{0} K}
variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} {c : group_action_on_matroid (eventually_basis_fixing_subgroup p) P}
structure good_pair_structure_probabilistic_independence_bounds (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (F : finsupp_zmod_p p → M.F) (H : quotient_etale_pderiv_vanishing p → M.F) : Prop where
  module_map_equiv : ∀ (g : eventually_basis_fixing_subgroup p) d, d ≠ 0 → a.to_module_map g (F d) = F (g.1 d)
  module_map_eq : ∀ (g : eventually_basis_fixing_subgroup p) φ, is_nonzero_vanishing_eventually p φ → a.to_module_map g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_nnreal_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_nnreal_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).step_mean = 0
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (F (e p 0)) (H (dual_eval_map p 0))
  inner_product_zero : inner_product_form (F (e p 0)) (F (e p 1)) = 0
  inner_product_zero_2 : inner_product_form (F (e p 0)) (H (dual_eval_map p 1)) = 0
  orthogonality_eq : inner_product_form (H (dual_eval_map p 0)) (H (dual_eval_map p 1)) = 0
  f_add_d_shifts_under_independent_pair : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  h_entropy_sum_eq : H (dual_eval_map p 0 + dual_eval_map p 1) ⊞₂ H (dual_eval_map p 1) = H (dual_eval_map p 0) ⊞₂ H (dual_eval_map p 1)
def good_pair_structure_probabilistic_independence_bounds.psi_fibre_iff {F H} (h : good_pair_structure_probabilistic_independence_bounds a F H) : full_equivalence_data a := { h with F := F, H := H }
def equivariant_matroid_morphism.is_fixed_by_group_element (d : equivariant_matroid_morphism a b) (X : full_equivalence_data a) : Prop := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (X.f 0)) (d.to_module_map (X.h 0))
def equivariant_matroid_morphism.perm_preserves_agreement_sets (d : equivariant_matroid_morphism a b) (X : full_equivalence_data a) (Y : full_equivalence_data b) : Prop :=
  Y.f 0 = d.to_module_map (X.f 0) ∧ Y.h 0 = d.to_module_map (X.h 0)
namespace full_equivalence_data
variable {X Y Z : full_equivalence_data a}
private theorem element_eq_of_components_eq (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X
  cases Y
  congr 1
  exacts [funext hF, funext hH]
theorem smul_preserves_good_pair (t : ℝ≥0) (X : full_equivalence_data a) : good_pair_structure_probabilistic_independence_bounds a (fun d => t • X.F d) fun φ => t • X.H φ where
  module_map_equiv g d hd := by rw [group_action_smul_linear, X.module_map_equiv g d hd]
  module_map_eq g φ hφ := by rw [group_action_smul_linear, X.module_map_eq g φ hφ]
  F_nnreal_smul c d hc := by rw [X.F_nnreal_smul c d hc]
  H_nnreal_smul c φ hc := by rw [X.H_nnreal_smul c φ hc]
  mean := by rw [step_function_structure_entropy_decomposition_determinant.mass_smul, X.mean, mul_zero]
  H_dominates_image := X.H_dominates_image.smul t
  inner_product_zero := by rw [smul_distance_invariant, X.inner_product_zero, mul_zero]
  inner_product_zero_2 := by rw [smul_distance_invariant, X.inner_product_zero_2, mul_zero]
  orthogonality_eq := by rw [smul_distance_invariant, X.orthogonality_eq, mul_zero]
  f_add_d_shifts_under_independent_pair := by rw [← smul_sup_x, ← smul_sup_x, X.f_add_d_shifts_under_independent_pair]
  h_entropy_sum_eq := by rw [← smul_sup_x, ← smul_sup_x, X.h_entropy_sum_eq]
def smul (t : ℝ≥0) (X : full_equivalence_data a) : full_equivalence_data a := (smul_preserves_good_pair t X).psi_fibre_iff
instance : SMul ℝ≥0 (full_equivalence_data a) := ⟨smul⟩
@[simp] theorem smul_F_component (t : ℝ≥0) (X : full_equivalence_data a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem smul_H_component (t : ℝ≥0) (X : full_equivalence_data a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem add_preserves_good_pair (h : all_four_evals_vanish X Y) : good_pair_structure_probabilistic_independence_bounds a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H φ where
  module_map_equiv g d hd := by rw [smul_preserves_sup, X.module_map_equiv g d hd, Y.module_map_equiv g d hd]
  module_map_eq g φ hφ := by rw [smul_preserves_sup, X.module_map_eq g φ hφ, Y.module_map_eq g φ hφ]
  F_nnreal_smul c d hc := by rw [X.F_nnreal_smul c d hc, Y.F_nnreal_smul c d hc]
  H_nnreal_smul c φ hc := by rw [X.H_nnreal_smul c φ hc, Y.H_nnreal_smul c φ hc]
  mean := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, X.mean, Y.mean, add_zero]
  H_dominates_image := Y.H_dominates_image.box X.H_dominates_image h.1 h.2.1
  inner_product_zero := box_plus_orthogonality X.H_dominates_image Y.H_dominates_image h.1 (dual_Y_covers_X_f X.equiv_relation_reflexive 0 1) (dual_Y_covers_X_f h.symm 0 1) (dual_Y_covers_X_f h 0 1)
    (dual_Y_covers_X_f Y.equiv_relation_reflexive 0 1) X.inner_product_zero (dual_Xf_Yf_orthogonal h zero_ne_one) (dual_Xf_Yf_orthogonal h.symm zero_ne_one) Y.inner_product_zero
  inner_product_zero_2 := box_plus_orthogonality X.H_dominates_image Y.H_dominates_image h.1 (dual_Y_covers_X_h X.equiv_relation_reflexive 0 1) (dual_Y_covers_X_h h.symm 0 1) (dual_Y_covers_X_h h 0 1)
    (dual_Y_covers_X_h Y.equiv_relation_reflexive 0 1) X.inner_product_zero_2 (dual_Xf_Yh_orthogonal h zero_ne_one) (dual_Xf_Yh_orthogonal h.symm zero_ne_one) Y.inner_product_zero_2
  orthogonality_eq := box_plus_orthogonality X.H_dominates_image.symm Y.H_dominates_image.symm h.2.1.symm (dual_Y_covers_X_h X.equiv_relation_reflexive 0 1).symm
    (dual_Y_covers_X_h h.symm 0 1).symm (dual_Y_covers_X_h h 0 1).symm (dual_Y_covers_X_h Y.equiv_relation_reflexive 0 1).symm X.orthogonality_eq
    (dual_Xh_Yh_orthogonal h zero_ne_one) (dual_Xh_Yh_orthogonal h.symm zero_ne_one) Y.orthogonality_eq
  f_add_d_shifts_under_independent_pair := by
    rw [dual_F_interchange h (dual_basis_finite_support 0) (by simp) (basis_ne_zero_x 1) (by simp),
      dual_F_interchange h (dual_basis_finite_support 0) (by simp) (basis_ne_zero_x 1) (by simp), X.f_add_d_shifts_under_independent_pair, Y.f_add_d_shifts_under_independent_pair]
  h_entropy_sum_eq := by
    rw [dual_H_interchange h (u := e p 0) is_nonzero_vanishing_eventually_dual_eval_sum (by simp) (dual_basis_finite_support 1) (by simp),
      dual_H_interchange h (u := e p 0) (dual_basis_finite_support 0) (by simp) (dual_basis_finite_support 1) (by simp), X.h_entropy_sum_eq, Y.h_entropy_sum_eq]
def box (X Y : full_equivalence_data a) (h : all_four_evals_vanish X Y) : full_equivalence_data a := (add_preserves_good_pair h).psi_fibre_iff
@[simp] theorem box_F_eq (h : all_four_evals_vanish X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem box_H_eq (h : all_four_evals_vanish X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def good_tuple_structure_growth_sequence_moments (X Y Z : full_equivalence_data a) : Prop := all_four_evals_vanish X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : full_equivalence_data a) : Prop := ∃ Y, good_tuple_structure_growth_sequence_moments X Y Z
theorem box_is_box_of (h : all_four_evals_vanish X Y) : good_tuple_structure_growth_sequence_moments X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem swap_exists (X : full_equivalence_data a) :
    good_pair_structure_probabilistic_independence_bounds (a.comp (power_ring_hom p)) (fun d => X.H (finsupp_to_linear_map d))
      fun φ => open Classical in if is_nonzero_vanishing_eventually p φ then X.F (choose_preimage_of_linear_map φ) else 0 where
  module_map_equiv g d hd := by rw [group_action_on_matroid.comp_coe_2, X.module_map_eq _ _ (nonzero_finsupp_maps_to_qualifying_linear_map hd), ← galois_action_spec]
  module_map_eq g φ hφ := by
    rw [ite_eq_left hφ, ite_eq_left (hφ.finite_support_shift g), group_action_on_matroid.comp_coe_2, X.module_map_equiv _ _ (choose_preimage_nonzero hφ), galois_action_compat_phi g hφ]
  F_nnreal_smul c d hc := by rw [pairing_smul_left_probabilistic_independence_bounds, X.H_nnreal_smul c _ hc]
  H_nnreal_smul c φ hc := by
    by_cases hφ : is_nonzero_vanishing_eventually p φ
    · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), scalar_mult_duality_and_group_action hc hφ, X.F_nnreal_smul c _ hc]
    · rw [ite_eq_right hφ, ite_eq_right (mt (scalar_mult_iff hc).1 hφ)]
  mean := by rw [pairing_basis_elem, X.eval_H_decompose (dual_basis_finite_support 0)]
  H_dominates_image := by simpa only [pairing_basis_elem, ite_eq_left (dual_basis_finite_support _), inverse_of_pairing_basis] using X.H_dominates_image.symm
  inner_product_zero := by simpa only [pairing_basis_elem] using X.orthogonality_eq
  inner_product_zero_2 := by
    simpa only [pairing_basis_elem, ite_eq_left (dual_basis_finite_support _), inverse_of_pairing_basis] using cross_orthogonality X.equiv_relation_reflexive zero_ne_one
  orthogonality_eq := by simpa only [ite_eq_left (dual_basis_finite_support _), inverse_of_pairing_basis] using X.inner_product_zero
  f_add_d_shifts_under_independent_pair := by simpa only [finsupp_to_linear_map_eval_sum_eq_dual_eval_sum, pairing_basis_elem] using X.h_entropy_sum_eq
  h_entropy_sum_eq := by
    simpa only [ite_eq_left (dual_basis_finite_support _), ite_eq_left is_nonzero_vanishing_eventually_dual_eval_sum, inverse_of_pairing_basis, choose_preimage_of_dual_eval_sum_eq_eval_sum] using X.f_add_d_shifts_under_independent_pair
def global_map (X : full_equivalence_data a) : full_equivalence_data (a.comp (power_ring_hom p)) := (swap_exists X).psi_fibre_iff
theorem swap_F_eq (X : full_equivalence_data a) (d) : X.global_map.F d = X.H (finsupp_to_linear_map d) := rfl
theorem swap_H_eq (X : full_equivalence_data a) {φ} (h : is_nonzero_vanishing_eventually p φ) : X.global_map.H φ = X.F (choose_preimage_of_linear_map φ) := ite_eq_left h
@[simp] theorem swap_f_eq_h (X : full_equivalence_data a) (i) : X.global_map.f i = X.h i := by
  rw [f, swap_F_eq X, pairing_basis_elem]
@[simp] theorem swap_h_eq_f (X : full_equivalence_data a) (i) : X.global_map.h i = X.f i := by
  rw [h, swap_H_eq X (dual_basis_finite_support i), inverse_of_pairing_basis]
theorem reindex_exists (X : full_equivalence_data a) (ι : ℕ ↪ ℕ) :
    good_pair_structure_probabilistic_independence_bounds (a.comp (reindex_hom_x p ι)) (fun d => X.F (lmap_domain_finsupp ι d)) fun φ => X.H (comap_domain_linear ι φ) := by
  obtain ⟨g, frame_derivative_formula, hφ⟩ := basis_change_preserves_F (p := p) ι
  have f₀ : X.F (lmap_domain_finsupp ι (e p 0)) = a.to_module_map g (X.f 0) := by rw [X.module_map_equiv g _ (basis_ne_zero_x 0), frame_derivative_formula _ (by simp)]
  have f₁ : X.F (lmap_domain_finsupp ι (e p 1)) = a.to_module_map g (X.f 1) := by rw [X.module_map_equiv g _ (basis_ne_zero_x 1), frame_derivative_formula _ (by simp)]
  have f₂ : X.F (lmap_domain_finsupp ι (e p 0 + e p 1)) = a.to_module_map g (X.F (e p 0 + e p 1)) := by
    rw [X.module_map_equiv g _ eval_sum_nonzero, frame_derivative_formula _ (by simp)]
  have h₀ : X.H (comap_domain_linear ι (dual_eval_map p 0)) = a.to_module_map g (X.h 0) := by rw [X.module_map_eq g _ (dual_basis_finite_support 0), ← hφ _ (by simp)]
  have h₁ : X.H (comap_domain_linear ι (dual_eval_map p 1)) = a.to_module_map g (X.h 1) := by rw [X.module_map_eq g _ (dual_basis_finite_support 1), ← hφ _ (by simp)]
  have h₂ : X.H (comap_domain_linear ι (dual_eval_map p 0 + dual_eval_map p 1)) = a.to_module_map g (X.H (dual_eval_map p 0 + dual_eval_map p 1)) := by
    rw [X.module_map_eq g _ is_nonzero_vanishing_eventually_dual_eval_sum, ← hφ _ (by simp)]
  exact {
    module_map_equiv g d hd := by
      rw [group_action_on_matroid.comp_coe_2, X.module_map_equiv _ _ ((map_ne_zero_iff _ (embed_injective_probabilistic_independence_bounds ι)).2 hd), reindex_hom_intertwines_embed]
    module_map_eq g φ hφ := by rw [group_action_on_matroid.comp_coe_2, X.module_map_eq _ _ (hφ.comap_domain_linear ι), ← reindex_hom_commutes_with_action]
    F_nnreal_smul c d hc := by rw [LinearMap.map_smul, X.F_nnreal_smul c _ hc]
    H_nnreal_smul c φ hc := by rw [map_commutes_with_smul_duality_and_group_action, X.H_nnreal_smul c _ hc]
    mean := by rw [embed_shift_commutes, X.f_d_valuation_zero (basis_ne_zero_x _)]
    H_dominates_image := by rw [f₀, h₀]; exact (isometry_preserves_relation_iff _ _).2 X.H_dominates_image
    inner_product_zero := by rw [f₀, f₁]; exact (preserves_distance_matroid_filtration_valuation _ _ _ _).trans X.inner_product_zero
    inner_product_zero_2 := by rw [f₀, h₁]; exact (preserves_distance_matroid_filtration_valuation _ _ _ _).trans X.inner_product_zero_2
    orthogonality_eq := by rw [h₀, h₁]; exact (preserves_distance_matroid_filtration_valuation _ _ _ _).trans X.orthogonality_eq
    f_add_d_shifts_under_independent_pair := by rw [f₀, f₁, f₂, ← smul_preserves_sup, ← smul_preserves_sup, X.f_add_d_shifts_under_independent_pair]
    h_entropy_sum_eq := by rw [h₀, h₁, h₂, ← smul_preserves_sup, ← smul_preserves_sup, X.h_entropy_sum_eq] }
def residue_map_abbrev (X : full_equivalence_data a) (ι : ℕ ↪ ℕ) : full_equivalence_data (a.comp (reindex_hom_x p ι)) := (reindex_exists X ι).psi_fibre_iff
@[simp] theorem reindex_f_eq (X : full_equivalence_data a) (ι i) : (X.residue_map_abbrev ι).f i = X.f (ι i) := congrArg X.F (embed_shift_commutes ι i)
@[simp] theorem reindex_h_eq (X : full_equivalence_data a) (ι i) : (X.residue_map_abbrev ι).h i = X.h (ι i) := congrArg X.H (restrict_shift_commutes ι i)
theorem map_preserves_good_pair_structure_under_distance_map (d : equivariant_matroid_morphism a b) (h : d.is_fixed_by_group_element X) :
    good_pair_structure_probabilistic_independence_bounds b (fun v => d.to_module_map (X.F v)) fun φ => d.to_module_map (X.H φ) := by
  have kf := dual_Y_covers_X_f X.equiv_relation_reflexive 0 1
  have uniform_zero_bound := dual_Y_covers_X_h X.equiv_relation_reflexive 0 1
  have s₀ := dual_basis_finite_support (p := p) 0
  have s₁ := dual_basis_finite_support (p := p) 1
  have s₂ := is_nonzero_vanishing_eventually_dual_eval_sum (p := p)
  exact {
    module_map_equiv g v frame_derivative_formula := by rw [← d.iso_map_commutes_with_equiv, X.module_map_equiv g v frame_derivative_formula]
    module_map_eq g φ hφ := by rw [← d.iso_map_commutes_with_equiv, X.module_map_eq g φ hφ]
    F_nnreal_smul c v hc := by rw [X.F_nnreal_smul c v hc]
    H_nnreal_smul c φ hc := by rw [X.H_nnreal_smul c φ hc]
    mean := (d_map_fst _ _).trans X.mean
    H_dominates_image := h
    inner_product_zero := (dist_symm_normed_cone_structure _ _).trans ((triple_relation_preservation _ h kf).2.1.trans ((dist_symm_normed_cone_structure _ _).trans X.inner_product_zero))
    inner_product_zero_2 := (dist_symm_normed_cone_structure _ _).trans ((triple_relation_preservation _ h uniform_zero_bound).2.1.trans ((dist_symm_normed_cone_structure _ _).trans X.inner_product_zero_2))
    orthogonality_eq := (dist_symm_normed_cone_structure _ _).trans ((triple_relation_preservation _ h uniform_zero_bound).2.2.trans ((dist_symm_normed_cone_structure _ _).trans X.orthogonality_eq))
    f_add_d_shifts_under_independent_pair := by
      have k : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (X.F (e p 0 + e p 1)) (X.h 0) (X.f 1) :=
        X.equiv_relation_reflexive.equiv_f_v_orthogonality s₀ (by simp) (basis_ne_zero_x 1) (.inl (by simp))
      rw [add2_comm, ← d_add_f_v d h s₀ (by simp) k, add2_comm, X.f_add_d_shifts_under_independent_pair, add2_comm,
        d_add_f_v d h s₀ (by simp) kf, add2_comm]
    h_entropy_sum_eq := by
      have k : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (X.f 0) (X.H (dual_eval_map p 0 + dual_eval_map p 1)) (X.h 1) :=
        X.equiv_relation_reflexive.equiv_h_psi_orthogonality s₂ (by simp) s₁ (.inl (by simp))
      rw [add2_comm, ← d_add_h_phi d h s₂ (by simp) k, add2_comm, X.h_entropy_sum_eq, add2_comm,
        d_add_h_phi d h s₀ (by simp) uniform_zero_bound, add2_comm] }
def map (X : full_equivalence_data a) (d : equivariant_matroid_morphism a b) (h : d.is_fixed_by_group_element X) : full_equivalence_data b := (map_preserves_good_pair_structure_under_distance_map d h).psi_fibre_iff
theorem isometry_is_distance_preserving (i : group_compatible_matroid_morphism a b) (X : full_equivalence_data a) : i.map_gen_x.is_fixed_by_group_element X := (isometry_preserves_relation_iff _ _).2 X.H_dominates_image
def le_map_bounded_linear_combination_extremality_3 (X : full_equivalence_data a) (i : group_compatible_matroid_morphism a b) : full_equivalence_data b := X.map i.map_gen_x (isometry_is_distance_preserving i X)
@[simp] theorem map_isometry_F (X : full_equivalence_data a) (i : group_compatible_matroid_morphism a b) (v) : (X.le_map_bounded_linear_combination_extremality_3 i).F v = i.to_module_map (X.F v) := rfl
@[simp] theorem map_isometry_H (X : full_equivalence_data a) (i : group_compatible_matroid_morphism a b) (φ) : (X.le_map_bounded_linear_combination_extremality_3 i).H φ = i.to_module_map (X.H φ) := rfl
theorem map_is_related_to_image_under_distance_map (d : equivariant_matroid_morphism a b) (h : d.is_fixed_by_group_element X) : d.perm_preserves_agreement_sets X (X.map d h) := ⟨rfl, rfl⟩
theorem isometry_map_preserves_relation (i : group_compatible_matroid_morphism a b) (X : full_equivalence_data a) : i.map_gen_x.perm_preserves_agreement_sets X (X.le_map_bounded_linear_combination_extremality_3 i) := ⟨rfl, rfl⟩
theorem map_isometry_smul (i : group_compatible_matroid_morphism a b) (t : ℝ≥0) (X : full_equivalence_data a) : (t • X).le_map_bounded_linear_combination_extremality_3 i = t • X.le_map_bounded_linear_combination_extremality_3 i :=
  element_eq_of_components_eq (fun _ => isometry_preserves_smul_matroid_filtration_valuation i.hom (i.neg_log Unit) t _) fun _ => isometry_preserves_smul_matroid_filtration_valuation i.hom (i.neg_log Unit) t _
theorem map_isometry_bounded_linear_combination_extremality_3 (i : group_compatible_matroid_morphism a b) (X : full_equivalence_data a) : X.global_map.le_map_bounded_linear_combination_extremality_3 (i.residue_map_abbrev (power_ring_hom p)) = (X.le_map_bounded_linear_combination_extremality_3 i).global_map :=
  element_eq_of_components_eq (fun _ => rfl) fun φ => by
    classical
    exact (apply_ite i.to_module_map (is_nonzero_vanishing_eventually p φ) _ _).trans (if_congr Iff.rfl rfl (isometry_maps_zero_to_zero_matroid_filtration_valuation i.hom (i.neg_log Unit)))
theorem smul_bounded_linear_combination_extremality_2 (t : ℝ≥0) (X : full_equivalence_data a) : (t • X).global_map = t • X.global_map :=
  element_eq_of_components_eq (fun _ => rfl) fun φ => by
    classical
    exact ((apply_ite (t • · : M.F → M.F) (is_nonzero_vanishing_eventually p φ) _ _).trans (if_congr Iff.rfl rfl (normed_smul_metric_space.norm_smul_zero t))).symm
theorem smul_bounded_linear_combination_extremality_3 (t : ℝ≥0) (X : full_equivalence_data a) (ι) : (t • X).residue_map_abbrev ι = t • X.residue_map_abbrev ι := rfl

theorem all_four_evals_vanish.smul (h : all_four_evals_vanish X Y) (s t : ℝ≥0) : all_four_evals_vanish (s • X) (t • Y) :=
  have k : ∀ {z}, Y.pairwise_condition_abbreviation 0 z → (t • Y).pairwise_condition_abbreviation 0 (s • z) := fun hz => Y.H_dominates_image.mirror_smul_pair (Y.H_dominates_image.mirror_smul_x hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem good_tuple_structure_growth_sequence_moments.box_eqv (h : good_tuple_structure_growth_sequence_moments X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem good_tuple_structure_growth_sequence_moments.box_f_component (h : good_tuple_structure_growth_sequence_moments X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.box_eqv.F (basis_ne_zero_x i)
private theorem good_tuple_structure_growth_sequence_moments.box_h_component (h : good_tuple_structure_growth_sequence_moments X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i := h.box_eqv.H (dual_basis_finite_support i)
private theorem good_tuple_structure_growth_sequence_moments.triangle_componentwise_decomposition (h : good_tuple_structure_growth_sequence_moments X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f i := by
  rw [h.box_f_component, h.box_h_component, add2_comm (X.f i), add2_comm (X.h i), (f_h_dependent X i).add_right_inv (dual_Y_covers_X_f h.1.symm i i),
    (f_h_dependent X i).symm.add_right_inv (dual_Y_covers_X_h h.1.symm i i).symm]
  exact ⟨rfl, rfl⟩
theorem good_tuple_structure_growth_sequence_moments.Le_implies_mem {W} (h : good_tuple_structure_growth_sequence_moments X Y Z) (hX : all_four_evals_vanish X W) (hY : all_four_evals_vanish Y W) : all_four_evals_vanish Z W := by
  rw [all_four_evals_vanish, h.box_f_component, h.box_h_component, h.box_f_component, h.box_h_component]
  exact ⟨W.H_dominates_image.mirror_add hX.1 hY.1, W.H_dominates_image.mirror_add hX.2.1 hY.2.1, W.H_dominates_image.mirror_add hX.2.2.1 hY.2.2.1,
    W.H_dominates_image.mirror_add hX.2.2.2 hY.2.2.2⟩
theorem good_tuple_structure_growth_sequence_moments.triangle_mem_left_third {W} (h : good_tuple_structure_growth_sequence_moments X Y Z) (hX : all_four_evals_vanish X W) (morphism_evaluation_at_points : all_four_evals_vanish Z W) : all_four_evals_vanish Y W := by
  rw [all_four_evals_vanish, (h.triangle_componentwise_decomposition 0).1, (h.triangle_componentwise_decomposition 0).2, (h.triangle_componentwise_decomposition 1).1, (h.triangle_componentwise_decomposition 1).2]
  exact ⟨W.H_dominates_image.mirror_add morphism_evaluation_at_points.1 hX.2.1, W.H_dominates_image.mirror_add morphism_evaluation_at_points.2.1 hX.1, W.H_dominates_image.mirror_add morphism_evaluation_at_points.2.2.1 hX.2.2.2,
    W.H_dominates_image.mirror_add morphism_evaluation_at_points.2.2.2 hX.2.2.1⟩
theorem good_tuple_structure_growth_sequence_moments.symm (h : good_tuple_structure_growth_sequence_moments X Y Z) : good_tuple_structure_growth_sequence_moments Y X Z :=
  ⟨h.1.symm, h.2.1.trans (add2_comm _ _), h.2.2.trans (add2_comm _ _)⟩
theorem good_tuple_structure_growth_sequence_moments.F (h : good_tuple_structure_growth_sequence_moments X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.box_eqv.F hd
theorem good_tuple_structure_growth_sequence_moments.H (h : good_tuple_structure_growth_sequence_moments X Y Z) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.box_eqv.H hφ
theorem good_tuple_structure_growth_sequence_moments.midpoint_def (h : good_tuple_structure_growth_sequence_moments X Y Z) (s) : Z.midpoint_def s = X.midpoint_def s ⊞₂ Y.midpoint_def s := by
  rw [full_equivalence_data.midpoint_def, h.F (one_point_map_nonzero_probabilistic_independence_bounds s), h.H (bilinear_form_is_unit s),
    dual_FH_interchange h.1 (one_point_map_nonzero_probabilistic_independence_bounds s) (bilinear_form_is_unit s) (bilinear_form_vanishes_iff_eq_public.2 rfl), smul_sup_x]
  rfl
theorem good_tuple_structure_growth_sequence_moments.f_zero_distance {W} (h : good_tuple_structure_growth_sequence_moments X Y Z) (hX : all_four_evals_vanish X W) (hY : all_four_evals_vanish Y W) :
    f_zero_distance Z W = f_zero_distance X W + f_zero_distance Y W := by
  rw [full_equivalence_data.f_zero_distance, h.2.1, dist_symm_normed_cone_structure, W.H_dominates_image.norm_add_distrib hX.1 hY.1, dist_symm_normed_cone_structure (W.f 0), dist_symm_normed_cone_structure (W.f 0)]
theorem good_tuple_structure_growth_sequence_moments.relation_sum_backward (h : good_tuple_structure_growth_sequence_moments X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0 := h.triangle_componentwise_decomposition 0
theorem good_tuple_structure_growth_sequence_moments.smul (h : good_tuple_structure_growth_sequence_moments X Y Z) (t : ℝ≥0) : good_tuple_structure_growth_sequence_moments (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, (congrArg (t • ·) h.2.1).trans (smul_sup_x _ _ _), (congrArg (t • ·) h.2.2).trans (smul_sup_x _ _ _)⟩
theorem triangle_smul_add (X : full_equivalence_data a) (s t : ℝ≥0) : good_tuple_structure_growth_sequence_moments (s • X) (t • X) ((s + t) • X) :=
  ⟨X.equiv_relation_reflexive.smul s t, (midpoint_smul_add _ _ _).symm, (midpoint_smul_add _ _ _).symm⟩
theorem eval_smul_distrib (t : ℝ≥0) (X : full_equivalence_data a) (s) : (t • X).midpoint_def s = t • X.midpoint_def s := by
  rw [midpoint_def, midpoint_def, smul_F_component, smul_H_component, ← smul_sup_x, ← mul_smul, ← mul_smul, mul_comm]
theorem smul_smul_assoc_bounded_linear_combination_extremality_2 (s t : ℝ≥0) (X : full_equivalence_data a) : s • t • X = (s * t) • X :=
  element_eq_of_components_eq (fun _ => (mul_smul s t _).symm) fun _ => (mul_smul s t _).symm
theorem one_smul_eq_bounded_linear_combination_extremality_2 (X : full_equivalence_data a) : (1 : ℝ≥0) • X = X :=
  element_eq_of_components_eq (fun _ => _root_.one_smul ℝ≥0 _) fun _ => _root_.one_smul ℝ≥0 _
theorem Le.Le_implies_mem (h : Le X Y) : all_four_evals_vanish X Y :=
  have ⟨_, hs⟩ := h
  (hs.Le_implies_mem X.equiv_relation_reflexive hs.1.symm).symm
theorem Le.id_2 (X : full_equivalence_data a) : Le X X :=
  ⟨(0 : ℝ≥0) • X, by simpa only [add_zero, one_smul_eq_bounded_linear_combination_extremality_2] using triangle_smul_add X 1 0⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : all_four_evals_vanish X Z) : Le X Z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := h'
  have hXE : all_four_evals_vanish X E := (hE.triangle_mem_left_third (Le.Le_implies_mem ⟨D, hD⟩).symm hc.symm).symm
  have hDE : all_four_evals_vanish D E := hD.triangle_mem_left_third hXE hE.1
  refine ⟨D.box E hDE, ((box_is_box_of hDE).Le_implies_mem hD.1.symm hXE.symm).symm, ?_, ?_⟩
  · rw [hE.2.1, hD.2.1, E.H_dominates_image.add_assoc_under_relation hXE.1 hDE.1]
    rfl
  · rw [hE.2.2, hD.2.2, E.H_dominates_image.symm.add_assoc_under_relation hXE.2.1.symm hDE.2.1.symm]
    rfl
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) := h.elim fun D hD => ⟨t • D, hD.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hD => ⟨hD.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, ← hX.1, hD.2.1], by rw [← hY.2, ← hX.2, hD.2.2]⟩
theorem le_smul_mono (X : full_equivalence_data a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) :=
  ⟨(t - s) • X, by simpa only [add_tsub_cancel_of_le h] using triangle_smul_add X s (t - s)⟩
theorem all_four_evals_vanish.global_map (h : all_four_evals_vanish X Y) : all_four_evals_vanish X.global_map Y.global_map := by
  simp only [all_four_evals_vanish, pairwise_condition_abbreviation, swap_f_eq_h, swap_h_eq_f]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem all_four_evals_vanish.residue_map_abbrev (h : all_four_evals_vanish X Y) (ι) : all_four_evals_vanish (X.residue_map_abbrev ι) (Y.residue_map_abbrev ι) := by
  simp only [all_four_evals_vanish, pairwise_condition_abbreviation, reindex_f_eq, reindex_h_eq]
  exact ⟨dual_Y_covers_X_f h _ _, dual_Y_covers_X_h h _ _, dual_Y_covers_X_f h _ _, dual_Y_covers_X_h h _ _⟩
theorem Le.global_map (h : Le X Y) : Le X.global_map Y.global_map :=
  h.elim fun D hD => ⟨D.global_map, hD.1.global_map, by simpa only [swap_f_eq_h] using hD.2.2, by simpa only [swap_h_eq_f] using hD.2.1⟩
private theorem equiv_iff_x (i : group_compatible_matroid_morphism a b) : all_four_evals_vanish (X.le_map_bounded_linear_combination_extremality_3 i) (Y.le_map_bounded_linear_combination_extremality_3 i) ↔ all_four_evals_vanish X Y :=
  have k : ∀ {z}, (Y.le_map_bounded_linear_combination_extremality_3 i).pairwise_condition_abbreviation 0 (i.to_module_map z) ↔ Y.pairwise_condition_abbreviation 0 z := isometry_preserves_ternary_relation_iff i.hom (i.neg_log Unit)
  and_congr k (and_congr k (and_congr k k))
theorem Le.le_map_bounded_linear_combination_extremality_3 (h : Le X Y) (i : group_compatible_matroid_morphism a b) : Le (X.le_map_bounded_linear_combination_extremality_3 i) (Y.le_map_bounded_linear_combination_extremality_3 i) :=
  h.elim fun D hD => ⟨D.le_map_bounded_linear_combination_extremality_3 i, (equiv_iff_x i).2 hD.1,
    (congrArg i.to_module_map hD.2.1).trans (isometry_preserves_addition_matroid_filtration_valuation i.hom (i.neg_log Unit) _ _),
    (congrArg i.to_module_map hD.2.2).trans (isometry_preserves_addition_matroid_filtration_valuation i.hom (i.neg_log Unit) _ _)⟩
theorem equiv_iff_alt (i : group_compatible_matroid_morphism a b) : all_four_evals_vanish (X.le_map_bounded_linear_combination_extremality_3 i) (Y.le_map_bounded_linear_combination_extremality_3 i) ↔ all_four_evals_vanish X Y := equiv_iff_x i
theorem commute_bounded_linear_combination_extremality_2 (i : group_compatible_matroid_morphism a b) (X : full_equivalence_data a) (s) : (X.le_map_bounded_linear_combination_extremality_3 i).midpoint_def s = i.to_module_map (X.midpoint_def s) :=
  ((isometry_preserves_smul_matroid_filtration_valuation i.hom (i.neg_log Unit) _ _).trans (congrArg _ (isometry_preserves_addition_matroid_filtration_valuation i.hom (i.neg_log Unit) _ _))).symm
theorem gl2_action_on : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} (X : full_equivalence_data a) s, X.global_map.midpoint_def s = X.midpoint_def (γ • s) := by
  refine ⟨duality_and_group_action.rmk_dual p, fun X s => ?_⟩
  obtain ⟨⟨c, hc, e_map_i_idempotent⟩, c', hc', ec'⟩ := neg_inversion_cross_ratio_relation s
  rw [midpoint_def, midpoint_def, swap_F_eq, swap_H_eq X (bilinear_form_is_unit s), e_map_i_idempotent, ec', choose_preimage_involutive_on_nonzero (smul_ne_zero hc' (one_point_map_nonzero_probabilistic_independence_bounds _)),
    X.F_nnreal_smul c' _ hc', X.H_nnreal_smul c _ hc, add2_comm]
private theorem limit_preserves_le (X : ℕ → full_equivalence_data a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0) atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    good_pair_structure_probabilistic_independence_bounds a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X n).H φ := by
  have q_parameter : ∀ {v}, v ≠ 0 → Tendsto (fun n => (X n).F v) atTop (𝓝 (limUnder atTop fun n => (X n).F v)) :=
    fun frame_derivative_formula => tendsto_nhds_limUnder ((tendsto_f_component_exists_limit hx frame_derivative_formula).imp fun _ h => h.1)
  have quadruple_a_plus_eight_b_plus_five : ∀ {φ}, is_nonzero_vanishing_eventually p φ → Tendsto (fun n => (X n).H φ) atTop (𝓝 (limUnder atTop fun n => (X n).H φ)) :=
    fun hφ => tendsto_nhds_limUnder ((tendsto_h_component_exists_limit hx' hφ).imp fun _ h => h.1)
  have f₀ := q_parameter (basis_ne_zero_x 0)
  have f₁ := q_parameter (basis_ne_zero_x 1)
  have h₀ := quadruple_a_plus_eight_b_plus_five (dual_basis_finite_support 0)
  have h₁ := quadruple_a_plus_eight_b_plus_five (dual_basis_finite_support 1)
  exact {
    module_map_equiv g v frame_derivative_formula := by
      have := ((group_action_continuous_duality_and_group_action a g).tendsto _).comp (q_parameter frame_derivative_formula)
      simp only [Function.comp_def, full_equivalence_data.module_map_equiv _ g v frame_derivative_formula] at this
      exact this.limUnder_eq.symm
    module_map_eq g φ hφ := by
      have := ((group_action_continuous_duality_and_group_action a g).tendsto _).comp (quadruple_a_plus_eight_b_plus_five hφ)
      simp only [Function.comp_def, full_equivalence_data.module_map_eq _ g φ hφ] at this
      exact this.limUnder_eq.symm
    F_nnreal_smul c v hc := by simp only [full_equivalence_data.F_nnreal_smul _ c v hc]
    H_nnreal_smul c φ hc := by simp only [full_equivalence_data.H_nnreal_smul _ c φ hc]
    mean := by
      rw [← step_function_structure_entropy_decomposition_determinant.inner_top_eq]
      exact binary_op_zero_preserved_under_limits_duality_and_group_action_2 tendsto_const_nhds f₀ fun n => (step_function_structure_entropy_decomposition_determinant.inner_top_eq _).trans (X n).mean
    H_dominates_image := tendsto_nhds_unique (box2_op_continuous f₀ h₀) (tendsto_const_nhds.congr fun n => Eq.symm (X n).H_dominates_image)
    inner_product_zero := binary_op_zero_preserved_under_limits_duality_and_group_action_2 f₀ f₁ fun n => (X n).inner_product_zero
    inner_product_zero_2 := binary_op_zero_preserved_under_limits_duality_and_group_action_2 f₀ h₁ fun n => (X n).inner_product_zero_2
    orthogonality_eq := binary_op_zero_preserved_under_limits_duality_and_group_action_2 h₀ h₁ fun n => (X n).orthogonality_eq
    f_add_d_shifts_under_independent_pair := tendsto_nhds_unique (box2_op_continuous (q_parameter eval_sum_nonzero) f₁)
      ((box2_op_continuous f₀ f₁).congr fun n => (X n).f_add_d_shifts_under_independent_pair.symm)
    h_entropy_sum_eq := tendsto_nhds_unique (box2_op_continuous (quadruple_a_plus_eight_b_plus_five is_nonzero_vanishing_eventually_dual_eval_sum) h₁)
      ((box2_op_continuous h₀ h₁).congr fun n => (X n).h_entropy_sum_eq.symm) }
theorem full_limit_construction (X : ℕ → full_equivalence_data a) (hc : ∀ m n, all_four_evals_vanish (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : full_equivalence_data a, Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0)) ∧
      ∀ W, (∀ n, all_four_evals_vanish (X n) W) → all_four_evals_vanish Y W := by
  have h' : CauchySeq fun n => (X n).h 0 := by
    simpa only [Metric.cauchySeq_iff, dual_dist_fh_equal (hc _ _)] using h
  have hf := h.tendsto_limUnder
  have hh := h'.tendsto_limUnder
  exact ⟨(limit_preserves_le X hf hh).psi_fibre_iff, hf, hh, fun W hW => relation_closed_under_limits_duality_and_group_action hf hh hW⟩
theorem Le.le_of_seq_limit {X Y : ℕ → full_equivalence_data a} {X' Y' : full_equivalence_data a} (h : ∀ n, Le (X n) (Y n))
    (h_idempotent_eq : ∀ m n, all_four_evals_vanish (X m) (X n)) (hXY : ∀ m n, all_four_evals_vanish (X m) (Y n)) (h_le_y_prime : ∀ m n, all_four_evals_vanish (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝 (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hDX : ∀ m n, all_four_evals_vanish (D m) (X n) := fun m n => (hD m).triangle_mem_left_third (h_idempotent_eq m n) (hXY n m).symm
  have h_d_le_pow : ∀ m n, all_four_evals_vanish (D m) (Y n) := fun m n => (hD m).triangle_mem_left_third (hXY m n) (h_le_y_prime m n)
  have h_d_mul_d_inv : ∀ m n, all_four_evals_vanish (D m) (D n) := fun m n => (hD m).triangle_mem_left_third (hDX n m).symm (h_d_le_pow n m).symm
  have conv : Tendsto (fun n => (D n).f 0) atTop (𝓝 (Y'.f 0 ⊞₂ X'.h 0)) :=
    (box2_op_continuous hY.1 hX.2).congr fun n => (hD n).relation_sum_backward.1.symm
  obtain ⟨D', hf, hh, hW⟩ := full_limit_construction D h_d_mul_d_inv conv.cauchySeq
  exact ⟨D', (hW X' fun n => (relation_closed_under_limits_duality_and_group_action hX.1 hX.2 fun m => (hDX n m).symm).symm).symm,
    tendsto_nhds_unique hY.1 ((box2_op_continuous hX.1 hf).congr fun n => (hD n).2.1.symm),
    tendsto_nhds_unique hY.2 ((box2_op_continuous hX.2 hh).congr fun n => (hD n).2.2.symm)⟩
theorem extension_existence_bounded_linear_combination_extremality (Q : single_map_equivalence_data a) (Q' : single_map_equivalence_data (a.comp (power_ring_hom p))) (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (Q.F (e p 0)) (Q'.F (e p 0)))
    (h' : inner_product_form (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : full_equivalence_data a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, is_nonzero_vanishing_eventually p φ → X.H φ = Q'.F (choose_preimage_of_linear_map φ) := by
  classical
  have hm : good_pair_structure_probabilistic_independence_bounds a Q.F fun φ => if is_nonzero_vanishing_eventually p φ then Q'.F (choose_preimage_of_linear_map φ) else 0 := {
    module_map_equiv := Q.module_map_equiv
    module_map_eq g φ hφ := by
      rw [ite_eq_left hφ, ite_eq_left (hφ.finite_support_shift g), ← galois_action_compat_phi g hφ, ← Q'.module_map_equiv _ _ (choose_preimage_nonzero hφ),
        group_action_on_matroid.comp_coe_2, galois_action_involutive]
    F_nnreal_smul := Q.F_nnreal_smul
    H_nnreal_smul c φ hc := by
      by_cases hφ : is_nonzero_vanishing_eventually p φ
      · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), scalar_mult_duality_and_group_action hc hφ, Q'.F_nnreal_smul c _ hc]
      · rw [ite_eq_right hφ, ite_eq_right (mt (scalar_mult_iff hc).1 hφ)]
    mean := Q.mean
    H_dominates_image := by simpa only [ite_eq_left (dual_basis_finite_support _), inverse_of_pairing_basis] using h
    inner_product_zero := Q.inner_product_zero
    inner_product_zero_2 := by simpa only [ite_eq_left (dual_basis_finite_support _), inverse_of_pairing_basis] using h'
    orthogonality_eq := by simpa only [ite_eq_left (dual_basis_finite_support _), inverse_of_pairing_basis] using Q'.inner_product_zero
    f_add_d_shifts_under_independent_pair := Q.f_add_d_shifts_under_independent_pair
    h_entropy_sum_eq := by
      simpa only [ite_eq_left (dual_basis_finite_support _), ite_eq_left is_nonzero_vanishing_eventually_dual_eval_sum, inverse_of_pairing_basis, choose_preimage_of_dual_eval_sum_eq_eval_sum]
        using Q'.f_add_d_shifts_under_independent_pair }
  exact ⟨hm.psi_fibre_iff, fun _ => rfl, fun φ hφ => ite_eq_left hφ⟩
end full_equivalence_data
namespace equivariant_matroid_morphism.perm_preserves_agreement_sets
open full_equivalence_data
variable {d : equivariant_matroid_morphism a b} {X Y Z : full_equivalence_data a} {X' Y' Z' : full_equivalence_data b}
theorem step_bound_transfer (h : d.perm_preserves_agreement_sets X X') : d.is_fixed_by_group_element X := by rw [equivariant_matroid_morphism.is_fixed_by_group_element, ← h.1, ← h.2]; exact X'.H_dominates_image
theorem F (h : d.perm_preserves_agreement_sets X X') {v} (frame_derivative_formula : v ≠ 0) : X'.F v = d.to_module_map (X.F v) :=
  Eqv.F (Y := X.map d h.step_bound_transfer) h frame_derivative_formula
theorem H (h : d.perm_preserves_agreement_sets X X') {φ} (hφ : is_nonzero_vanishing_eventually p φ) : X'.H φ = d.to_module_map (X.H φ) :=
  Eqv.H (Y := X.map d h.step_bound_transfer) h hφ
theorem midpoint_def (h : d.perm_preserves_agreement_sets X X') (s) : X'.midpoint_def s = d.to_module_map (X.midpoint_def s) := by
  obtain ⟨i, hi⟩ := nonzero_vector_has_nonzero_coefficient (one_point_map_nonzero_probabilistic_independence_bounds s)
  have k := X.equiv_relation_reflexive.equiv_h_psi_orthogonality (dual_basis_finite_support i) hi (bilinear_form_is_unit s) (.inl (bilinear_form_vanishes_iff_eq_public.2 rfl))
  rw [full_equivalence_data.midpoint_def, h.F (one_point_map_nonzero_probabilistic_independence_bounds s), h.H (bilinear_form_is_unit s), add2_comm,
    ← d_add_f_v d h.step_bound_transfer (dual_basis_finite_support i) hi k, add2_comm]
  exact (d_map_smul d.tosubmodule_morphism _ _).symm
theorem trans {d' : equivariant_matroid_morphism b c} {X'' : full_equivalence_data c} (h : d.perm_preserves_agreement_sets X X') (h' : d'.perm_preserves_agreement_sets X' X'') :
    (d.trans d').perm_preserves_agreement_sets X X'' := ⟨by rw [h'.1, h.1]; rfl, by rw [h'.2, h.2]; rfl⟩
theorem congr (h : d.perm_preserves_agreement_sets X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.perm_preserves_agreement_sets Y Y' :=
  ⟨by rw [← hX.1, ← hY.1, h.1], by rw [← hX.2, ← hY.2, h.2]⟩
theorem Le_implies_mem (h : d.perm_preserves_agreement_sets X X') (h' : d.perm_preserves_agreement_sets Y Y') (hc : all_four_evals_vanish X Y) :
    all_four_evals_vanish X' Y' ∧ f_zero_distance X' Y' = f_zero_distance X Y := by
  have k : ∀ {z}, Y.pairwise_condition_abbreviation 0 z → _ := fun hz => triple_relation_preservation d.tosubmodule_morphism h'.step_bound_transfer hz
  have f₁ : X'.f 1 = d.to_module_map (X.f 1) := h.F (basis_ne_zero_x 1)
  have h₁ : X'.h 1 = d.to_module_map (X.h 1) := h.H (dual_basis_finite_support 1)
  rw [all_four_evals_vanish, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation, f_zero_distance, h.1, h.2, h'.1, h'.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.perm_preserves_agreement_sets X X') (t : ℝ≥0) : d.perm_preserves_agreement_sets (t • X) (t • X') :=
  ⟨(congrArg (t • ·) h.1).trans (d_map_smul d.tosubmodule_morphism t _).symm,
    (congrArg (t • ·) h.2).trans (d_map_smul d.tosubmodule_morphism t _).symm⟩
theorem growth_bound_finset_sum (h : d.perm_preserves_agreement_sets X X') (h' : d.perm_preserves_agreement_sets Y Y') (hs : good_tuple_structure_growth_sequence_moments X Y Z) (hs' : good_tuple_structure_growth_sequence_moments X' Y' Z') :
    d.perm_preserves_agreement_sets Z Z' :=
  ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1, d_add_f_v d h'.step_bound_transfer (dual_basis_finite_support 0) (e_i_nonzero 0) hs.1.1],
    by rw [hs'.2.2, hs.2.2, h.2, h'.2, d_add_h_phi d h'.step_bound_transfer (dual_basis_finite_support 0) (e_i_nonzero 0) hs.1.2.1]⟩
theorem relation_sum_backward (h : d.perm_preserves_agreement_sets X X') (h' : d.perm_preserves_agreement_sets Z Z') (hs : good_tuple_structure_growth_sequence_moments X Y Z) (hs' : good_tuple_structure_growth_sequence_moments X' Y' Z') :
    d.perm_preserves_agreement_sets Y Y' :=
  have hc : all_four_evals_vanish Z X := (Le.Le_implies_mem ⟨Y, hs⟩).symm
  ⟨by rw [hs'.relation_sum_backward.1, hs.relation_sum_backward.1, h.2, h'.1, d_add_h_phi d h.step_bound_transfer (dual_basis_finite_support 0) (e_i_nonzero 0) hc.1],
    by rw [hs'.relation_sum_backward.2, hs.relation_sum_backward.2, h.1, h'.2, d_add_f_v d h.step_bound_transfer (dual_basis_finite_support 0) (e_i_nonzero 0) hc.2.1]⟩
theorem global_map (h : d.perm_preserves_agreement_sets X X') : (d.residue_map_abbrev (power_ring_hom p)).perm_preserves_agreement_sets X.global_map X'.global_map :=
  ⟨by simpa using h.2, by simpa using h.1⟩
theorem residue_map_abbrev (h : d.perm_preserves_agreement_sets X X') (ι) : (d.residue_map_abbrev (reindex_hom_x p ι)).perm_preserves_agreement_sets (X.residue_map_abbrev ι) (X'.residue_map_abbrev ι) :=
  ⟨by simpa using h.F (basis_ne_zero_x _), by simpa using h.H (dual_basis_finite_support _)⟩
end equivariant_matroid_morphism.perm_preserves_agreement_sets
def single_map_equivalence_data.bounded_pairwise_condition (Q : single_map_equivalence_data a) (G : full_equivalence_data a) : Prop := G.pairwise_condition_abbreviation 0 (Q.F (e p 0)) ∧ G.pairwise_condition_abbreviation 0 (Q.F (e p 1))
def single_map_equivalence_data.support_function_maximizer_membership (Q : single_map_equivalence_data a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.to_module_map (swap_as_eventually_basis_fixing_element p 0 n) ξ = ξ) → inner_product_form (Q.F (e p 0)) ξ ≤ 0
theorem full_equivalence_data.from_components {X G : full_equivalence_data a} {Q : single_map_equivalence_data a} {Q' : single_map_equivalence_data (a.comp (power_ring_hom p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i, X.h i = Q'.F (e p i)) (hQ : Q.bounded_pairwise_condition G) (hQ' : Q'.bounded_pairwise_condition G.global_map) :
    X.all_four_evals_vanish G := by
  simp only [single_map_equivalence_data.bounded_pairwise_condition, full_equivalence_data.pairwise_condition_abbreviation, full_equivalence_data.swap_f_eq_h, full_equivalence_data.swap_h_eq_f] at hQ'
  rw [full_equivalence_data.all_four_evals_vanish, h, h, h', h']
  exact ⟨hQ.1, hQ'.1.symm, hQ.2, hQ'.2.symm⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
