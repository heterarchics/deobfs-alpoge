module
public import Proofs.field_pair_relation_properties
public import Proofs.rational_approx_covering
public import Proofs.weighted_entropy_defs
import Proofs.cat0_midpoint_bounds
import Proofs.rat_approximation_structure
import Proofs.step_membership_equivariance
import Proofs.lattice_projection_approximation
import Proofs.isometry_predicate_property
import Proofs.field_isometry_condition
import Proofs.galois_approximation_lipschitz
import Proofs.zmod_lift_independence
import Proofs.equidistribution_independence
import Proofs.kernel_equivariance_local

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.entropy_independence_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem entropy_bound_for_independent_family (p : place_type_measure_minkowski_constructions L) {Γ₁ : Type} {W₁ : product_finite_type → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, product_finite_type → Θ α} (hV : uniform_random_variable fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : is_nonpositive_on_special_set Λ) (h_period_pair : probabilistic_independence_bounds.stabilizer_of_coloring W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, product_finite_type → Γ α} (hE : ∀ α, measurable_wrt (E α) W₁) (h_eisenstein_data : mutually_independent E) (s : κ → ℝ≥0) :
    (w.pair_equiv_fin_mul p).b (Λ ⊞₂ kernel_quotient_path_construction w.W fun o α => V α o)
        ((w.pair_equiv_fin_mul p).base_point (additive_combinatorics_sieve.matrix_patch w.W (fun α => shifted_pair (E α) (V α)) s)) ≤
      (w.pair_equiv_fin_mul p).b Λ ((w.pair_equiv_fin_mul p).base_point (additive_combinatorics_sieve.matrix_patch w.W (fun α => shifted_pair (E α) (V α)) s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  classical
  haveI : w.W.IsDense := Ext.is_dense_field_ext w.tomasking_structure.toExt
  set z := additive_combinatorics_sieve.matrix_patch w.W (fun α => shifted_pair (E α) (V α)) s with hz
  obtain ⟨B, h_prod_eq_one, h_field_membership_2⟩ := uniform_random_variable.indep_implies_exists_basis hV hVW
  have htop : B.top w.W = kernel_quotient_path_construction w.W (fun o α => V α o) := partition_block.Is.top (W := w.W) h_prod_eq_one
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top w.W) (B.tag_negate w.W) := main_existence_theorem.field_pair_satisfies_condition w.tomasking_structure B
  have hsum' : B.tag_negate w.W ⊞₂ B.top w.W = 0 := by rw [op_commutativity]; exact h_le_two_s_minus_t
  have h_field_surj_onto : field_surj_onto w.tomasking_structure (B.top w.W) := htop ▸ to_is_integral h_prod_eq_one.depends_on
  have bounded_transfer_neg : field_surj_onto w.tomasking_structure (B.tag_negate w.W) := element_of_type_B_satisfies_property B
  have top_nonneg : (B.top w.W).step_mean = 0 := h_field_surj_onto.F_map_mean_zero
  have h_step_mean_zero_8 : (B.tag_negate w.W).step_mean = 0 := bounded_transfer_neg.F_map_mean_zero
  have h_condition_6 := main_existence_theorem.admissibility_of w.tomasking_structure B hΛ (stabilizer_of_coloring.sqrt_2 (W := w.W) h_period_pair h_field_membership_2)
  have hx0 : (Λ ⊞₂ B.top w.W).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hΛ.step_mean, top_nonneg, add_zero]
  have hxk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (Λ ⊞₂ B.top w.W) :=
    main_existence_theorem.field_pair_closed_under_addition w.tomasking_structure B h_condition_6.1 (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_point_n h_le_two_s_minus_t)
  have hip : inner_product_form (Λ ⊞₂ B.top w.W) (B.tag_negate w.W) + inner_product_form (Λ ⊞₂ B.top w.W) (B.top w.W) = 0 := by
    have := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization h_le_two_s_minus_t _).1 hxk; linarith
  have diophantine_approximation_property_holds_integral_extension_auto := coboundary_measure_closed_under_box_sum (w.pair_equiv_fin_mul p) (x := Λ ⊞₂ B.top w.W) hx0 h_step_mean_zero_8 top_nonneg hsum'
    (bounded_transfer_neg.pl_scaled_distance_identity (field_isometry_holds _) p h_field_surj_onto) hip (lattice_point_approximation.projection_kills_element (w.pair_equiv_fin_mul p) z)
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.between_add_n_identity h_le_two_s_minus_t h_condition_6.1] at diophantine_approximation_property_holds_integral_extension_auto
  have valuation_bound_7 : ∀ α, Loc (E α) := fun α => hW₁.pair_relation_base (hE α)
  have h_sum_elim_eq : ∀ α, measurable_wrt (V α) (fun o α => V α o) := fun α o o' h => congrFun h α
  have h_reflect_subset : ∀ α, Loc (V α) := fun α => hV.1.pair_relation_base (h_sum_elim_eq α)
  have norm_nonneg_z : z.step_mean = 0 := by
    rw [hz, additive_combinatorics_sieve.matrix_patch, sum_zero_mean]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (to_is_integral (h := w.tomasking_structure) ((valuation_bound_7 α).shifted_pair (h_reflect_subset α))).F_map_mean_zero, mul_zero]
  have hb := equivariant_group_action_distance.distance_bound_by_bilinear_form w.tomasking_structure p (B.tag_negate w.W) z
  rw [zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_8, zero_component_implies_identity_additive_combinatorics_sieve norm_nonneg_z] at hb
  have h_lift_preserves_pair : ∀ α, -Real.log (Fintype.card (Θ α)) ≤ inner_product_form (B.tag_negate w.W) (kernel_quotient_path_construction w.W (shifted_pair (E α) (V α))) := by
    intro α
    have hind : Indep (E α) (V α) := hVW.symm.mono (hE α) (h_sum_elim_eq α)
    rw [(indep_pair_map_add_and_orthogonal (W := w.W) hind).1]
    have h1 := additive_pairing (B.tag_negate w.W) (kernel_quotient_path_construction w.W (E α)) (kernel_quotient_path_construction w.W (V α))
    have order_k_property : inner_product_form (B.tag_negate w.W) (kernel_quotient_path_construction w.W (E α)) = 0 :=
      (main_existence_theorem.admissibility_of w.tomasking_structure B (to_is_integral (valuation_bound_7 α)).apply_satisfies
        (stabilizer_of_coloring.sqrt_2 (W := w.W) ((W_Z_satisfies_predicate (W := w.W) (valuation_bound_7 α)).mono (hE α)) h_field_membership_2)).2.2
    have h_k_upper_2 := main_existence_theorem.field_pair_implies_relation w.tomasking_structure B (modular_pair_constructions.is_implies_measurable (W := w.W) h_prod_eq_one ((W_Z_satisfies_predicate (W := w.W) (h_reflect_subset α)).mono (h_sum_elim_eq α)))
    have hVs := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization h_le_two_s_minus_t _).1 h_k_upper_2
    have h_good_limit_2 : inner_product_form (kernel_quotient_path_construction w.W (V α)) (B.top w.W) = H (V α) := by
      rw [inner_symm_normed_cone_structure, htop]; exact inner_W_eq_H hV.1 (h_sum_elim_eq α)
    have hH := additive_combinatorics_sieve.entropy_upper_bound_log_card (h_reflect_subset α)
    rw [inner_symm_normed_cone_structure (B.tag_negate w.W) (kernel_quotient_path_construction w.W (V α))] at h1
    linarith
  have ideal_restriction_norm_bound : -(∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α))) ≤ inner_product_form (B.tag_negate w.W) z := by
    refine le_trans ?_ (probabilistic_independence_bounds.pairing_finset_sum (B.tag_negate w.W) Finset.univ _)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [inner_smul_right_normed_cone_structure]
    have := mul_le_mul_of_nonneg_left (h_lift_preserves_pair α) (NNReal.coe_nonneg (s α))
    linarith
  rw [← htop]
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.entropy_independence_bounds
