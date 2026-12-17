module
public import Proofs.field_pair_relation
public import Proofs.galois_covering_bound
public import Proofs.weighted_entropy_sections
import Proofs.midpoint_variance_bounds
import Proofs.witt_vector_rat_approx
import Proofs.step_membership_equiv
import Proofs.lattice_projection_approx
import Proofs.galois_approximation_isometry
import Proofs.field_isometry_surjection
import Proofs.field_galois_approximation_lipschitz
import Proofs.zmod_lift_equidistribution
import Proofs.equidistribution_independence
import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.entropy_independence_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem entropy_bound_for_independent_family (p : transcendental_witness L) {Γ₁ : Type} {W₁ : saturation_set → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, saturation_set → Θ α} (hV : proper_analytic_action_data fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : is_nonpositive_on_special_set Λ) (h_period_pair : probabilistic_independence_bounds.stabilizer_of_coloring W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, saturation_set → Γ α} (hE : ∀ α, measurable_wrt (E α) W₁) (h_eisenstein_data : mutually_independent E) (s : κ → ℝ≥0) :
    (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (Λ ⊞₂ gamma_condition w.W fun o α => V α o)
        ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W (fun α => pair_height_add (E α) (V α)) s)) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b Λ ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W (fun α => pair_height_add (E α) (V α)) s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  classical
  haveI : w.W.IsDense := Ext.is_dense_field_ext w.tomasking_structure.toExt
  set z := additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W (fun α => pair_height_add (E α) (V α)) s with hz
  obtain ⟨B, h_prod_eq_one, h_field_membership_2⟩ := proper_analytic_action_data.dep_surjective_index hV hVW
  have htop : B.top w.W = gamma_condition w.W (fun o α => V α o) := partition_block.Is.top (W := w.W) h_prod_eq_one
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top w.W) (B.neg_2 w.W) := main_existence_theorem.field_pair_satisfies_condition w.tomasking_structure B
  have hsum' : B.neg_2 w.W ⊞₂ B.top w.W = 0 := by rw [op_commutativity]; exact h_le_two_s_minus_t
  have h_field_surj_onto : field_surj_onto w.tomasking_structure (B.top w.W) := htop ▸ loc_implies_property h_prod_eq_one.unit_avoidance_subset
  have bounded_transfer_neg : field_surj_onto w.tomasking_structure (B.neg_2 w.W) := element_of_type_B_satisfies_property B
  have top_nonneg : (B.top w.W).step_mean = 0 := h_field_surj_onto.F_map_mean_zero
  have h_step_mean_zero_5 : (B.neg_2 w.W).step_mean = 0 := bounded_transfer_neg.F_map_mean_zero
  have h_condition_4 := main_existence_theorem.admissibility_of w.tomasking_structure B hΛ (stabilizer_of_coloring.identity_lift_in_equivalence_class (W := w.W) h_period_pair h_field_membership_2)
  have hx0 : (Λ ⊞₂ B.top w.W).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hΛ.step_mean, top_nonneg, add_zero]
  have hxk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) (Λ ⊞₂ B.top w.W) :=
    main_existence_theorem.field_pair_closed_under_addition w.tomasking_structure B h_condition_4.1 (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_point_n h_le_two_s_minus_t)
  have hip : fin_sum_inclusion (Λ ⊞₂ B.top w.W) (B.neg_2 w.W) + fin_sum_inclusion (Λ ⊞₂ B.top w.W) (B.top w.W) = 0 := by
    have := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence h_le_two_s_minus_t _).1 hxk; linarith
  have diophantine_approximation_property_holds_integral_extension_automorphism := bilinear_subadditivity_from_orthogonality (w.valuation_subring_from_prime_ideal_valuation_galois_descent p) (x := Λ ⊞₂ B.top w.W) hx0 h_step_mean_zero_5 top_nonneg hsum'
    (bounded_transfer_neg.scaled_distance_on_predicate_elements (field_isometry_holds _) p h_field_surj_onto) hip (lattice_point_approximation.projection_kills_element (w.valuation_subring_from_prime_ideal_valuation_galois_descent p) z)
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.between_add_n_identity h_le_two_s_minus_t h_condition_4.1] at diophantine_approximation_property_holds_integral_extension_automorphism
  have valuation_bound_6 : ∀ α, Loc (E α) := fun α => hW₁.pair_relation_base (hE α)
  have h_sum_elim_eq : ∀ α, measurable_wrt (V α) (fun o α => V α o) := fun α o o' h => congrFun h α
  have h_reflect_subset : ∀ α, Loc (V α) := fun α => hV.1.pair_relation_base (h_sum_elim_eq α)
  have norm_nonneg_z : z.step_mean = 0 := by
    rw [hz, additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3, sum_component_equals_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, (loc_implies_property (h := w.tomasking_structure) ((valuation_bound_6 α).pair_height_add (h_reflect_subset α))).F_map_mean_zero, mul_zero]
  have hb := equivariant_group_action_distance.distance_bound_by_bilinear_form w.tomasking_structure p (B.neg_2 w.W) z
  rw [zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_5, zero_component_implies_identity_additive_combinatorics_sieve norm_nonneg_z] at hb
  have h_lift_preserves_pair : ∀ α, -Real.log (Fintype.card (Θ α)) ≤ fin_sum_inclusion (B.neg_2 w.W) (gamma_condition w.W (pair_height_add (E α) (V α))) := by
    intro α
    have hind : Indep (E α) (V α) := hVW.symm.mono (hE α) (h_sum_elim_eq α)
    rw [(indep_pair_map_add_and_orthogonal (W := w.W) hind).1]
    have h1 := additive_pairing (B.neg_2 w.W) (gamma_condition w.W (E α)) (gamma_condition w.W (V α))
    have order_k_property : fin_sum_inclusion (B.neg_2 w.W) (gamma_condition w.W (E α)) = 0 :=
      (main_existence_theorem.admissibility_of w.tomasking_structure B (loc_implies_property (valuation_bound_6 α)).valid_implies_well_formed
        (stabilizer_of_coloring.identity_lift_in_equivalence_class (W := w.W) ((W_Z_satisfies_predicate (W := w.W) (valuation_bound_6 α)).mono (hE α)) h_field_membership_2)).2.2
    have h_k_upper_2 := main_existence_theorem.field_pair_implies_relation w.tomasking_structure B (modular_pair_constructions.is_implies_measurable (W := w.W) h_prod_eq_one ((W_Z_satisfies_predicate (W := w.W) (h_reflect_subset α)).mono (h_sum_elim_eq α)))
    have hVs := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence h_le_two_s_minus_t _).1 h_k_upper_2
    have h_good_limit_2 : fin_sum_inclusion (gamma_condition w.W (V α)) (B.top w.W) = H (V α) := by
      rw [hermitian_trace_form_symmetric, htop]; exact inner_W_eq_H hV.1 (h_sum_elim_eq α)
    have hH := additive_combinatorics_sieve.entropy_upper_bound_log_card (h_reflect_subset α)
    rw [hermitian_trace_form_symmetric (B.neg_2 w.W) (gamma_condition w.W (V α))] at h1
    linarith
  have diag_conjugator_low_eigenvalue : -(∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α))) ≤ fin_sum_inclusion (B.neg_2 w.W) z := by
    refine le_trans ?_ (probabilistic_independence_bounds.pairing_finset_sum (B.neg_2 w.W) Finset.univ _)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [inner_smul_right_normed_cone_structure]
    have := mul_le_mul_of_nonneg_left (h_lift_preserves_pair α) (NNReal.coe_nonneg (s α))
    linarith
  rw [← htop]
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.entropy_independence_bounds
