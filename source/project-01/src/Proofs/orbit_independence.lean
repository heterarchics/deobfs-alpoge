import Proofs.sieve_height_bounds
import Proofs.congruence_renaming
import Proofs.automorphic_independence
import Proofs.normed_cone_structure_laws
import Proofs.geodesic_convexity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds (computable_pair_computable_function_closure_5_2 vector_disagreement_negligible)

namespace orbit_distance_bound
variable {Γ : Type}
theorem indep_quadruple_rearrangement {E₁ E₂ E₃ E₄ : product_finite_type → Γ} (h : Indep (computable_pair_computable_function_closure_5_2 E₄ E₃) (computable_pair_computable_function_closure_5_2 E₂ E₁)) (h_indep_e4_e3 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : vector_disagreement_negligible E₃ E₁) : vector_disagreement_negligible (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 E₄ E₃) (computable_pair_computable_function_closure_5_2 E₂ E₁)) (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 E₄ E₁) (computable_pair_computable_function_closure_5_2 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, probability_x (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      probability_x (fun ω => E₄ ω = a) * probability_x (fun ω => E₁ ω = b) * (probability_x (fun ω => E₂ ω = c) * probability_x fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, h_indep_e4_e3.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_ ((all a d c b).symm.trans (probabilistic_independence_bounds.independent_family_measure.prob_congr_modular_update_probability_2 fun ω => by tauto)))
  ring

theorem action_inv_cancel (g : exists_renaming_subgroup) (E : product_finite_type → Γ) : loc_rename g⁻¹ (loc_rename g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end orbit_distance_bound
open orbit_distance_bound

theorem orbit_distance_bound_instance : orbit_distance_bound_alias_sieve_bilinear_intersection_axioms_2 := by
  intro K _ W Γ E x δ loc fix lift_to_QD
  have equiv_centers : ∀ a b : exists_renaming_subgroup, loc_rename a E = loc_rename b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (loc_rename b⁻¹) e).trans (action_inv_cancel b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have reduced_matrix_construction : ∀ a b : exists_renaming_subgroup, Indep (loc_rename a E) (loc_rename b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.loc_rename b⁻¹
    rw [action_inv_cancel] at h'
    have := lift_to_QD (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := probabilistic_independence_bounds.independent_family_measure.loc_common_support loc (loc.loc_rename h)
    obtain ⟨g, I', disjoint_spans_preserved, depends_on_union_smul⟩ := probabilistic_independence_bounds.exists_disjoint_renaming I ∅
    rw [Finset.union_empty] at disjoint_spans_preserved
    have hg := depends_on_union_smul.depends_on_renaming_transfer (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := lift_to_QD g (probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds hg hE disjoint_spans_preserved)
    have d₂ := reduced_matrix_construction g h (probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds hg hh disjoint_spans_preserved)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (computable_pair_computable_function_closure_5_2 (loc_rename (g' * g) E) (loc_rename g' E)) (computable_pair_computable_function_closure_5_2 (loc_rename g E) E) := h
    have h_dist_bound : dist x (g' • x) ≤ δ :=
      lift_to_QD g' (h'.mono (probabilistic_independence_bounds.independent_family_measure.relation_right_projection _ _) (probabilistic_independence_bounds.independent_family_measure.relation_right_projection _ _))
    have dist_bound_2 : dist (g • x) ((g' * g) • x) ≤ δ :=
      reduced_matrix_construction _ g (h'.mono (probabilistic_independence_bounds.independent_family_measure.relation_left_projection _ _) (probabilistic_independence_bounds.independent_family_measure.relation_left_projection _ _))
    obtain ⟨γ, hγ⟩ := probabilistic_independence_bounds.conj' (h'.1.computable_pair_computable_function_closure_5_2 h'.2.1) (((loc.loc_rename (g' * g)).computable_pair_computable_function_closure_5_2 loc).computable_pair_computable_function_closure_5_2 ((loc.loc_rename g).computable_pair_computable_function_closure_5_2 (loc.loc_rename g')))
      (indep_quadruple_rearrangement h' (h₂₁.loc_rename g') h₂₁ (probabilistic_independence_bounds.independent_family_measure.local_transform_preserves_independence loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (equiv_centers _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans (equiv_centers _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := equiv_centers _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : exists_renaming_subgroup) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.action_preserves_addition_admissible_group_action
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (shift_isometry _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((shift_isometry _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans h_dist_bound
    have q := product_upper_set (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
