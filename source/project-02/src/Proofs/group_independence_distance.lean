import Proofs.orbit_independence
import Proofs.unit_determinant_dependence

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space orbit_distance_bound
open entropy_decomposition_determinant.probabilistic_independence_bounds (prod_mk_2 coordinate_projection_probabilistic_independence_bounds)
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (relation_left_projection relation_right_projection measurable_self)

theorem group_independence_to_distance_bound : group_independence_implies_distance_bound := by
  intro exchange K _ W Γ E I₀ x δ ind fix lift_to_QD
  classical
  have loc := ind.1
  have T_r_determine_point : ∀ a b : exists_renaming_subgroup, is_fixed_by_group_element I₀ a → is_fixed_by_group_element I₀ b → loc_rename a E = loc_rename b E → a • x = b • x := fun a b scaled_la_minus_delta index_degree e => by
    have := fix (b⁻¹ * a) (index_degree.one_inv_x.mul scaled_la_minus_delta) ((congrArg (loc_rename b⁻¹) e).trans (action_inv_cancel b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have union_translated_tiles : ∀ a b : exists_renaming_subgroup, is_fixed_by_group_element I₀ a → is_fixed_by_group_element I₀ b → Indep (loc_rename a E) (prod_mk_2 (loc_rename b E) (coordinate_projection_probabilistic_independence_bounds I₀)) →
      dist (b • x) (a • x) ≤ δ := fun a b scaled_la_minus_delta index_degree h => by
    have h' : Indep (loc_rename (b⁻¹ * a) E) (prod_mk_2 (loc_rename b⁻¹ (loc_rename b E)) (loc_rename b⁻¹ (coordinate_projection_probabilistic_independence_bounds I₀))) := h.loc_rename b⁻¹
    rw [action_inv_cancel, index_degree.one_inv_x] at h'
    have := lift_to_QD (b⁻¹ * a) (index_degree.one_inv_x.mul scaled_la_minus_delta) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h uniform_zero_bound => ?_, fun g g' bilinear_form_g_invariance invariance_proof h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := probabilistic_independence_bounds.independent_family_measure.loc_common_support loc (loc.loc_rename h)
    obtain ⟨g, I', disjoint_spans_preserved, depends_on_union_smul⟩ := probabilistic_independence_bounds.exists_disjoint_renaming (I \ I₀) I₀
    rw [Finset.disjoint_union_right] at disjoint_spans_preserved
    have sub : (I : Set pair_index_type_entropy_decomposition_determinant) ⊆ (I₀ ∪ I \ I₀ : Finset pair_index_type_entropy_decomposition_determinant) :=
      Finset.coe_subset.2 fun n hn => by
        rw [Finset.union_sdiff_self_eq_union]
        exact Finset.mem_union_right _ hn
    obtain ⟨bilinear_form_g_invariance, free⟩ := exchange E I₀ _ I' g (Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, disjoint_spans_preserved.2.symm⟩) disjoint_spans_preserved.1
      (hE.mono sub) depends_on_union_smul ind
    have copy : ∀ E' : product_finite_type → Γ, DependsOn E' (I : Set pair_index_type_entropy_decomposition_determinant) → Indep (loc_rename g E) (prod_mk_2 E' (coordinate_projection_probabilistic_independence_bounds I₀)) := fun E' d =>
      free.mono (measurable_self _) fun _ _ e => Prod.ext (depends_on_subset (d.mono sub) _ _ e) (depends_on_subset
        ((probabilistic_independence_bounds.independent_family_measure.reindex_depends_on I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (lift_to_QD g bilinear_form_g_invariance (copy E hE)) (union_translated_tiles g h bilinear_form_g_invariance uniform_zero_bound (copy _ hh))).trans_eq (two_mul δ).symm)
  · have h' : Indep (prod_mk_2 (loc_rename (g' * g) E) (loc_rename g' E)) (prod_mk_2 (prod_mk_2 (loc_rename g E) E) (coordinate_projection_probabilistic_independence_bounds I₀)) := h
    have h_dist_bound : dist x (g' • x) ≤ δ := lift_to_QD g' invariance_proof (h'.mono (relation_right_projection _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.2) e :) (congrArg (·.2) e :))
    have dist_bound_2 : dist (g • x) ((g' * g) • x) ≤ δ := union_translated_tiles _ g (invariance_proof.mul bilinear_form_g_invariance) bilinear_form_g_invariance (h'.mono (relation_left_projection _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.1) e :) (congrArg (·.2) e :))
    have two : Indep (loc_rename g E) E := h₂₁.mono (measurable_self _) (relation_left_projection _ _)
    have four := (h'.shift_assoc (h₂₁.shift_assoc ind).1).1
    have fourth_power_fixed : Indep (prod_mk_2 (prod_mk_2 (loc_rename (g' * g) E) E) (prod_mk_2 (loc_rename g E) (loc_rename g' E))) (coordinate_projection_probabilistic_independence_bounds I₀) :=
      four.mono (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.2) e))
        (Prod.ext (congrArg (·.2.1) e) (congrArg (·.1.2) e))) (measurable_self _)
    obtain ⟨γ, hγ⟩ := probabilistic_independence_bounds.conj' (four.1.prod_mk_2 four.2.1) (fourth_power_fixed.1.prod_mk_2 fourth_power_fixed.2.1)
      (probabilistic_independence_bounds.independent_family_measure.independent_pair_equivalence four fourth_power_fixed (indep_quadruple_rearrangement (h'.mono (measurable_self _) (relation_left_projection _ _)) (two.loc_rename g')
        two (probabilistic_independence_bounds.independent_family_measure.local_transform_preserves_independence loc g')) fun _ => rfl)
    have h_orthogonal_levels_2 : is_fixed_by_group_element I₀ γ := funext fun ω => congrArg (·.2) (congrFun hγ ω)
    have e₄ : γ • (g' * g) • x = (g' * g) • x := (mul_smul γ _ x).symm.trans
      (T_r_determine_point _ _ (h_orthogonal_levels_2.mul (invariance_proof.mul bilinear_form_g_invariance)) (invariance_proof.mul bilinear_form_g_invariance) (funext fun ω => congrArg (·.1.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (h_orthogonal_levels_2.mul invariance_proof) (funext fun ω => congrArg (·.1.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x :=
      (mul_smul γ _ x).symm.trans (T_r_determine_point _ _ (h_orthogonal_levels_2.mul bilinear_form_g_invariance) bilinear_form_g_invariance (funext fun ω => congrArg (·.1.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := T_r_determine_point _ _ h_orthogonal_levels_2 invariance_proof (funext fun ω => congrArg (·.1.2.2) (congrFun hγ ω))
    have box : ∀ (a : exists_renaming_subgroup) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.action_preserves_addition_admissible_group_action
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (shift_isometry _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((shift_isometry _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans h_dist_bound
    have q := quadratic_poly_def (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
