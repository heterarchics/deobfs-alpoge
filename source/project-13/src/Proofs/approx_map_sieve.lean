import Proofs.sieve_embedding_height_aliases
import Proofs.int_sieve_bilinear_axioms
import Proofs.approx_implication_chain
import Proofs.conjugation_action_law
import Proofs.axiom_conjunction_holds
import Proofs.congruence_renaming
import Proofs.automorphic_independence
import Proofs.normed_cone_structure_laws
import Proofs.geodesic_convexity
import Proofs.independence_transfer
import Proofs.symmetric_set_action_bounds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

private theorem approx_map_preserves_norm {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) (z : W.M.F) :
    norm_from_origin (W.map_scalar_mult g z).shift_by_neg_mean = norm_from_origin z.shift_by_neg_mean := by
  have e : (W.map_scalar_mult g z).shift_by_neg_mean = W.map_scalar_mult g z.shift_by_neg_mean := by rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, W.action_preserves_admissible_group_action]; rfl
  rw [e, normed_smul_metric_space.norm_from_origin, normed_smul_metric_space.norm_from_origin, ← (W.action_isometry_admissible_group_action g).dist_eq z.shift_by_neg_mean 0, W.action_fixes_zero]

private theorem approx_map_distance_bound {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) (z : W.M.F) :
    dist z (W.map_scalar_mult g z) ≤ 2 * norm_from_origin z.shift_by_neg_mean := by
  have e : dist z (W.map_scalar_mult g z) = dist z.shift_by_neg_mean (W.map_scalar_mult g z.shift_by_neg_mean) := by
    rw [← step_function_structure_entropy_decomposition_determinant.shift_preserves_distance_orthogonal_pair_lattice_steps z (W.map_scalar_mult g z) (-z.step_mean)]
    rfl
  have e0 : dist 0 (W.map_scalar_mult g z.shift_by_neg_mean) = norm_from_origin z.shift_by_neg_mean := by
    rw [← W.action_fixes_zero g, (W.action_isometry_admissible_group_action g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.shift_by_neg_mean (W.map_scalar_mult g z.shift_by_neg_mean) ≤ dist z.shift_by_neg_mean 0 + dist 0 (W.map_scalar_mult g z.shift_by_neg_mean) := dist_triangle _ _ _
    _ = 2 * norm_from_origin z.shift_by_neg_mean := by rw [e0, two_mul]; rfl

private theorem alt_approx_preserves_norm {A : masking_structure} (P : A.pair_type_of_A_F) (y : A.M.F) :
    norm_from_origin (A.fiber_map_x P y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean := by
  change norm_from_origin ((A.fiber_map_x P y).is_unit_translation (-(A.fiber_map_x P y).step_mean)) = norm_from_origin (y.is_unit_translation (-y.step_mean))
  rw [masking_structure.map_preserves_lattice_configuration_box_element_3, ← masking_structure.proj_translation, masking_structure.map_preserves_lattice_configuration_box_element_4]

private def mod_q_linear_map_from_integer_function {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem additive_map_commutes_with_zmod_reduction {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    mod_q_linear_map_from_integer_function q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have boolean_component_weight : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [boolean_component_weight]
  simp [mod_q_linear_map_from_integer_function, Finset.sum_apply]

private theorem additive_map_mod_q_surjective {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : surjective_pair_condition ψ) : Function.Surjective (mod_q_linear_map_from_integer_function q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, boolean_component_weight⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [additive_map_commutes_with_zmod_reduction q hψ.1, boolean_component_weight]
  exact funext hk

theorem sieve_implies_representability_chain : prop_chain_e := by
  intro hM hT h_bound_18 A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_component, witness_p, h_instance, -⟩ :=
    bounded_height_framework.E.all_axioms_conjunction_holds
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP theta_in_nonunits
    exact ⟨S.scaled_y0 w a P E, fun g hg => (h_bound_18 S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · change (A.project_x P).map_scalar_mult g (u ⊞₂ u') = u ⊞₂ u'
      rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have bounded_function_finset := normed_smul_metric_space.shift_isometry (A.fiber_map_x P y) (A.fiber_map_x P y') u u'
      have triangular_map := dist_triangle (A.fiber_map_x P (y ⊞₂ y')) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨step_function_structure_entropy_decomposition_determinant.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.row_op_closed_property.comp_commutes_with_sup
        (⟨((A.project_x P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.project_x P).M.Sub Unit →o (A.project_x P).M.Sub Unit) ((A.project_x P).log_bound_invariant g Unit)
        (((A.project_x P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (step_function_structure_entropy_decomposition_determinant.comp φ hφ) (hu g hg))
    · have e1 : A.fiber_map_x P (step_function_structure_entropy_decomposition_determinant.comp φ hφ y) = step_function_structure_entropy_decomposition_determinant.comp φ hφ (A.fiber_map_x P y) :=
        bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.row_op_closed_property.comp_commutes_with_sup (A.subgroup_map P) (A.sub_module_map_compat P) (A.red_top_eq_top P) hφ
          hL.continuous y
      rw [e1]
      refine ((step_function_structure_entropy_decomposition_determinant.comp_lipschitz hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have h_witt_in_filter := h_component _ (transformed_process g F) (canonical_choice φ F) _ p p' (witness_p _ F E p hE hloc g) hoff
    have h_k_exists := h_instance _ (canonical_choice φ F) (fun α => loc_rename g (E α)) (p + p') F (mod_q_linear_map_from_integer_function _ ψ) h_witt_in_filter
      (additive_map_mod_q_surjective _ hψ) fun ω => by
        rw [additive_map_commutes_with_zmod_reduction _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => canonical_choice φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ h_k_exists
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change mod_q_linear_map_from_integer_function _ ψ (fun α => loc_rename g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          mod_q_linear_map_from_integer_function _ ψ (fun α => loc_rename g (E α) ω) β
        refine congrArg (fun v => mod_q_linear_map_from_integer_function _ ψ v β) (funext fun α => ?_)
        exact congrFun ((bounded_height_framework.E.ultrafilter_data.conjugation_action_composition g h (E α)).trans (congrArg (loc_rename g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.fiber_map_x P (g⁻¹ • y) = g⁻¹ • A.fiber_map_x P y from masking_structure.equivariant_under_to P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.fiber_map_x P (g • y) = g • A.fiber_map_x P y := masking_structure.equivariant_under_to P g y
    have hd' : dist (g • A.fiber_map_x P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => loc_rename g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, loc_rename (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [loc_rename] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := approx_map_distance_bound (A.project_x P) g' (g • A.fiber_map_x P y)
      rw [show (A.project_x P).map_scalar_mult g' (g • A.fiber_map_x P y) = g' • g • A.fiber_map_x P y from rfl] at hz
      have hc : norm_from_origin (g • A.fiber_map_x P y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean :=
        (approx_map_preserves_norm (A.project_x P) g (A.fiber_map_x P y)).trans (alt_approx_preserves_norm P y)
      have h1 := dist_triangle4 (g • u) (g • A.fiber_map_x P y) (g' • g • A.fiber_map_x P y) (g' • g • u)
      have h2 : dist (g' • g • A.fiber_map_x P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds (shifted_pair vector_disagreement_negligible)

namespace group_action_independence
variable {Γ : Type}
theorem indep_pair_swap_group_action_independence {E₁ E₂ E₃ E₄ : product_finite_type → Γ} (h : Indep (shifted_pair E₄ E₃) (shifted_pair E₂ E₁))
    (h_indep_e4_e3 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : vector_disagreement_negligible E₃ E₁) : vector_disagreement_negligible (shifted_pair (shifted_pair E₄ E₃) (shifted_pair E₂ E₁))
        (shifted_pair (shifted_pair E₄ E₁) (shifted_pair E₂ E₃)) := by
  have all : ∀ a b c d : Γ, probability_x (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      probability_x (fun ω => E₄ ω = a) * probability_x (fun ω => E₁ ω = b) *
                     (probability_x (fun ω => E₂ ω = c) * probability_x fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, h_indep_e4_e3.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_
      ((all a d c b).symm.trans (probabilistic_independence_bounds.independent_family_measure.prob_congr_modular_update_probability_2 fun ω => by tauto)))
  ring

theorem action_inv_cancel (g : exists_renaming_subgroup) (E : product_finite_type → Γ) : loc_rename g⁻¹ (loc_rename g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end group_action_independence
open group_action_independence

theorem orbit_distance_bound_alias_sieve_bilinear_intersection_axioms_3 : orbit_distance_bound_alias_sieve_bilinear_intersection_axioms_2 := by
  intro K _ W Γ E x δ loc fix lift_to_QD
  have T_r_determine_point : ∀ a b : exists_renaming_subgroup, loc_rename a E = loc_rename b E → a • x = b • x := fun a b e => by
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
  · have h' : Indep (shifted_pair (loc_rename (g' * g) E) (loc_rename g' E)) (shifted_pair (loc_rename g E) E) := h
    have h_dist_bound : dist x (g' • x) ≤ δ :=
      lift_to_QD g' (h'.mono (probabilistic_independence_bounds.independent_family_measure.relation_right_projection _ _)
          (probabilistic_independence_bounds.independent_family_measure.relation_right_projection _ _))
    have dist_bound_2 : dist (g • x) ((g' * g) • x) ≤ δ :=
      reduced_matrix_construction _ g (h'.mono (probabilistic_independence_bounds.independent_family_measure.relation_left_projection _ _)
          (probabilistic_independence_bounds.independent_family_measure.relation_left_projection _ _))
    obtain ⟨γ, hγ⟩ := probabilistic_independence_bounds.conj' (h'.1.shifted_pair h'.2.1)
        (((loc.loc_rename (g' * g)).shifted_pair loc).shifted_pair ((loc.loc_rename g).shifted_pair (loc.loc_rename g')))
      (indep_pair_swap_group_action_independence h' (h₂₁.loc_rename g') h₂₁ (probabilistic_independence_bounds.independent_family_measure.local_transform_preserves_independence loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (T_r_determine_point _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans
        (T_r_determine_point _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := T_r_determine_point _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : exists_renaming_subgroup) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.action_preserves_addition_admissible_group_action
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) =
        dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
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

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace support_scalar_closure

theorem support_closed_under_scalar_action {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {y : A.M.F} (hy : S.main_arithmetic_geometry_results y) (g : exists_renaming_subgroup) :
    S.main_arithmetic_geometry_results (g • y) :=
  ⟨hy.1.map_scalar_mult g, asymptotic_bounds_and_scaling.group_action_preserves_predicate hy.2.1 g, (A.degree_invariant_under_torsor g hy.1).trans_le hy.2.2⟩

end support_scalar_closure

open support_scalar_closure in
theorem sieve_to_symmetry_extension_implication : implication_chain_to_sieve_bilinear_intersection_axioms_2 := by
  classical
  intro hM hT h_weighted_bound_3 A n S I y δ e m h_last_component_2 h_intro_var_12
  have hK := hM S
  have alg_hom_result : ∀ (P : A.pair_type_of_A_F) (k : exists_renaming_subgroup), A.fiber_map_x P (k • y) = k • A.fiber_map_x P y := fun P k => A.equivariant_under_to P k y
  refine ⟨?_, fun sieve_card_bound h => ?_⟩
  · obtain ⟨sl2_triple_module_conversion, hB1, h1⟩ := h_intro_var_12
    obtain ⟨N₀, hN₀⟩ := bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.symmetry_extension.build_witt_vector_data S.W (fun P J => P ∉ sl2_triple_module_conversion →
        ∃ (Γ : Type) (V : product_finite_type → Γ) (w : (A.project_x P).M.F), DependsOn V (J : Set pair_index_type_entropy_decomposition_determinant) ∧
        Indep V (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
        (∀ h : exists_renaming_subgroup, loc_rename h V = V → h • w = w) ∧ (∀ g : exists_renaming_subgroup, Indep (loc_rename g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.fiber_map_x P y) w ≤ e)
      (fun P J J' left_kernel_of_one_minus_eps hq hP => by
        obtain ⟨Γ, V, w, hE, h_prod_bound⟩ := hq hP
        exact ⟨Γ, V, w, bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.symmetry_extension.depends_on_superset_symmetry_extension_3 hE left_kernel_of_one_minus_eps, h_prod_bound⟩)
      (fun P hP => by
        by_cases theta_in_nonunits : P ∈ sl2_triple_module_conversion
        · exact ⟨∅, fun h => absurd theta_in_nonunits h⟩
        · obtain ⟨Γ, V, w, h_ae_linear, h_prod_bound⟩ := h1 P hP theta_in_nonunits
          obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h_ae_linear.1
          exact ⟨J, fun _ => ⟨Γ, V, w, left_kernel_of_one_minus_eps, h_ae_linear, h_prod_bound⟩⟩)
    obtain ⟨g, K', hK', h_poly_comb_prop⟩ := probabilistic_independence_bounds.exists_disjoint_renaming ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have moller_column_decomposition : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have modular_difference_expression_derivative : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have eval_linear_fiber_at_infinity : bounded_height_framework.E.ultraproduct_transfer_framework.disjoint_renaming_exists I g := ⟨(I ∪ N₀) \ I ∪ K', moller_column_decomposition, (probabilistic_independence_bounds.related_by_perm_on_finset.renaming h_poly_comb_prop).1⟩
    refine ⟨g, eval_linear_fiber_at_infinity, ?_⟩
    obtain ⟨-, -, h_symplectic_invariance⟩ := hT S y (g • y) h_last_component_2 (support_closed_under_scalar_action S h_last_component_2 g)
    have ae_def_exists : S.almost_every_def m fun P => ∃ (Γ : Type) (V : product_finite_type → Γ) (w : (A.project_x P).M.F),
        DependsOn V (N₀ : Set pair_index_type_entropy_decomposition_determinant) ∧ Indep V (probabilistic_independence_bounds.coordinate_projection_probabilistic_independence_bounds I) ∧
        (∀ h : exists_renaming_subgroup, loc_rename h V = V → h • w = w) ∧
        (∀ g : exists_renaming_subgroup, Indep (loc_rename g V) V → dist w (g • w) ≤ δ) ∧ dist (A.fiber_map_x P y) w ≤ e :=
      ⟨sl2_triple_module_conversion, hB1, fun P hP theta_in_nonunits => hN₀ P hP theta_in_nonunits⟩
    refine hK.mono (hK.and ae_def_exists h_symplectic_invariance) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, h_nonneg_5, h_ae_linear, hfix, homogeneous_component_preserved_under_move, hdist⟩, -, h2b, -⟩ := hQ
    rw [alg_hom_result Q g] at h2b
    have depends_on_union : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
      bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.symmetry_extension.depends_on_superset_symmetry_extension_3 h_nonneg_5 (Finset.subset_union_right.trans hsub)
    have indep_transfer_2 := bounded_height_framework.E.ultraproduct_transfer_framework.approximation_transfer_3.Indep.independence_preservation_under_transformation V I ((I ∪ N₀) \ I) K' g moller_column_decomposition modular_difference_expression_derivative depends_on_union h_poly_comb_prop h_ae_linear
    refine ⟨Γ × Γ, probabilistic_independence_bounds.shifted_pair (loc_rename g V) V, w ⊞₂ g • w, indep_transfer_2.2, fun h hh => ?_,
      fun g' => (h_weighted_bound_3 (A.project_x Q) V w δ h_ae_linear.1 hfix homogeneous_component_preserved_under_move).2 g g' indep_transfer_2.1, ?_⟩
    · have hA : loc_rename h (loc_rename g V) = loc_rename g V := congrArg (fun F : product_finite_type → Γ × Γ => fun ω => (F ω).1) hh
      have hB : loc_rename h V = V := congrArg (fun F : product_finite_type → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_approx_bound_10 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change loc_rename g⁻¹ (loc_rename h (loc_rename g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action (A.project_x Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_approx_bound_10]
    · have height_product_bound_height_invariance_and_dependence := normed_smul_metric_space.shift_isometry (A.fiber_map_x Q y) (g • A.fiber_map_x Q y) w (g • w)
      have exponential_size_bound := _root_.dist_smul g (A.fiber_map_x Q y) w
      have triangular_map := dist_triangle (A.fiber_map_x Q (y ⊞₂ g • y)) (A.fiber_map_x Q y ⊞₂ g • A.fiber_map_x Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, h_symplectic_invariance⟩ := hT S y (h • y) h_last_component_2 (support_closed_under_scalar_action S h_last_component_2 h)
    obtain ⟨P, h_meromorphic_entries, ⟨Γ, V, x, h_ae_linear, hfix, homogeneous_component_preserved_under_move, hdist⟩, -, -, h_directed, -⟩ :=
      hK.sieve_bilinear_field (hK.and h_intro_var_12 h_symplectic_invariance) sieve_card_bound
    rw [alg_hom_result P h] at h_directed
    have hx := (h_weighted_bound_3 (A.project_x P) V x δ h_ae_linear.1 hfix homogeneous_component_preserved_under_move).1 h
    have a1 := dist_triangle4 (A.fiber_map_x P y) x (h • x) (h • A.fiber_map_x P y)
    have exponential_size_bound := _root_.dist_smul h x (A.fiber_map_x P y)
    have product_le_exponential := dist_comm x (A.fiber_map_x P y)
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace sup_norm_shift_bounds

private theorem sup_norm_additivity {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) :
    u.shift_by_neg_mean ⊞₂ v.shift_by_neg_mean = (u ⊞₂ v).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem scalar_shift_norm_bound {A : masking_structure} (g : exists_renaming_subgroup) (y : A.M.F) :
    normed_smul_metric_space.norm_from_origin (y ⊞₂ g • y).shift_by_neg_mean ≤ 2 * normed_smul_metric_space.norm_from_origin y.shift_by_neg_mean := by
  have hg : dist (g • y).shift_by_neg_mean 0 = dist y.shift_by_neg_mean 0 := by
    change dist (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y).shift_by_neg_mean 0 = _
    rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]
    change dist (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (y.is_unit_translation (-y.step_mean))) 0 = _
    calc _ = dist (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g (y.is_unit_translation (-y.step_mean))) (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g 0) := by
          rw [A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero]
      _ = _ := (A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action g).dist_eq _ _
  have hb := normed_smul_metric_space.shift_isometry y.shift_by_neg_mean (g • y).shift_by_neg_mean 0 0
  rw [normed_smul_metric_space.infop_zero_right] at hb
  unfold normed_smul_metric_space.norm_from_origin
  rw [← sup_norm_additivity]
  linarith

private theorem sqrt_two_power_identity (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end sup_norm_shift_bounds

open sup_norm_shift_bounds in
theorem transcendence_to_iterative_bound : implication_chain_to_sieve_bilinear_intersection_axioms_3 := by
  intro hT h_weighted_bound_3 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.f_is_additive.nonneg
  have reduction_implies_bound : 0 ≤ S.entropy_bound_m := by unfold algebraic_cocycle_data.entropy_bound_m; positivity
  have trace_in_valuation_subring : 0 ≤ S.sqrt_eight_lambda_eta := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨successor_x, ly, dyadic_divisibility⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.main_arithmetic_geometry_results y := ⟨successor_x, ly.mono hρ, by linarith⟩
    have homogeneous_component_preserved_under_move := (h_weighted_bound_3 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.sqrt_eight_lambda_eta := by linarith
    have hle := hΦ.le y _ low hε fun l => homogeneous_component_preserved_under_move (h l)
    have ceiling_quotient_formula : a₁ * (2 * δ + 2 * e + S.sqrt_eight_lambda_eta) ≤ a₁ * (2 * δ + 2 * (e + S.sqrt_eight_lambda_eta)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨successor_x, ly, dyadic_divisibility⟩ := hy
    have norm_quotient_bound : 0 ≤ A.D y := A.depth_nonnegative successor_x
    have h_rho_bound_4 : ρ ≤ S.quadratic_fourier_condition := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_pow_bound_5 : 2 ^ j * (2 * ρ) ≤ S.quadratic_fourier_condition := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have local_cont_diff_congruence_2 : 2 ^ j * ((2 * D + S.entropy_bound_m) + S.entropy_bound_m) ≤ S.hensel_lift_main := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.entropy_bound_m) + S.entropy_bound_m) = 2 ^ (j + 1) * (D + S.entropy_bound_m) := by ring
      rw [e2]; exact hD
    have h_sum_le_height : D + S.entropy_bound_m ≤ S.hensel_lift_main := by nlinarith
    have low : S.main_arithmetic_geometry_results y := ⟨successor_x, ly.mono h_rho_bound_4, by linarith⟩
    obtain ⟨⟨g, hoff, tau_is_symm⟩, -⟩ := h_weighted_bound_3 S I y δ e m low hsym
    have fg : A.finite_step_range_condition (g • y) := successor_x.map_scalar_mult g
    have log_cubed_bound : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y) ρ := measure_minkowski_constructions.asymptotic_bounds_and_scaling.group_action_preserves_predicate ly g
    have Dg : A.D (g • y) = A.D y := A.degree_invariant_under_torsor g successor_x
    have main_arith_result : S.main_arithmetic_geometry_results (g • y) := ⟨fg, log_cubed_bound.mono h_rho_bound_4, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low main_arith_result
    have hb := hΦ.box y (g • y) low main_arith_result
    have hi := hΦ.inv g y hoff low
    have binomial_gap_polynomial : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box log_cubed_bound
    have h_structure : A.D (y ⊞₂ g • y) ≤ 2 * D + S.entropy_bound_m := by linarith
    have coroot_commutes_with_other_e : 0 ≤ 2 * e + S.sqrt_eight_lambda_eta := by linarith
    have h_delta_prime_bound : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.sieve_constant + ((j : ℝ) + 1) * S.sieve_constant < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.entropy_bound_m) (√2 * δ) (2 * e + S.sqrt_eight_lambda_eta) (m + S.sieve_constant)
      ⟨successor_x.box fg, binomial_gap_polynomial, h_structure⟩ h_pow_bound_5 local_cont_diff_congruence_2 tau_is_symm h_delta_prime_bound coroot_commutes_with_other_e hm'
    rw [sqrt_two_power_identity] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := normed_smul_metric_space.norm_from_origin y.shift_by_neg_mean
    have hY : 0 ≤ Y := normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have ceiling_quotient_formula : (a₀ + j * a') * normed_smul_metric_space.norm_from_origin (y ⊞₂ g • y).shift_by_neg_mean ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (scalar_shift_norm_bound g y) hc
    have degree_formula_local_embedding_approximation : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end
