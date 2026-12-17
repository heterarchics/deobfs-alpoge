import Proofs.analytic_precomp_derivative
import Proofs.kronecker_det_analytic_bounds
import Proofs.cayley_transform_charts
import Proofs.analytic_matrix_frechet_derivatives
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.A
open Matrix Complex almost_complex_lattice_automorphic Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (finset_inr_univ sym restrict_upper matrix_analytic_on matrix_fderiv bounded_coefficient_condition_bounded_growth_radical entropy_bound_function upper_to_real_block transcendence_flatness_framework)
open theta_series_lie_algebra.good_uniformization_hypotheses (int_to_real_matrix_map col_dual_map)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup represented_structure)
variable {g : main_structure_unitary_approximation_setup} {p q κ : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype κ]

def bound_sum_fintype (R : represented_structure g p) (R' : represented_structure g q) : represented_structure g (p ⊕ q) where
  ρ := ⟨⟨fun γ => fromBlocks (R.ρ γ) 0 0 (R'.ρ γ), by simp⟩, fun γ δ => by simp [fromBlocks_multiply]⟩
  K v := fromBlocks (R.K v) 0 0 (R'.K v)
  H v := fromBlocks (R.H v) 0 0 (R'.H v)
  analytic := ⟨differentiableOn_fromBlocks R.analytic.1 R'.analytic.1, differentiableOn_fromBlocks R.analytic.2 R'.analytic.2⟩
  pos v boolean_component_weight := ⟨by
    have h1 := (R.pos v boolean_component_weight).1
    have h2 := (R'.pos v boolean_component_weight).1
    refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.fromBlocks h1.1 (by simp) h2.1, fun x hx => ?_⟩
    rw [← Sum.elim_comp_inl_inr x] at hx ⊢
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
      sumElim_dotProduct_sumElim]
    by_cases h : x ∘ Sum.inl = 0
    · exact add_pos_of_nonneg_of_pos (h1.posSemidef.dotProduct_mulVec_nonneg _)
        (h2.dotProduct_mulVec_pos fun h' => hx (by rw [h, show x ∘ Sum.inr = 0 from h', Sum.elim_zero_zero]))
    · exact add_pos_of_pos_of_nonneg (h1.dotProduct_mulVec_pos h) (h2.posSemidef.dotProduct_mulVec_nonneg _),
    fun w => by rw [fderiv_fromBlocks, fderiv_fromBlocks, fromBlocks_mul, (R.pos v boolean_component_weight).2, (R'.pos v boolean_component_weight).2]⟩
  inv γ v boolean_component_weight := by
    rw [← R.inv γ v boolean_component_weight, ← R'.inv γ v boolean_component_weight]
    simp [int_to_real_matrix_map, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]
  grow_function β h h' := by
    obtain ⟨C, c, h1⟩ := R.grow_function β h h'
    obtain ⟨C', c', h2⟩ := R'.grow_function β h h'
    refine ⟨|C| + |C'|, c + c', fun u hu => ?_⟩
    have k := group_action_analytic_solution.units_subgroup.norm_lower_bound_kronecker_det_analytic hu
    have kappa_injective : (0 : ℝ) ≤ entropy_bound_function u := zero_le_one.trans k
    have matrix_right_inverse : C * entropy_bound_function u ^ c ≤ (|C| + |C'|) * entropy_bound_function u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_right _ _)) (by positivity) (by positivity)
    have matrix_left_inverse : C' * entropy_bound_function u ^ c' ≤ (|C| + |C'|) * entropy_bound_function u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_left _ _)) (by positivity) (by positivity)
    have unit_shift_lemma : |(0 : ℝ)| ≤ (|C| + |C'|) * entropy_bound_function u ^ (c + c') := abs_zero.trans_le (by positivity)
    rw [inv_eq_left_inv ((fromBlocks_mul (R.H (β u))⁻¹ _ (R'.H (β u))⁻¹ _).trans (by
      rw [nonsing_inv_mul _ (R.pos _ (h' hu)).1.det_pos.ne'.isUnit, nonsing_inv_mul _ (R'.pos _ (h' hu)).1.det_pos.ne'.isUnit,
        fromBlocks_one]))]
    rintro (i | i) (l | l)
    exacts [(h1 u hu i l).imp (·.trans matrix_right_inverse) (·.trans matrix_right_inverse), ⟨unit_shift_lemma, unit_shift_lemma⟩, ⟨unit_shift_lemma, unit_shift_lemma⟩, (h2 u hu i l).imp (·.trans matrix_left_inverse) (·.trans matrix_left_inverse)]

def pullback_pos_def_instance (ρ : group_action_analytic_solution.multiplicative_submultiplicative g →* Matrix p p ℤ) (φ : κ → group_action_analytic_solution.finset_inr_univ g) {s : Set (κ → ℂ)} (K H : (κ → ℂ) → Matrix p p ℝ)
    (m : ∀ v ∈ g.X, v ∘ φ ∈ s) (analytic : matrix_analytic_on ℝ K s ∧ matrix_analytic_on ℝ H s) (pos : ∀ v ∈ s, (H v).PosDef ∧ ∀ w, matrix_fderiv ℝ H v w = H v * matrix_fderiv ℝ K v (I • w))
    (inv : ∀ γ, ∀ v ∈ g.X, (int_to_real_matrix_map (ρ γ))ᵀ * H (group_action_analytic_solution.extend_action γ v ∘ φ) * int_to_real_matrix_map (ρ γ) = H (v ∘ φ))
    (grow_function : ∀ β, AnalyticOnNhd ℂ β bounded_coefficient_condition_bounded_growth_radical → Set.MapsTo β bounded_coefficient_condition_bounded_growth_radical s → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ i j,
      |H (β u) i j| ≤ C * entropy_bound_function u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * entropy_bound_function u ^ c) : represented_structure g p :=
  have a : ∀ {F : (κ → ℂ) → Matrix p p ℝ}, matrix_analytic_on ℝ F s → matrix_analytic_on ℝ (fun v => F (v ∘ φ)) g.X ∧
      ∀ v ∈ g.X, ∀ w, matrix_fderiv ℝ (fun v => F (v ∘ φ)) v w = matrix_fderiv ℝ F (v ∘ φ) (w ∘ φ) := fun h =>
    ⟨fun i j v boolean_component_weight => AnalyticAt.comp (f := fun y : group_action_analytic_solution.upper_triangle_function g => y ∘ φ) (h i j _ (m v boolean_component_weight)) (((continuous_linear_map_pi_proj φ).restrictScalars ℝ).analyticAt v),
      fun v boolean_component_weight w => Matrix.ext fun i j => congrArg (· w)
        ((h i j _ (m v boolean_component_weight)).differentiableAt.hasFDerivAt.comp v ((continuous_linear_map_pi_proj φ).restrictScalars ℝ).hasFDerivAt).fderiv⟩
  ⟨ρ, fun v => K (v ∘ φ), fun v => H (v ∘ φ), ⟨(a analytic.1).1, (a analytic.2).1⟩, fun v boolean_component_weight => ⟨(pos _ (m v boolean_component_weight)).1, fun w => by
    rw [(a analytic.1).2 v boolean_component_weight, (a analytic.2).2 v boolean_component_weight, (pos _ (m v boolean_component_weight)).2]; rfl⟩, inv,
    fun β h h' => grow_function _ (fun u hu => (analyticAt_precomp φ _).comp (h u hu)) fun u hu => m _ (h' hu)⟩

theorem exists_block_diagonal_realization (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (j : six_condition_conjunction_structure) {g r L M : ℕ} {B : augmented_filter_structure g} (G : automorphic_data_structure_automorphic_transfer_framework B r L M) :
    ∃ R : represented_structure G.to_transfer_data ((matrix_quadratic_form_bounds.fin_g_coproduct g ⊕ Fin B.D.n) ⊕ Unit), (∀ γ, R.ρ γ = fromBlocks (fromBlocks (theta_series_lie_algebra.submatrix_top_left_sum_type γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
      (∀ v, R.K v = fromBlocks (fromBlocks (matrix_quadratic_form_bounds.cast_to_complex (theta_series_lie_algebra.delta_i (G.scaled_y0 v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.scaled_y0 v).2)) 0 0 0) ∧
      ∀ γ, ∀ v ∈ G.to_transfer_data.X, R.K (group_action_analytic_solution.extend_action γ v) = int_to_real_matrix_map (R.ρ γ) * R.K v * int_to_real_matrix_map (R.ρ γ⁻¹) := by
  obtain ⟨π, hπ⟩ := theta_element a j g r L
  obtain ⟨a₂, ρ₂, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, pair_relation_preserves_integrality, h₁, h₂⟩ := distance_on_geodesic_line G.c M
  obtain ⟨R₂, r1, r2⟩ := group_action_analytic_solution.cayley_transform_and_chart_properties.specialized_chart_implication matrix_quadratic_form_bounds.good_uniformization_hypotheses.subfield_containment_holds x.scalar_form_under_central_commutation B.D G.c M a₂ ρ₂ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality
  obtain ⟨R₁, s1, s2, cancellation_mod_three⟩ := (j.boolean_component_weight g).1
  let φ : finset_inr_univ g → group_action_analytic_solution.finset_inr_univ G.to_transfer_data := fun p => .inl (matrix_quadratic_form_bounds.good_uniformization_hypotheses.property_R_monotone_with_params (Fin.castAdd r p.1.1) (Fin.castAdd r p.1.2))
  have e0 : ∀ v : group_action_analytic_solution.upper_triangle_function G.to_transfer_data, v ∘ φ = restrict_upper (theta_series_lie_algebra.delta_i (sym (v ∘ .inl))) := fun v => funext fun p => (matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_apply_via_unordered_pair (v ∘ .inl) _ _).symm
  have e1 : ∀ v : group_action_analytic_solution.upper_triangle_function G.to_transfer_data, sym (v ∘ φ) = theta_series_lie_algebra.delta_i (sym (v ∘ .inl)) := fun v =>
    (congrArg sym (e0 v)).trans (matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_is_symm_inv (congrArg theta_series_lie_algebra.delta_i (matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_matrix_is_symmetric (v ∘ .inl))))
  have m : ∀ v ∈ G.to_transfer_data.X, v ∘ φ ∈ transcendence_flatness_framework g := fun v h => (congrArg (· ∈ matrix_quadratic_form_bounds.symm_implies g) (e1 v)).mpr h.1.2
  have e2 : ∀ γ, ∀ v ∈ G.to_transfer_data.X, group_action_analytic_solution.extend_action γ v ∘ φ = matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action (π γ.1) (v ∘ φ) := fun γ v h => by
    rw [e0, action_via_norm G γ h, matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action, matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action, e1]
    exact congrArg restrict_upper ((hπ γ.1).2 _ h.1).2.2
  have g_inverse_lipschitz := fun γ v h => (congrArg (· ∘ Sum.inr) (action_via_norm G γ (v := v) h)).trans
    ((group_action_analytic_solution.extend_action_on_domain (g := ⟨_, _, _, _, a₂, ρ₂, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, _, G.c.op.1, h₁, h₂⟩) γ.2 h.2).trans (pair_relation_preserves_integrality.1 _ _).1).symm
  refine ⟨bound_sum_fintype (bound_sum_fintype (pullback_pos_def_instance (R₁.ρ.comp (π.comp (.fst _ _))) φ upper_to_real_block col_dual_map m ⟨(j.h_main_implication g).2.1, fun i l =>
    (((matrix_quadratic_form_bounds.good_uniformization_hypotheses.subfield_containment_holds ℝ _ _).1 _ _ _ _ _ (group_action_analytic_solution.units_subgroup.constant_matrix_measurable_kronecker_det_analytic _) (j.h_main_implication g).2.1).1 i l).neg⟩
    (fun v h => ⟨cancellation_mod_three v ▸ R₁.pos v h, fun w => by simpa only [s2, cancellation_mod_three] using R₁.shift_deriv v h w⟩)
    (fun γ v h => by rw [e2 γ v h, ← cancellation_mod_three, ← cancellation_mod_three]; exact R₁.inv _ _ (m v h)) fun β h h' => ?_)
    (pullback_pos_def_instance (R₂.ρ.comp (.snd _ _)) .inr R₂.K R₂.H (fun _ h => h.2) R₂.analytic R₂.pos
      (fun γ v h => by rw [g_inverse_lipschitz γ v h]; exact R₂.inv _ _ h.2) R₂.grow_function)) (group_action_analytic_solution.units_subgroup.triv _ _), fun γ => ?_, fun v => ?_, fun γ v h => ?_⟩
  · obtain ⟨C, hC⟩ := j.main_implication_9 g β h h'
    refine ⟨C, 1, fun u hu => ?_⟩
    have b := (hC u hu).2
    rw [pow_one, inv_eq_right_inv (B := -(upper_to_real_block (β u) * J (Fin g) ℝ)) (by
      rw [col_dual_map, neg_mul_neg, mul_assoc, ← mul_assoc (upper_to_real_block _), show upper_to_real_block (β u) * upper_to_real_block (β u) = -1 from (j.delta_x_expansion_sum g _ (h' hu)).2.1.1, neg_one_mul,
        mul_neg, J_squared, neg_neg]), col_dual_map, ← fromBlocks_toBlocks (upper_to_real_block (β u))]
    rintro (i | i) (l | l) <;> simp [J, fromBlocks_multiply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, b]
  · show fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1 = _
    rw [s1, r1, (hπ _).1]
    rfl
  · show fromBlocks (fromBlocks (matrix_quadratic_form_bounds.cast_to_complex (sym (v ∘ φ))) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 = _
    rw [e1, r2]
    rfl
  · show fromBlocks (fromBlocks (upper_to_real_block (group_action_analytic_solution.extend_action γ v ∘ φ)) 0 0 (R₂.K (group_action_analytic_solution.extend_action γ v ∘ .inr))) 0 0 0 = int_to_real_matrix_map (fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1) *
      fromBlocks (fromBlocks (upper_to_real_block (v ∘ φ)) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 * int_to_real_matrix_map (fromBlocks (fromBlocks (R₁.ρ (π γ.1⁻¹)) 0 0 (R₂.ρ γ.2⁻¹)) 0 0 1)
    have property_N := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition γ.2.2
    rw [e2 γ v h, ((j.h_main_implication g).2.2 _).2 _ (m v h), action_via_norm G γ h, s1, s1, r1, r1, r2, r2, map_inv, Sum.elim_comp_inr,
      (G.c.bij.2 _ (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset property_N (G.c.bij.1 _ h.2).1)).2.1, multiplicative_action_instance, almost_complex_lattice_automorphic.L.ad_conjugation_by_int property_N]
    simp only [int_to_real_matrix_map, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, fromBlocks_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul]
    rfl

theorem main_result_analytic_functions_and_invariant_measures (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (j : six_condition_conjunction_structure) : representation_and_kernel_property := fun _ => ⟨1, one_pos, fun _ _ _ _ _ _ G _ _ _ =>
  (exists_block_diagonal_realization a x j G).imp fun _ h => ⟨h.1, h.2.1⟩⟩
end automorphic_transfer_framework.A
