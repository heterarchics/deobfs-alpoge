import Proofs.automorphic_transfer_hypotheses_3
import Proofs.operator_eigen_decomposition
import Proofs.symmetric_matrix_foundation_2
import Proofs.linear_map_frechet_deriv
import Proofs.lie_algebra_group_action

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.A
open Matrix Complex almost_complex_lattice_automorphic Filter Topology Metric MvPolynomial augmented_filter_structure
open matrix_quadratic_form_bounds (triplet_structure fin_g_coproduct)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (finset_inr_univ sym restrict_upper matrix_analytic_on matrix_fderiv)
open theta_series_lie_algebra.good_uniformization_hypotheses (evaluation_structure_derivation_wronskian_galois_invariance)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup compatible_polynomial_data)

structure six_condition_conjunction_structure : Prop where
  (delta_x_expansion_sum : matrix_quadratic_form_bounds.good_uniformization_hypotheses.galois_sum_bound) (prove_group_action_analyticity : matrix_quadratic_form_bounds.good_uniformization_hypotheses.group_action_analytic_cocycle) (h_main_implication : matrix_quadratic_form_bounds.good_uniformization_hypotheses.strip_domain_existence) (boolean_component_weight : theta_series_lie_algebra.good_uniformization_hypotheses.existence_of_special_representations) (main_implication_9 : theta_series_lie_algebra.good_uniformization_hypotheses.matrix_entry_growth_bound) (intertwining_smul : matrix_entrywise_analytic_complex_structure_analytic_matrices.equivariance_of_matrix_family)

section
variable {a b : Type} [Fintype a] [Fintype b]
def continuous_linear_map_pi_proj (φ : a → b) : (b → ℂ) →L[ℂ] a → ℂ := ContinuousLinearMap.pi fun i => .proj (φ i)
theorem analyticAt_precomp (φ : a → b) (v : b → ℂ) : AnalyticAt ℂ (fun y : b → ℂ => y ∘ φ) v := (continuous_linear_map_pi_proj φ).analyticAt v
theorem constant_matrix_analytic {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) : AnalyticAt ℂ (fun y => f (y ∘ φ)) v := AnalyticAt.comp (f := fun y : b → ℂ => y ∘ φ) h (analyticAt_precomp φ v)
theorem analyticAt_sum_elim {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → a → ℂ} {f' : E → b → ℂ} {v : E}
    (h : AnalyticAt ℂ f v) (h' : AnalyticAt ℂ f' v) : AnalyticAt ℂ (fun y => Sum.elim (f y) (f' y)) v :=
  AnalyticAt.pi fun p => p.rec (analyticAt_pi_iff.1 h) (analyticAt_pi_iff.1 h')
theorem fderiv_precomp_composition {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) (w : b → ℂ) : fderiv ℂ (fun y => f (y ∘ φ)) v w = fderiv ℂ f (v ∘ φ) (w ∘ φ) :=
  congrArg (· w) (h.differentiableAt.hasFDerivAt.comp v (continuous_linear_map_pi_proj φ).hasFDerivAt).fderiv
end

section
variable {𝕜 : Type} [RCLike 𝕜] {E p q : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : E → Matrix p p 𝕜} {A' : E → Matrix q q 𝕜}
theorem fderiv_fromBlocks (v w : E) : matrix_fderiv 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) v w = fromBlocks (matrix_fderiv 𝕜 A v w) 0 0 (matrix_fderiv 𝕜 A' v w) := by
  ext (i | i) (k | k) <;> simp [matrix_fderiv]
theorem differentiableOn_fromBlocks {s : Set E} (h : matrix_analytic_on 𝕜 A s) (h' : matrix_analytic_on 𝕜 A' s) : matrix_analytic_on 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) s := by
  rintro (i | i) (k | k)
  exacts [h i k, analyticOnNhd_const, analyticOnNhd_const, h' i k]
end
theorem one_sub_fromBlocks {p q R : Type} [DecidableEq p] [DecidableEq q] [Ring R] (A : Matrix p p R) (A' : Matrix q q R) :
    1 - fromBlocks A 0 0 A' = fromBlocks (1 - A) 0 0 (1 - A') := by
  ext (i | i) (k | k) <;> simp [one_apply]
theorem fromBlocks_mul {p q R : Type} [Fintype p] [Fintype q] [Ring R] (A B : Matrix p p R) (A' B' : Matrix q q R) :
    fromBlocks A 0 0 A' * fromBlocks B 0 0 B' = fromBlocks (A * B) 0 0 (A' * B') := by simp [fromBlocks_multiply]
theorem fromBlocks_inv {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {A : Matrix p p ℂ} {A' : Matrix q q ℂ} (h : (fromBlocks A 0 0 A').det ≠ 0) :
    (fromBlocks A 0 0 A')⁻¹ = fromBlocks A⁻¹ 0 0 A'⁻¹ := by
  rw [det_fromBlocks_zero₂₁, mul_ne_zero_iff] at h
  exact inv_eq_left_inv (by rw [fromBlocks_mul, nonsing_inv_mul _ h.1.isUnit, nonsing_inv_mul _ h.2.isUnit, fromBlocks_one])

theorem theta_element (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (j : six_condition_conjunction_structure) (g r L : ℕ) : ∃ π : theta_series_lie_algebra.star_preserves_lie_bracket g r L →* matrix_quadratic_form_bounds.multiplicative_submultiplicative g, ∀ γ, (π γ).1 = theta_series_lie_algebra.submatrix_top_left_sum_type γ.1.1 ∧ ∀ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r,
    (matrix_quadratic_form_bounds.den γ.1.1 (sym v)).det ≠ 0 ∧ matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action γ.1 v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r ∧
      theta_series_lie_algebra.delta_i (sym (matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action γ.1 v)) = matrix_quadratic_form_bounds.multiplicative_action_instance (π γ).1 (theta_series_lie_algebra.delta_i (sym v)) := by
  have double_poly_map := a.l.symplectic_embedding_axioms_2 g r
  have ad_J_is_idempotent_cubed := a.l.orbit_decomposition_axioms_2 g r
  have choice_q_H_pi_bound := a.G.f.gram_det_bounds
  have ex : ∀ γ : theta_series_lie_algebra.star_preserves_lie_bracket g r L, ∃ (γ₀ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) (b : theta_series_lie_algebra.is_product_function g r ℚ) (c : theta_series_lie_algebra.neighborhood_structure r ℚ), γ₀.1 = theta_series_lie_algebra.submatrix_top_left_sum_type γ.1.1 ∧ c.IsSymm ∧
      matrix_quadratic_form_bounds.omega_is_good γ.1.1 = theta_series_lie_algebra.six_zero_instance (matrix_quadratic_form_bounds.omega_is_good γ₀.1) b c := fun γ => by
    obtain ⟨h1, γ₀, -, -, h2, -⟩ := double_poly_map.2.2.1 γ.1 (theta_series_lie_algebra.bounded_element_satisfies_condition a.l γ.2)
    obtain ⟨α, h3, b, c, h4, h5⟩ := ((double_poly_map.1 ℚ).1 _).1 h1
    refine ⟨γ₀, b, c, h2, h4, h5.trans ?_⟩
    rw [h2, show matrix_quadratic_form_bounds.omega_is_good (theta_series_lie_algebra.submatrix_top_left_sum_type γ.1.1) = theta_series_lie_algebra.submatrix_top_left_sum_type (matrix_quadratic_form_bounds.omega_is_good γ.1.1) from rfl, h5, ((double_poly_map.1 ℚ).2.2 α h3 b c).1]
  choose π b c e1 e2 g_inverse_lipschitz using ex
  have sp := fun γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g => ((choice_q_H_pi_bound g).2.1 γ).1
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_),
    fun γ => ⟨e1 γ, fun v boolean_component_weight => ?_⟩⟩
  · have := congrArg theta_series_lie_algebra.submatrix_top_left_sum_type ((g_inverse_lipschitz (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) (g_inverse_lipschitz γ) (g_inverse_lipschitz δ)).trans (((double_poly_map.1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
    rw [((double_poly_map.1 ℚ).2.2 _ (sp _) _ _).1, ((double_poly_map.1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1] at this
    exact this.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  · have d : (matrix_quadratic_form_bounds.den γ.1.1 (sym v)).det ≠ 0 := by
      rw [ad_J_is_idempotent_cubed.2.2.1 _ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l γ.2), ← e1]
      exact (((choice_q_H_pi_bound g).2.1 _).2 _ boolean_component_weight.2).1
    obtain ⟨a0, a1, -⟩ := ad_J_is_idempotent_cubed.1 _ boolean_component_weight
    have a2 := (ad_J_is_idempotent_cubed.2.1 (theta_series_lie_algebra.delta_i _) boolean_component_weight.2 (theta_series_lie_algebra.abs_ev (sym v)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← g_inverse_lipschitz] at a2
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := ad_J_is_idempotent_cubed.2.1 _ (((choice_q_H_pi_bound g).2.2.2 _ (sp (π γ))).2 (theta_series_lie_algebra.delta_i _) boolean_component_weight.2).1
      (matrix_quadratic_form_bounds.toR (matrix_quadratic_form_bounds.omega_is_good (π γ).1) * theta_series_lie_algebra.abs_ev (sym v) + theta_series_lie_algebra.map_to_real_x (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        (((a.l.seminorm_axioms_2 g r).1 ℝ 0 0 0 0 0 (theta_series_lie_algebra.map_to_real_x (b γ)) (matrix_quadratic_form_bounds.toR (matrix_quadratic_form_bounds.omega_is_good (π γ).1) * theta_series_lie_algebra.abs_ev (sym v)) 0 0).2.2.2.1.smul
          (2 : ℝ)⁻¹)).map ofReal))
    refine ⟨d, ?_⟩
    rw [evaluation_structure_derivation_wronskian_galois_invariance, Set.mem_setOf, ((j.prove_group_action_analyticity _ _).2 _ d).2.1, (choice_q_H_pi_bound _).1, a2, (choice_q_H_pi_bound g).1]
    exact ⟨bound_iterated, k_leq_R_bound⟩

open almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure in
theorem distance_on_geodesic_line {D : data_bundle_almost_complex_lattice_automorphic} (c : group_action_analytic_solution.chart_data_structure D) (M : ℕ) : ∃ a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation, compatible_polynomial_data c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
    AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ bounded_degree_condition_witness_weighted_valuation * auxiliary_element_data = 1 ∧ D.filter_add_step D.y₀ * D.filter_add_step D.y₀ = D.filter_add_step D.y₀ := by
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : vec_2 D.n P := c.B.map C *ᵥ MvPolynomial.X
  let e : vec_2 D.n P → sq_matrix D.n P := fun Z => 1 + ad D.L P Z + (C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (eval v).mapMatrix (e Z) = D.e2 fun i => eval v (Z i) := fun v Z => by
    have a : (eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, data_bundle_almost_complex_lattice_automorphic.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (eval v) _ (Q p q)).trans
      (congrArg (· * eval v (Q p q)) (eval_C _)))
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ v i, eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v => (he v Z).trans (congrArg _ (_root_.funext (one_point_weighted_sum_probabilistic_independence_bounds v)))
  have e2 : ∀ v, (eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (_root_.funext fun i => (map_neg _ _).trans (congrArg _ (one_point_weighted_sum_probabilistic_independence_bounds v i))))
  refine ⟨fun γ v => c.cd (multiplicative_action_instance γ.1 (c.pt v)), (Units.coeHom _).comp (D.tag_of M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, idempotent_padic_matrix_lie_algebra D.mem⟩
  · exact (congrArg c.cd (congrFun automorphic_forms_lie_algebra.root_system_parameters.gl_rep_one _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (group_action_preserves_subset (membership_implies_condition γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.jet_implies _ (membership_implies_condition γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (automorphic_forms_lie_algebra.root_system_parameters.action_composition_group_action_height_bounds_2 _ _) _)
  · have : (eval v).mapMatrix (e (-Z) * e Z) = (eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact e2_product_one D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact J_pm_eigenvalue D.mem _)
    exact congrFun (congrFun this p) q

theorem character_extension_from_conjunction (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (j : six_condition_conjunction_structure) : existence_of_character_extension_automorphic_transfer_framework := fun g r L M B ε => by
  obtain ⟨c, h⟩ := x.chart_data_nonempty B.D
  obtain ⟨a₂, ρ₂, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, pair_relation_preserves_integrality, h₁, h₂⟩ := h M
  obtain ⟨π, hπ⟩ := theta_element a j g r L
  let S : Matrix (Fin (g + r)) (Fin (g + r)) (MvPolynomial (finset_inr_univ (g + r) ⊕ Fin c.N) ℂ) :=
    of fun i k => MvPolynomial.X (.inl (matrix_quadratic_form_bounds.good_uniformization_hypotheses.property_R_monotone_with_params i k))
  have e : ∀ v (T : sq_matrix B.D.n (MvPolynomial _ ℂ)), (T.map (rename Sum.inr)).map (eval (σ := finset_inr_univ (g + r) ⊕ Fin c.N) v) = T.map (eval (v ∘ .inr)) :=
    fun v T => Matrix.ext fun _ _ => eval_rename _ _ _
  have C_times_plus_T_pow : ∀ v, S.map (eval v) = sym (v ∘ .inl) := fun v => Matrix.ext fun i k => (eval_X _).trans (matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_apply_via_unordered_pair (v ∘ .inl) i k).symm
  refine ⟨⟨c, ε, fun γ v => Sum.elim (matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action γ.1.1 (v ∘ .inl)) (a₂ γ.2 (v ∘ .inr)),
    ⟨⟨fun γ => fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1, by simp⟩, fun γ δ => by simp [fromBlocks_multiply, smul_smul, mul_comm, -zsmul_eq_mul]⟩,
    fromBlocks (fromBlocks 1 S 0 1) 0 0 (auxiliary_element_data.map (rename .inr)), fromBlocks (fromBlocks 1 (-S) 0 1) 0 0 (bounded_degree_condition_witness_weighted_valuation.map (rename .inr)),
    ((a.max_bound_bounded_arithmetic_instances_3_2 g r).1.preimage (continuous_linear_map_pi_proj Sum.inl).continuous).inter (c.op.1.preimage (continuous_linear_map_pi_proj Sum.inr).continuous), fun v boolean_component_weight => ⟨?_, fun γ => ?_⟩,
    ⟨?_, by simp [fromBlocks_multiply, h₂.2]⟩, fun γ v => ⟨by rw [(pair_relation_preserves_integrality.1 _ _).1], rfl⟩, fun v => ?_⟩, rfl⟩
  · rw [Prod.snd_one, (h₁ _ boolean_component_weight.2).1]
    exact (congrArg (Sum.elim · _) (j.prove_group_action_analyticity _ _).1).trans (Sum.elim_comp_inl_inr v)
  · obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (hπ γ.1).2 _ boolean_component_weight.1
    obtain ⟨card_le_two_pow_T, -, -, block_matrix_assembly⟩ := (j.prove_group_action_analyticity _ _).2 _ bound_iterated
    obtain ⟨le_two_pow_T, poly_struct_invariance, p_adic_quotient_comp⟩ := (h₁ _ boolean_component_weight.2).2 γ.2
    exact ⟨⟨k_leq_R_bound, le_two_pow_T⟩, analyticAt_sum_elim (constant_matrix_analytic _ card_le_two_pow_T) (constant_matrix_analytic _ poly_struct_invariance), fun δ => congrArg₂ Sum.elim (block_matrix_assembly _).2 (p_adic_quotient_comp _)⟩
  · have := congrArg (rename (R := ℂ) (Sum.inr : _ → finset_inr_univ (g + r) ⊕ Fin c.N)).mapMatrix h₂.1
    rw [map_mul, map_one, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply] at this
    simp [fromBlocks_multiply, this]
  · simp only [fromBlocks_map, e, (pair_relation_preserves_integrality.2 _).1, (pair_relation_preserves_integrality.2 _).2, Matrix.map_neg _ (map_neg (eval v)), C_times_plus_T_pow,
      Matrix.map_one _ (map_zero (eval v)) (map_one _), Matrix.map_zero _ (map_zero (eval v)), and_self]

variable {g r L M : ℕ} {B : augmented_filter_structure g} (G : automorphic_data_structure_automorphic_transfer_framework B r L M)
theorem action_via_norm (γ : group_action_analytic_solution.multiplicative_submultiplicative G.to_transfer_data) {v : group_action_analytic_solution.upper_triangle_function G.to_transfer_data} (h : v ∈ G.to_transfer_data.X) :
    group_action_analytic_solution.extend_action γ v = Sum.elim (matrix_quadratic_form_bounds.good_uniformization_hypotheses.extend_action γ.1.1 (v ∘ .inl)) (G.c.cd (multiplicative_action_instance γ.2.1 (G.c.pt (v ∘ .inr)))) :=
  (group_action_analytic_solution.extend_action_on_domain γ h).trans (G.ha γ v).1
theorem representation_matrix_fromBlocks (R : Type) [CommRing R] (γ : group_action_analytic_solution.multiplicative_submultiplicative G.to_transfer_data) :
    group_action_analytic_solution.coord_is_special R γ = fromBlocks (((G.ε γ.1 : ℤ) : R) • matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special R γ.1.1) 0 0 (γ.2.1.1.map (Int.cast : ℤ → R)) := by
  rw [group_action_analytic_solution.coord_is_special, show G.to_transfer_data.ρ γ = _ from (G.ha γ 0).2]
  ext (i | i) (k | k) <;> simp [matrix_quadratic_form_bounds.good_uniformization_hypotheses.coord_is_special, -zsmul_eq_mul]
end automorphic_transfer_framework.A
