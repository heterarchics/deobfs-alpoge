import Proofs.symmetric_analytic_derivatives

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2 transcendence_flatness_framework)
variable {g M : ℕ}

abbrev embed_lower_right (p : finset_inr_univ g) : valuation_ring_structure g := sym (Pi.single p 1)
def pi_form_sum (p : finset_inr_univ g) (f : Fin g → Fin g → ℂ) : ℂ := ∑ q : Fin g × Fin g, Real.pi * I * embed_lower_right p q.1 q.2 * f q.1 q.2
theorem pi_form_preserves_property {ν : Type} {φ : ν → upper_triangle_function g → ℂ} {b : ℕ} (p : finset_inr_univ g) {f : Fin g → Fin g → upper_triangle_function g → ℂ} (h : ∀ i j, place_type_measure_minkowski_constructions φ b (f i j)) :
    place_type_measure_minkowski_constructions φ b fun v => pi_form_sum p fun i j => f i j v := place_type_measure_minkowski_constructions.G_sum _ fun q => (h q.1 q.2).mu_smul _
theorem pi_form_additive (p : finset_inr_univ g) (f f' : Fin g → Fin g → ℂ) : pi_form_sum p (fun i j => f i j + f' i j) = pi_form_sum p f + pi_form_sum p f' := by
  simp only [pi_form_sum, mul_add, Finset.sum_add_distrib]
theorem pi_form_scalar_sum_exchange (p : finset_inr_univ g) (f : Fin g → Fin g → Fin g → ℂ) (a : Fin g → ℂ) :
    ∑ k, pi_form_sum p (f k) * a k = pi_form_sum p fun i j => ∑ k, f k i j * a k := by
  simp only [pi_form_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
theorem pi_form_symmetrized_bilinear (p : finset_inr_univ g) (x y : Fin g → ℂ) :
    pi_form_sum p (fun i j => y i * x j + y j * x i) = 2 * Real.pi * I * (x ⬝ᵥ embed_lower_right p *ᵥ y) := by
  have h : ∀ x y : Fin g → ℂ, pi_form_sum p (fun i j => y j * x i) = Real.pi * I * (x ⬝ᵥ embed_lower_right p *ᵥ y) := fun x y => by
    simp only [pi_form_sum, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [pi_form_additive, h]
  simp only [mul_comm (y _)]
  rw [h, dotProduct_mulVec y, ← mulVec_transpose, sym_transpose_eq_self, dotProduct_comm]; ring

section
variable (weighted_step_sum : analytic_framework_hypotheses) (e_operator_linear_combination : nondegeneracy_and_determinant_conditions_theta_series_analytic_framework) (hM : delta_integrality_condition g M) (p : finset_inr_univ g) {μ : (analytic_group_data g → ℂ) → upper_triangle_function g → ℂ} (f : mu_axioms μ) {v : upper_triangle_function g} (ratio_le_sum_cross : v ∈ reduction_structure_residue_map_module_structure g)
include weighted_step_sum e_operator_linear_combination hM f ratio_le_sum_cross
theorem moller_character_formula : analytic_at_with_derivative v (shifted_basis_vector M p v) (fun u => μ 1 u / spec_condition_a M u) (pi_form_sum p fun i j => μ (period_matrix_col1 M v i j) v / spec_condition_a M v) := by
  simpa only [Pi.one_apply, mul_one, pi_form_sum] using theta_function_sum_identity weighted_step_sum f ratio_le_sum_cross e_operator_linear_combination hM p (const_one_is_polynomial weighted_step_sum)
theorem moller_column_decomposition : ∃ d : Fin g → ℂ, (∀ j, analytic_at_with_derivative v (shifted_basis_vector M p v) (fun u => μ (fun x => x j) u / spec_condition_a M u) (d j)) ∧
    ∀ k, (d ᵥ* (theta_matrix_first_moment M v)⁻¹) k = pi_form_sum p (fun i j => μ (third_moment_residual M v i j k) v / spec_condition_a M v) +
      ((fun l => μ (projected_coordinate M v l) v / spec_condition_a M v) ᵥ* (embed_lower_right p * (2 * Real.pi * I : ℂ) • place_product_bound M v)) k := by
  refine ⟨fun l => pi_form_sum p fun i j => μ (fun u => period_matrix_col1 M v i j u * u l) v / spec_condition_a M v,
    fun j => theta_function_sum_identity weighted_step_sum f ratio_le_sum_cross e_operator_linear_combination hM p (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum j), fun k => ?_⟩
  have c := fun z i => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum z) (matrix_coefficient_is_polynomial weighted_step_sum M v i)
  have e : ∀ i j, ∑ l, μ (fun u => period_matrix_col1 M v i j u * u l) v / spec_condition_a M v * (theta_matrix_first_moment M v)⁻¹ l k = μ (third_moment_residual M v i j k) v / spec_condition_a M v +
      (place_product_bound M v i k * (μ (projected_coordinate M v j) v / spec_condition_a M v) + place_product_bound M v j k * (μ (projected_coordinate M v i) v / spec_condition_a M v)) := fun i j => by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
    rw [← measure_polynomial_expansion weighted_step_sum f ratio_le_sum_cross (pair_function_is_polynomial weighted_step_sum v i j), ← f.mu_smul, ← f.mu_smul, ← f.add' (member_implies_in_span weighted_step_sum ratio_le_sum_cross) (c _ _) (c _ _),
      ← f.add' (member_implies_in_span weighted_step_sum ratio_le_sum_cross) (triple_function_is_polynomial weighted_step_sum v i j k) (moderate_growth_add weighted_step_sum (c _ _) (c _ _))]
    congr 2; funext u; simp only [period_matrix_col1, third_moment_residual]; ring
  refine (pi_form_scalar_sum_exchange p (fun l i j => μ (fun u => period_matrix_col1 M v i j u * u l) v / spec_condition_a M v) _).trans ?_
  simp only [e]
  rw [pi_form_additive, pi_form_symmetrized_bilinear p _ fun i => place_product_bound M v i k, Matrix.mul_smul, vecMul_smul]
  rfl
end

theorem implies_analyticity_conditions_holds : implies_analyticity_conditions := by
  intro weighted_step_sum linear_combination_polynomials e_operator_linear_combination derivation_ideal_power g M hM
  have equivalence_invariance_statement := moment_conditions_from_parameters weighted_step_sum linear_combination_polynomials derivation_ideal_power hM
  have galois_invariance_of_dense_set := moment_conditions_construction weighted_step_sum derivation_ideal_power hM
  have nb : ∀ v ∈ reduction_structure_residue_map_module_structure g, ∀ᶠ u in 𝓝 v, u ∈ reduction_structure_residue_map_module_structure g := fun v ratio_le_sum_cross => (weighted_step_sum g).2.2.2.2.1.mem_nhds ratio_le_sum_cross
  have ne : ∀ v ∈ reduction_structure_residue_map_module_structure g, ∀ i j c, relation_data_fast_growing_bounds_algebraic M (e_anticommutation i + e_anticommutation j) c 1 v ≠ 0 := fun v ratio_le_sum_cross => ((e_operator_linear_combination g M hM).2.2 v ratio_le_sum_cross).1
  have n1 : ∀ v ∈ reduction_structure_residue_map_module_structure g, ∀ i, relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some i)) 0 1 v ≠ 0 := fun v ratio_le_sum_cross i => by simpa [e_anticommutation] using ne v ratio_le_sum_cross (some i) none 0
  have n0 : ∀ v ∈ reduction_structure_residue_map_module_structure g, spec_condition_a M v ≠ 0 := fun v ratio_le_sum_cross => nonvanishing_of_opaque_evaluation e_operator_linear_combination hM ratio_le_sum_cross 0
  have exponential_growth_bounds_4 : ∀ v ∈ reduction_structure_residue_map_module_structure g, (theta_matrix_first_moment M v).det ≠ 0 := fun v ratio_le_sum_cross => ((e_operator_linear_combination g M hM).2.2 v ratio_le_sum_cross).2.1
  let o : extended_index_type_sieve_bilinear_intersection_axioms g M := fun _ => ⟨0, hM.to_nat_primrec⟩
  have term_inv : ∀ i j, place_type_measure_minkowski_constructions (weighted_root_sum M) 1 fun v => spec_condition_a M v / relation_data_fast_growing_bounds_algebraic M (e_anticommutation i + e_anticommutation j) 0 1 v := fun i j =>
    place_type_measure_minkowski_constructions.G_base_variable (φ := weighted_root_sum M) (.inr (.inr ((i, j), o)))
  have choice_I2_lower_bound : ∀ i, place_type_measure_minkowski_constructions (weighted_root_sum M) 1 fun v => spec_condition_a M v / relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some i)) 0 1 v := fun i => by simpa [e_anticommutation] using term_inv (some i) none
  have h_proj_coord_ratio : ∀ {μ}, mu_axioms μ → ∀ v ∈ reduction_structure_residue_map_module_structure g, ∀ k, μ (projected_coordinate M v k) v / spec_condition_a M v =
      ∑ j, μ (fun x => x j) v / spec_condition_a M v * (theta_matrix_first_moment M v)⁻¹ j k := fun f v ratio_le_sum_cross k => by
    have := measure_polynomial_expansion (M := M) weighted_step_sum f ratio_le_sum_cross (const_one_is_polynomial weighted_step_sum) k
    simp only [Pi.one_apply, one_mul] at this
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← this]
  let d2 := fun (p : finset_inr_univ g) (μ : (analytic_group_data g → ℂ) → upper_triangle_function g → ℂ) v => pi_form_sum p fun i j => μ (period_matrix_col1 M v i j) v / spec_condition_a M v
  let d3 := fun (p : finset_inr_univ g) (μ : (analytic_group_data g → ℂ) → upper_triangle_function g → ℂ) k v => pi_form_sum p fun i j => μ (third_moment_residual M v i j k) v / spec_condition_a M v
  let ρ : finset_inr_univ g → upper_triangle_function g → valuation_ring_structure g := fun p v => of fun l k => (d3 p (relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0) k v -
    (1 : valuation_ring_structure g) l k * d2 p (relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0) v) * (spec_condition_a M v / relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0 1 v)
  have h_minkowski_constructions : ∀ p l k, place_type_measure_minkowski_constructions (weighted_root_sum M) 91 fun v => ρ p v l k := fun p l k =>
    ((pi_form_preserves_property p fun i j => (equivalence_invariance_statement _ _).h_main_implication i j k).sub_2 ((pi_form_preserves_property p (equivalence_invariance_statement _ _).j_cusp_form_discriminant_decay).mu_smul _)).mul (choice_I2_lower_bound l)
  let h : upper_triangle_function g → valuation_ring_structure g := fun v => (2 * Real.pi * I : ℂ) • place_product_bound M v
  have d_a_param : ∀ p, ∀ v ∈ reduction_structure_residue_map_module_structure g, matrix_entrywise_differentiable_theta_series_analytic_framework v (shifted_basis_vector M p v) (theta_matrix_first_moment M) ((ρ p v + embed_lower_right p * h v) * theta_matrix_first_moment M v) := fun p v ratio_le_sum_cross => by
    have hB := mul_nonsing_inv _ (exponential_growth_bounds_4 v ratio_le_sum_cross).isUnit
    choose d hd e using fun l => moller_column_decomposition weighted_step_sum e_operator_linear_combination hM p (equivalence_invariance_statement (e_anticommutation (some l)) 0).f ratio_le_sum_cross
    have k : matrix_entrywise_differentiable_theta_series_analytic_framework v (shifted_basis_vector M p v) (theta_matrix_first_moment M) (of fun l j => (d l j - theta_matrix_first_moment M v l j * d2 p (relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0) v) *
        (spec_condition_a M v / relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0 1 v)) := fun l j => by
      have a := n1 v ratio_le_sum_cross l
      have b := n0 v ratio_le_sum_cross
      refine (((hd l j).map_div_2 (moller_character_formula weighted_step_sum e_operator_linear_combination hM p (equivalence_invariance_statement _ _).f ratio_le_sum_cross) (div_ne_zero a b)).congr
        ((nb v ratio_le_sum_cross).mono fun u hu => div_div_div_cancel_right₀ (n0 u hu) _ _)).eq ?_
      simp only [theta_matrix_first_moment, of_apply, d2]; field_simp
    convert k using 1
    refine Eq.trans (congrArg (· * theta_matrix_first_moment M v) (Eq.symm ?_)) (nonsing_inv_mul_cancel_right _ _ (exponential_growth_bounds_4 v ratio_le_sum_cross).isUnit)
    ext l k
    have a := n1 v ratio_le_sum_cross l
    have b := n0 v ratio_le_sum_cross
    have q : (fun i => relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0 (projected_coordinate M v i) v / spec_condition_a M v) =
        (relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0 1 v / spec_condition_a M v) • Pi.single l 1 := by
      funext i
      rw [h_proj_coord_ratio (equivalence_invariance_statement _ _).f v ratio_le_sum_cross, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_congr eq_comm rfl rfl, ← Matrix.one_apply,
        ← hB, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [theta_matrix_first_moment, of_apply]; field_simp
    have e' := e l k
    rw [q, smul_vecMul, single_one_vecMul, Pi.smul_apply, smul_eq_mul] at e'
    have : (of (fun l j => (d l j - theta_matrix_first_moment M v l j * d2 p (relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0) v) * (spec_condition_a M v / relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0 1 v)) *
        (theta_matrix_first_moment M v)⁻¹) l k = ((d l ᵥ* (theta_matrix_first_moment M v)⁻¹) k - (theta_matrix_first_moment M v * (theta_matrix_first_moment M v)⁻¹) l k * d2 p (relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0) v) *
          (spec_condition_a M v / relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some l)) 0 1 v) := by
      simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hB, e']
    simp only [Matrix.add_apply, ρ, of_apply, d3, h, Matrix.row]; field_simp; ring
  have dA : ∀ p, ∀ v ∈ reduction_structure_residue_map_module_structure g, matrix_entrywise_differentiable_theta_series_analytic_framework v (shifted_basis_vector M p v) (fun u => (theta_matrix_first_moment M u)⁻¹) (-((theta_matrix_first_moment M v)⁻¹ * (ρ p v + embed_lower_right p * h v))) := fun p v ratio_le_sum_cross => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (exponential_growth_bounds_4 v ratio_le_sum_cross).isUnit, Matrix.mul_one] using (d_a_param p v ratio_le_sum_cross).inv_2 (exponential_growth_bounds_4 v ratio_le_sum_cross)
  have h_diff : ∀ p a, ∃ D, place_type_measure_minkowski_constructions (weighted_root_sum M) 200 D ∧ ∀ v ∈ reduction_structure_residue_map_module_structure g, analytic_at_with_derivative v (shifted_basis_vector M p v) (weighted_root_sum M a) (D v) := by
    rintro p (c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩)
    · exact ⟨_, (pi_form_preserves_property p (galois_invariance_of_dense_set c).j_cusp_form_discriminant_decay).mono, fun v ratio_le_sum_cross => moller_character_formula weighted_step_sum e_operator_linear_combination hM p (galois_invariance_of_dense_set c).f ratio_le_sum_cross⟩
    · refine ⟨_, ((pi_form_preserves_property p fun i j => (galois_invariance_of_dense_set c).h_main_implication i j k).mono.sub_2 (place_type_measure_minkowski_constructions.G_sum Finset.univ fun l => ((galois_invariance_of_dense_set c).aeval_ring_hom_transcendence_composite_result l).mul (h_minkowski_constructions p l k))).mono,
        fun v ratio_le_sum_cross => ?_⟩
      obtain ⟨d, hd, e⟩ := moller_column_decomposition weighted_step_sum e_operator_linear_combination hM p (galois_invariance_of_dense_set c).f ratio_le_sum_cross
      refine ((analytic_at_with_derivative.G_sum Finset.univ fun j => (hd j).mul (dA p v ratio_le_sum_cross j k)).congr
        ((nb v ratio_le_sum_cross).mono fun u hu => (h_proj_coord_ratio (galois_invariance_of_dense_set c).f u hu k).symm)).eq ?_
      have q : (fun l => theta_shifted_by_characteristic M c (projected_coordinate M v l) v / spec_condition_a M v) = (fun j => theta_shifted_by_characteristic M c (fun x => x j) v / spec_condition_a M v) ᵥ* (theta_matrix_first_moment M v)⁻¹ :=
        funext (h_proj_coord_ratio (galois_invariance_of_dense_set c).f v ratio_le_sum_cross)
      rw [Finset.sum_add_distrib]
      change (d ᵥ* _) k + ((fun j => theta_shifted_by_characteristic M c (fun x => x j) v / spec_condition_a M v) ᵥ* _) k =
        _ - ((fun l => theta_shifted_by_characteristic M c (projected_coordinate M v l) v / spec_condition_a M v) ᵥ* ρ p v) k
      rw [vecMul_neg, ← vecMul_vecMul, ← q, vecMul_add, e]
      simp only [Pi.neg_apply, Pi.add_apply, h]; ring
    · let a : theta_nonvanishing_bound g M := .inr (.inr ((i, j), c))
      refine ⟨_, (((pi_form_preserves_property p (equivalence_invariance_statement (e_anticommutation i + e_anticommutation j) fun i => c i).j_cusp_form_discriminant_decay).mul ((place_type_measure_minkowski_constructions.G_base_variable a).mul (place_type_measure_minkowski_constructions.G_base_variable a))).int_neg_primrec).mono, fun v ratio_le_sum_cross => ?_⟩
      have a1 := ne v ratio_le_sum_cross i j fun i => c i
      have b := n0 v ratio_le_sum_cross
      refine (((analytic_at_with_derivative.const 1).map_div_2 (moller_character_formula weighted_step_sum e_operator_linear_combination hM p (equivalence_invariance_statement _ _).f ratio_le_sum_cross) (div_ne_zero a1 b)).congr
        (Eventually.of_forall fun u => one_div_div _ _)).eq ?_
      simp only [a, weighted_root_sum]; field_simp; ring
  refine ⟨fun a v ratio_le_sum_cross => ?_, fun p => ⟨fun a => ?_, fun k => ?_, ?_⟩⟩
  · rcases a with c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩
    · exact ((galois_invariance_of_dense_set c).f.and_of_pred _ (const_one_is_polynomial weighted_step_sum) v (member_implies_in_span weighted_step_sum ratio_le_sum_cross)).fun_div ((equivalence_invariance_statement 0 0).f.and_of_pred _ (const_one_is_polynomial weighted_step_sum) v (member_implies_in_span weighted_step_sum ratio_le_sum_cross)) (n0 v ratio_le_sum_cross)
    · obtain ⟨D, -, hD⟩ := h_diff ⟨(k, k), le_rfl⟩ (.inr (.inl (c, k)))
      exact (hD v ratio_le_sum_cross).1
    · exact ((equivalence_invariance_statement 0 0).f.and_of_pred _ (const_one_is_polynomial weighted_step_sum) v (member_implies_in_span weighted_step_sum ratio_le_sum_cross)).fun_div ((equivalence_invariance_statement _ _).f.and_of_pred _ (const_one_is_polynomial weighted_step_sum) v (member_implies_in_span weighted_step_sum ratio_le_sum_cross))
        (ne v ratio_le_sum_cross i j _)
  · obtain ⟨D, h1, h2⟩ := h_diff p a
    exact h1.congr fun v ratio_le_sum_cross => (h2 v ratio_le_sum_cross).2
  · refine (((((pi_form_preserves_property p (equivalence_invariance_statement (e_anticommutation (some k.1.1) + e_anticommutation (some k.1.2)) 0).j_cusp_form_discriminant_decay).mul (term_inv (some k.1.1) (some k.1.2))).sub_2
      ((pi_form_preserves_property p (equivalence_invariance_statement (e_anticommutation (some k.1.1)) 0).j_cusp_form_discriminant_decay).mul (choice_I2_lower_bound k.1.1))).sub_2
      ((pi_form_preserves_property p (equivalence_invariance_statement (e_anticommutation (some k.1.2)) 0).j_cusp_form_discriminant_decay).mul (choice_I2_lower_bound k.1.2))).mu_smul (2 * Real.pi * I)⁻¹).mono.congr fun v ratio_le_sum_cross => ?_
    have and_of_pred := fun q => ((e_operator_linear_combination g M hM).1 q v ratio_le_sum_cross).1
    have s : analytic_at_with_derivative v (shifted_basis_vector M p v) (fun u => u k + teichmuller_product M u k) (taylor_expand_map M v p k) := (analytic_at_with_derivative.add
      ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : finset_inr_univ g => ℂ) k).analyticAt v, rfl⟩ ⟨and_of_pred k, rfl⟩).eq (by
        rw [ContinuousLinearMap.fderiv, taylor_expand_map, of_apply, Pi.add_apply,
          fderiv_pi (φ := fun q u => teichmuller_product M u q) fun q => (and_of_pred q).differentiableAt]
        rfl)
    have x := ((analytic_at_with_derivative.const (2 * Real.pi * I)).mul s).comp analyticAt_cexp (hasDerivAt_exp _)
    have H := fun k => moller_character_formula weighted_step_sum e_operator_linear_combination hM p (equivalence_invariance_statement k 0).f ratio_le_sum_cross
    have a1 := n1 v ratio_le_sum_cross k.1.1
    have a2 := n1 v ratio_le_sum_cross k.1.2
    have a3 := ne v ratio_le_sum_cross (some k.1.1) (some k.1.2) 0
    have b := n0 v ratio_le_sum_cross
    have y := ((H (e_anticommutation (some k.1.1) + e_anticommutation (some k.1.2))).map_div_2 ((H _).mul (H _))
      (mul_ne_zero (div_ne_zero a1 b) (div_ne_zero a2 b))).congr (h := fun u => ex (u k + teichmuller_product M u k))
      ((nb v ratio_le_sum_cross).mono fun u hu => by
        have := n0 u hu; have := n1 u hu k.1.1; have := n1 u hu k.1.2
        simp only [((e_operator_linear_combination g M hM).2.2 u hu).2.2.2 k]; field_simp)
    have z := x.2.symm.trans y.2
    have w : exp (2 * Real.pi * I * (v k + teichmuller_product M v k)) = _ := ((e_operator_linear_combination g M hM).2.2 v ratio_le_sum_cross).2.2.2 k
    rw [w, zero_mul, zero_add] at z
    have t := two_pi_I_ne_zero
    generalize 2 * (Real.pi : ℂ) * I = κ at t z ⊢
    field_simp at z ⊢
    linear_combination z
  · let β : upper_triangle_function g → valuation_ring_structure g := fun v => of fun k l => 2 * Real.pi * I * pi_form_sum p fun i j => relation_data_fast_growing_bounds_algebraic M 0 0 (fourth_moment_residual M v i j k l) v / spec_condition_a M v
    refine ⟨fun v => fromBlocks (-ρ p v) (embed_lower_right p) (β v) (ρ p v)ᵀ, ?_, fun v ratio_le_sum_cross i j => ?_⟩
    · rintro (i | i) (j | j)
      exacts [(h_minkowski_constructions p i j).int_neg_primrec.mono, place_type_measure_minkowski_constructions.const _, ((pi_form_preserves_property p fun a b => (equivalence_invariance_statement 0 0).commutator_prop_imp a b i j).mu_smul _).mono, (h_minkowski_constructions p j i).mono]
    have h1 := nonsing_inv_mul _ (exponential_growth_bounds_4 v ratio_le_sum_cross).isUnit
    have h2 := mul_nonsing_inv _ (exponential_growth_bounds_4 v ratio_le_sum_cross).isUnit
    have h3 : (theta_matrix_first_moment M v)⁻¹ᵀ * (theta_matrix_first_moment M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have h4 : (theta_matrix_first_moment M v)ᵀ * (theta_matrix_first_moment M v)⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have un : ∀ X : valuation_ring_structure g, (theta_matrix_first_moment M v)ᵀ * ((theta_matrix_first_moment M v)⁻¹ᵀ * X * (theta_matrix_first_moment M v)⁻¹) * theta_matrix_first_moment M v = X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    have d_n_times_sum_squared_plus_one : (2 * Real.pi * I : ℂ) • mul_mem_pow_subgroup M v = (theta_matrix_first_moment M v)ᵀ * h v * theta_matrix_first_moment M v := by
      simp only [h, place_product_bound, Matrix.mul_smul, Matrix.smul_mul, un]
    have hT : (h v)ᵀ = h v := by ext i j; simp only [h, transpose_apply, Matrix.smul_apply, matrix_entry_symmetry M v i j]
    have diff_on : matrix_entrywise_differentiable_theta_series_analytic_framework v (shifted_basis_vector M p v) sym ((theta_matrix_first_moment M v)⁻¹ * embed_lower_right p * (theta_matrix_first_moment M v)⁻¹ᵀ) := fun i j => ⟨sym_entry_analytic i j v, by
      rw [← sym_is_symm_inv (X := _ * _ * _) (by simp [transpose_mul, sym_transpose_eq_self, Matrix.mul_assoc])]
      change _ = sym (shifted_basis_vector M p v) i j
      generalize shifted_basis_vector M p v = Δ
      simp only [sym, of_apply]
      split_ifs <;> exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : finset_inr_univ g => ℂ) _).fderiv Δ⟩
    have hom_exists : matrix_entrywise_differentiable_theta_series_analytic_framework v (shifted_basis_vector M p v) (fun u => (2 * Real.pi * I : ℂ) • mul_mem_pow_subgroup M u) ((theta_matrix_first_moment M v)ᵀ * (β v + h v * embed_lower_right p * h v) * theta_matrix_first_moment M v) := by
      have f := (equivalence_invariance_statement 0 0).f
      have hH := member_implies_in_span weighted_step_sum ratio_le_sum_cross
      let D : valuation_ring_structure g := of fun k l => pi_form_sum p fun i j => relation_data_fast_growing_bounds_algebraic M 0 0 (fun u => period_matrix_col1 M v i j u * (u k * u l)) v / spec_condition_a M v
      have e : (2 * Real.pi * I : ℂ) • ((theta_matrix_first_moment M v)⁻¹ᵀ * D * (theta_matrix_first_moment M v)⁻¹) = β v + h v * embed_lower_right p * h v := by
        ext k l
        have c := fun z i j => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum z) (pair_function_is_polynomial (M := M) weighted_step_sum v i j)
        have e1 : ∀ i j, ∑ b, (∑ a, relation_data_fast_growing_bounds_algebraic M 0 0 (fun u => period_matrix_col1 M v i j u * (u a * u b)) v / spec_condition_a M v * (theta_matrix_first_moment M v)⁻¹ a k) *
            (theta_matrix_first_moment M v)⁻¹ b l = relation_data_fast_growing_bounds_algebraic M 0 0 (fourth_moment_residual M v i j k l) v / spec_condition_a M v + (place_product_bound M v i l * place_product_bound M v k j + place_product_bound M v j l * place_product_bound M v k i) := by
          intro i j
          have b := n0 v ratio_le_sum_cross
          have r : ∀ b, ∑ a, relation_data_fast_growing_bounds_algebraic M 0 0 (fun u => period_matrix_col1 M v i j u * (u a * u b)) v * (theta_matrix_first_moment M v)⁻¹ a k =
              relation_data_fast_growing_bounds_algebraic M 0 0 (fun u => period_matrix_col1 M v i j u * projected_coordinate M v k u * u b) v := fun b => by
            have := measure_polynomial_expansion (M := M) weighted_step_sum f ratio_le_sum_cross (moderate_growth_mul weighted_step_sum (pair_function_is_polynomial (M := M) weighted_step_sum v i j) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum b)) k
            refine (Finset.sum_congr rfl fun a _ => ?_).trans (this.symm.trans ?_)
            · congr 2; funext u; ring
            · congr 1; funext u; ring
          simp only [div_mul_eq_mul_div, ← Finset.sum_div, r]
          rw [← measure_polynomial_expansion weighted_step_sum f ratio_le_sum_cross (moderate_growth_mul weighted_step_sum (pair_function_is_polynomial weighted_step_sum v i j) (matrix_coefficient_is_polynomial weighted_step_sum M v k)), div_add' _ _ _ b]
          have s := f.G_sum weighted_step_sum hH Finset.univ ![1, place_product_bound M v i k, place_product_bound M v i l, place_product_bound M v j k, place_product_bound M v j l, place_product_bound M v k l,
            place_product_bound M v i l * place_product_bound M v k j + place_product_bound M v j l * place_product_bound M v k i]
            (F := ![fourth_moment_residual M v i j k l, period_matrix_col1 M v j l, period_matrix_col1 M v j k, period_matrix_col1 M v i l, period_matrix_col1 M v i k, period_matrix_col1 M v i j, 1]) fun r => by
              fin_cases r
              exacts [quadruple_function_is_polynomial weighted_step_sum v _ _ _ _, pair_function_is_polynomial weighted_step_sum v _ _, pair_function_is_polynomial weighted_step_sum v _ _, pair_function_is_polynomial weighted_step_sum v _ _, pair_function_is_polynomial weighted_step_sum v _ _, pair_function_is_polynomial weighted_step_sum v _ _,
                const_one_is_polynomial weighted_step_sum]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, theta_function_vanishing_at_zero weighted_step_sum ratio_le_sum_cross e_operator_linear_combination hM, mul_zero,
            zero_add, add_zero, one_mul] at s
          rw [spec_condition_a, ← s]; congr 2; funext u
          simp only [fourth_moment_residual, period_matrix_col1, Pi.one_apply, matrix_entry_symmetry M v j k, matrix_entry_symmetry M v i k]; ring
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * D), Matrix.mul_apply (N := D), transpose_apply, D,
          of_apply, mul_comm ((theta_matrix_first_moment M v)⁻¹ _ k), pi_form_scalar_sum_exchange, e1]
        rw [pi_form_additive, pi_form_symmetrized_bilinear p (fun j => place_product_bound M v k j) fun i => place_product_bound M v i l, mul_add, Matrix.mul_assoc]
        simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rfl
      rw [← e, Matrix.mul_smul, Matrix.smul_mul, un]
      exact fun k l => ((analytic_at_with_derivative.const _).mul (theta_function_sum_identity weighted_step_sum f ratio_le_sum_cross e_operator_linear_combination hM p (moderate_growth_mul weighted_step_sum (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum k) (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum l)))).eq (by
        rw [zero_mul, zero_add]; rfl)
    have formal_derivative_coeffwise : matrix_entrywise_differentiable_theta_series_analytic_framework v (shifted_basis_vector M p v) (fun u => (theta_matrix_first_moment M u)ᵀ) ((theta_matrix_first_moment M v)ᵀ * ((ρ p v)ᵀ + h v * embed_lower_right p)) := fun i j =>
      (d_a_param p v ratio_le_sum_cross j i).eq (by
        rw [← transpose_apply (_ * _), transpose_mul, transpose_add, transpose_mul, hT, sym_transpose_eq_self])
    have := ((((matrix_entrywise_differentiable_theta_series_analytic_framework.const 1).fin_curry_equiv diff_on (matrix_entrywise_differentiable_theta_series_analytic_framework.const 0) (matrix_entrywise_differentiable_theta_series_analytic_framework.const 1)).mul ((matrix_entrywise_differentiable_theta_series_analytic_framework.const 1).fin_curry_equiv (matrix_entrywise_differentiable_theta_series_analytic_framework.const 0) hom_exists (matrix_entrywise_differentiable_theta_series_analytic_framework.const 1))).mul
      ((dA p v ratio_le_sum_cross).fin_curry_equiv (matrix_entrywise_differentiable_theta_series_analytic_framework.const 0) (matrix_entrywise_differentiable_theta_series_analytic_framework.const 0) formal_derivative_coeffwise) i j).2
    rw [d_n_times_sum_squared_plus_one, block_matrix_identity h1 h2 h3, ← d_n_times_sum_squared_plus_one] at this
    exact this

end approximation_growth_bounds.P
