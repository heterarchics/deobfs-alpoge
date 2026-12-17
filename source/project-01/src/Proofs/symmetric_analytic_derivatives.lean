import Proofs.hermite_theta_moment

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2 transcendence_flatness_framework)
variable {g : ℕ}

theorem sym_preserves_symmetry (v : upper_triangle_function g) (i j : Fin g) : sym v j i = sym v i j := by
  simp only [sym, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem sym_transpose_eq_self (v : upper_triangle_function g) : (sym v)ᵀ = sym v := by ext i j; exact sym_preserves_symmetry v i j
theorem sym_is_symm_inv {X : valuation_ring_structure g} (h : Xᵀ = X) : sym (main_result_3_2 X) = X := by
  ext i j; simp only [sym, main_result_3_2, of_apply]; split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem sym_entry_analytic (i j : Fin g) (v : upper_triangle_function g) : AnalyticAt ℂ (fun u => sym u i j) v := by
  simp only [sym, of_apply]; split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : finset_inr_univ g => ℂ) _).analyticAt v

def analytic_at_with_derivative (v Δ : upper_triangle_function g) (f : upper_triangle_function g → ℂ) (f' : ℂ) : Prop := AnalyticAt ℂ f v ∧ fderiv ℂ f v Δ = f'
namespace analytic_at_with_derivative
variable {v Δ : upper_triangle_function g} {f h : upper_triangle_function g → ℂ} {f' h' : ℂ}
theorem const (z : ℂ) : analytic_at_with_derivative v Δ (fun _ => z) 0 := ⟨analyticAt_const, by simp⟩
theorem eq (a : analytic_at_with_derivative v Δ f f') (e : f' = h') : analytic_at_with_derivative v Δ f h' := e ▸ a
theorem congr (a : analytic_at_with_derivative v Δ f f') (e : f =ᶠ[𝓝 v] h) : analytic_at_with_derivative v Δ h f' := ⟨a.1.congr e, by rw [← e.fderiv_eq]; exact a.2⟩
theorem add (a : analytic_at_with_derivative v Δ f f') (b : analytic_at_with_derivative v Δ h h') : analytic_at_with_derivative v Δ (fun u => f u + h u) (f' + h') :=
  ⟨a.1.fun_add b.1, by rw [fderiv_fun_add a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]⟩
theorem mul (a : analytic_at_with_derivative v Δ f f') (b : analytic_at_with_derivative v Δ h h') : analytic_at_with_derivative v Δ (fun u => f u * h u) (f' * h v + f v * h') :=
  ⟨a.1.fun_mul b.1, by rw [fderiv_fun_mul a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]; ring⟩
theorem G_sum {ι : Type} (s : Finset ι) {F : ι → upper_triangle_function g → ℂ} {F' : ι → ℂ} (a : ∀ i, analytic_at_with_derivative v Δ (F i) (F' i)) :
    analytic_at_with_derivative v Δ (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, F' i) :=
  ⟨Finset.analyticAt_fun_sum _ fun i _ => (a i).1, by
    rw [fderiv_fun_sum fun i _ => (a i).1.differentiableAt]; simp [fun i => (a i).2]⟩
theorem comp (a : analytic_at_with_derivative v Δ f f') {k : ℂ → ℂ} {k' : ℂ} (hk : AnalyticAt ℂ k (f v)) (d : HasDerivAt k k' (f v)) :
    analytic_at_with_derivative v Δ (fun u => k (f u)) (k' * f') :=
  ⟨hk.comp a.1, by
    have := (d.comp_hasFDerivAt v a.1.differentiableAt.hasFDerivAt).fderiv
    rw [show (fun u => k (f u)) = k ∘ f from rfl, this]; simp [a.2]⟩
theorem map_div_2 (a : analytic_at_with_derivative v Δ f f') (b : analytic_at_with_derivative v Δ h h') (n : h v ≠ 0) :
    analytic_at_with_derivative v Δ (fun u => f u / h u) (f' / h v - f v / h v * (h' / h v)) := by
  simp only [div_eq_mul_inv]
  exact (a.mul (b.comp (analyticAt_inv n) (hasDerivAt_inv n))).eq (by ring)
end analytic_at_with_derivative
def matrix_entrywise_differentiable_theta_series_analytic_framework {m n : Type} (v Δ : upper_triangle_function g) (F : upper_triangle_function g → Matrix m n ℂ) (F' : Matrix m n ℂ) : Prop :=
  ∀ i j, analytic_at_with_derivative v Δ (fun u => F u i j) (F' i j)
theorem matrix_entrywise_differentiable_theta_series_analytic_framework.mul {m n k : Type} [Fintype n] {v Δ : upper_triangle_function g} {F : upper_triangle_function g → Matrix m n ℂ} {H : upper_triangle_function g → Matrix n k ℂ} {F' H'}
    (a : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ F F') (b : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ H H') : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ (fun u => F u * H u) (F' * H v + F v * H') := fun i j =>
  (analytic_at_with_derivative.G_sum _ fun l => (a i l).mul (b l j)).eq (by simp [Matrix.mul_apply, Finset.sum_add_distrib])
theorem matrix_entrywise_differentiable_theta_series_analytic_framework.const {m n : Type} {v Δ : upper_triangle_function g} (A : Matrix m n ℂ) : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ (fun _ => A) 0 := fun _ _ => analytic_at_with_derivative.const _
theorem matrix_entrywise_differentiable_theta_series_analytic_framework.fin_curry_equiv {v Δ : upper_triangle_function g} {A B C D : upper_triangle_function g → valuation_ring_structure g} {A' B' C' D'} (a : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ A A') (b : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ B B') (c : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ C C')
    (d : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ D D') : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ (fun u => fromBlocks (A u) (B u) (C u) (D u)) (fromBlocks A' B' C' D') := by
  rintro (i | i) (j | j)
  exacts [a i j, b i j, c i j, d i j]
theorem det_analytic {n : Type} [Fintype n] [DecidableEq n] {v : upper_triangle_function g} {F : upper_triangle_function g → Matrix n n ℂ}
    (a : ∀ i j, AnalyticAt ℂ (fun u => F u i j) v) : AnalyticAt ℂ (fun u => (F u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
theorem inverse_entry_formula_theta_series_analytic_framework {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (i j : n) :
    B⁻¹ i j = B.det⁻¹ * (B.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
theorem matrix_entrywise_differentiable_theta_series_analytic_framework.inv_2 {v Δ : upper_triangle_function g} {B : upper_triangle_function g → valuation_ring_structure g} {B'} (b : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ B B') (n : (B v).det ≠ 0) :
    matrix_entrywise_differentiable_theta_series_analytic_framework v Δ (fun u => (B u)⁻¹) (-((B v)⁻¹ * B' * (B v)⁻¹)) := by
  have d := det_analytic fun i j => (b i j).1
  have a : matrix_entrywise_differentiable_theta_series_analytic_framework v Δ (fun u => (B u)⁻¹) (of fun i j => fderiv ℂ (fun u => (B u)⁻¹ i j) v Δ) := fun i j => ⟨by
    refine ((d.fun_inv n).fun_mul (det_analytic (F := fun u => (B u).updateRow j (Pi.single i 1)) fun k l => ?_)).congr
      (Eventually.of_forall fun u => (inverse_entry_formula_theta_series_analytic_framework (B u) i j).symm)
    simp only [updateRow_apply]; split_ifs
    exacts [analyticAt_const, (b k l).1], rfl⟩
  have e : _ = (0 : valuation_ring_structure g) := Matrix.ext fun i j => ((a.mul b i j).congr (h := fun _ => (1 : valuation_ring_structure g) i j)
    ((d.continuousAt.eventually_ne n).mono fun u hu => by simp only [nonsing_inv_mul _ hu.isUnit])).2.symm.trans (analytic_at_with_derivative.const _).2
  convert a using 1
  rw [← neg_mul, ← eq_neg_of_add_eq_zero_left e, Matrix.mul_assoc, mul_nonsing_inv _ n.isUnit, Matrix.mul_one]

theorem block_matrix_identity {τ A B A' B' h E ρ ρ' β : valuation_ring_structure g} (h1 : A * B = 1) (h2 : B * A = 1) (h3 : A' * B' = 1) :
    ((fromBlocks 0 (A * E * A') 0 0 : real_matrix g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : real_matrix g ℂ) + (fromBlocks 1 τ 0 1 : real_matrix g ℂ) *
      (fromBlocks 0 0 (B' * (β + h * E * h) * B) 0 : real_matrix g ℂ)) * (fromBlocks A 0 0 B' : real_matrix g ℂ) +
      (fromBlocks 1 τ 0 1 : real_matrix g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : real_matrix g ℂ) *
        (fromBlocks (-(A * (ρ + E * h))) 0 0 (B' * (ρ' + h * E)) : real_matrix g ℂ) =
    (fromBlocks 1 τ 0 1 : real_matrix g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : real_matrix g ℂ) * (fromBlocks A 0 0 B' : real_matrix g ℂ) *
      (fromBlocks (-ρ) E β ρ' : real_matrix g ℂ) := by
  have pair_two_eq_add : ∀ X : valuation_ring_structure g, B * (A * X) = X := fun X => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have pair_three_eq_mul : ∀ X : valuation_ring_structure g, A' * (B' * X) = X := fun X => by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add, mul_add, add_mul, mul_neg, neg_add, Matrix.mul_assoc, pair_two_eq_add, pair_three_eq_mul, h2, h3, fromBlocks_inj]
  refine ⟨by abel, by abel, by abel, by abel⟩

variable {M : ℕ}
structure combinatorial_structure_probabilistic_independence_bounds_2 (M : ℕ) (μ : (analytic_group_data g → ℂ) → upper_triangle_function g → ℂ) : Prop where
  f : mu_axioms μ
  aeval_ring_hom_transcendence_composite_result : ∀ i, place_type_measure_minkowski_constructions (weighted_root_sum M) 1 fun v => μ (projected_coordinate M v i) v / spec_condition_a M v
  j_cusp_form_discriminant_decay : ∀ i j, place_type_measure_minkowski_constructions (weighted_root_sum M) 90 fun v => μ (period_matrix_col1 M v i j) v / spec_condition_a M v
  h_main_implication : ∀ i j k, place_type_measure_minkowski_constructions (weighted_root_sum M) 90 fun v => μ (third_moment_residual M v i j k) v / spec_condition_a M v
  commutator_prop_imp : ∀ i j k l, place_type_measure_minkowski_constructions (weighted_root_sum M) 90 fun v => μ (fourth_moment_residual M v i j k l) v / spec_condition_a M v
section
variable (weighted_step_sum : analytic_framework_hypotheses)
include weighted_step_sum
theorem pair_function_is_polynomial (v : upper_triangle_function g) (i j : Fin g) : test_data (period_matrix_col1 M v i j) :=
  poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_mul weighted_step_sum (matrix_coefficient_is_polynomial weighted_step_sum M v i) (matrix_coefficient_is_polynomial weighted_step_sum M v j)) (const_satisfies_growth weighted_step_sum _)
theorem triple_function_is_polynomial (v : upper_triangle_function g) (i j k : Fin g) : test_data (third_moment_residual M v i j k) :=
  have c := fun z i => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum z) (matrix_coefficient_is_polynomial weighted_step_sum M v i)
  poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_mul weighted_step_sum (moderate_growth_mul weighted_step_sum (matrix_coefficient_is_polynomial weighted_step_sum M v i) (matrix_coefficient_is_polynomial weighted_step_sum M v j)) (matrix_coefficient_is_polynomial weighted_step_sum M v k))
    (moderate_growth_add weighted_step_sum (moderate_growth_add weighted_step_sum (c _ _) (c _ _)) (c _ _))
theorem quadruple_function_is_polynomial (v : upper_triangle_function g) (i j k l : Fin g) : test_data (fourth_moment_residual M v i j k l) :=
  have c := fun z i j => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum z) (pair_function_is_polynomial (M := M) weighted_step_sum v i j)
  poly_fun_sub_is_polynomial weighted_step_sum (poly_fun_sub_is_polynomial weighted_step_sum (moderate_growth_mul weighted_step_sum (pair_function_is_polynomial weighted_step_sum v i j) (pair_function_is_polynomial weighted_step_sum v k l))
    (moderate_growth_add weighted_step_sum (moderate_growth_add weighted_step_sum (moderate_growth_add weighted_step_sum (c _ _ _) (c _ _ _)) (c _ _ _)) (c _ _ _))) (const_satisfies_growth weighted_step_sum _)
theorem moment_conditions_construction (derivation_ideal_power : equivalence_invariance_statement) (hM : delta_integrality_condition g M) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : combinatorial_structure_probabilistic_independence_bounds_2 M (theta_shifted_by_characteristic M c) :=
  ⟨coeff_function_is_polynomial weighted_step_sum M c, fun i => place_type_measure_minkowski_constructions.G_base_variable (φ := weighted_root_sum M) (.inr (.inl (c, i))), fun i j => (derivation_ideal_power g M hM c i j i i).1,
    fun i j k => (derivation_ideal_power g M hM c i j k i).2.1, fun i j k l => (derivation_ideal_power g M hM c i j k l).2.2⟩
theorem moment_conditions_from_parameters (linear_combination_polynomials : box_closure_properties) (derivation_ideal_power : equivalence_invariance_statement) (hM : delta_integrality_condition g M) (k : Fin g → ℤ) (c : fin_g_coproduct g → ℕ) : combinatorial_structure_probabilistic_independence_bounds_2 M (relation_data_fast_growing_bounds_algebraic M k c) := by
  obtain ⟨z, -, hz⟩ := linear_combination_polynomials g M k c hM.to_nat_primrec hM.computable_binary_composition_computable_function_closure_5
  have t : ∀ {b} {F : upper_triangle_function g → analytic_group_data g → ℂ}, (∀ v, test_data (F v)) → (∀ d, place_type_measure_minkowski_constructions (weighted_root_sum M) b fun v => theta_shifted_by_characteristic M d (F v) v / spec_condition_a M v) →
      place_type_measure_minkowski_constructions (weighted_root_sum M) b fun v => relation_data_fast_growing_bounds_algebraic M k c (F v) v / spec_condition_a M v := fun h1 h2 =>
    (place_type_measure_minkowski_constructions.G_sum Finset.univ fun d => (h2 d).mu_smul (z d)).congr fun v ratio_le_sum_cross => by
      rw [hz _ (h1 v) v (member_implies_in_span weighted_step_sum ratio_le_sum_cross), Finset.sum_div]; simp only [mul_div_assoc]
  have J := moment_conditions_construction weighted_step_sum derivation_ideal_power hM
  exact ⟨weighted_sum_is_polynomial weighted_step_sum hM k c, fun i => t (fun v => matrix_coefficient_is_polynomial weighted_step_sum M v i) fun d => (J d).aeval_ring_hom_transcendence_composite_result i,
    fun i j => t (fun v => pair_function_is_polynomial weighted_step_sum v i j) fun d => (J d).j_cusp_form_discriminant_decay i j,
    fun i j k => t (fun v => triple_function_is_polynomial weighted_step_sum v i j k) fun d => (J d).h_main_implication i j k,
    fun i j k l => t (fun v => quadruple_function_is_polynomial weighted_step_sum v i j k l) fun d => (J d).commutator_prop_imp i j k l⟩

variable {μ : (analytic_group_data g → ℂ) → upper_triangle_function g → ℂ} (f : mu_axioms μ) {v : upper_triangle_function g} (ratio_le_sum_cross : v ∈ reduction_structure_residue_map_module_structure g)
include f ratio_le_sum_cross
theorem measure_polynomial_expansion {F : analytic_group_data g → ℂ} (hF : test_data F) (k : Fin g) :
    μ (fun u => F u * projected_coordinate M v k u) v = ∑ j, μ (fun u => F u * u j) v * (theta_matrix_first_moment M v)⁻¹ j k := by
  simp only [mul_comm (μ _ v)]
  rw [← f.G_sum weighted_step_sum (member_implies_in_span weighted_step_sum ratio_le_sum_cross) _ _ fun j => moderate_growth_mul weighted_step_sum hF (coordinate_projection_is_polynomial_theta_series_analytic_framework weighted_step_sum j)]
  congr 1; funext u
  simp only [projected_coordinate, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
omit f in
theorem theta_function_vanishing_at_zero (e_operator_linear_combination : nondegeneracy_and_determinant_conditions_theta_series_analytic_framework) (hM : delta_integrality_condition g M) (i j : Fin g) : relation_data_fast_growing_bounds_algebraic M 0 0 (period_matrix_col1 M v i j) v = 0 := by
  have := (weighted_sum_is_polynomial weighted_step_sum hM 0 0).G_sum weighted_step_sum (member_implies_in_span weighted_step_sum ratio_le_sum_cross) Finset.univ ![1 / 4, -1 / 4]
    fun r => hermite_polynomial_family_satisfies_property (M := M) weighted_step_sum (![Pi.single i 1 + Pi.single j 1, Pi.single i 1 - Pi.single j 1] r) v 2
  simp only [quartic_hermite_vanishing weighted_step_sum e_operator_linear_combination hM _ ratio_le_sum_cross, mul_zero, Finset.sum_const_zero] at this
  rw [← this]; congr 1; funext u
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, hermite_polynomial_family, linearized_direction_expansion, quadratic_form_value_of_w, period_matrix_col1, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Pi.single_apply, matrix_entry_symmetry M v i j]; ring
theorem theta_function_sum_identity (e_operator_linear_combination : nondegeneracy_and_determinant_conditions_theta_series_analytic_framework) (hM : delta_integrality_condition g M) (p : finset_inr_univ g) {F : analytic_group_data g → ℂ} (hF : test_data F) :
    analytic_at_with_derivative v (shifted_basis_vector M p v) (fun u => μ F u / spec_condition_a M u) (∑ q : Fin g × Fin g, Real.pi * I * sym (Pi.single p 1) q.1 q.2 *
      (μ (fun u => period_matrix_col1 M v q.1 q.2 u * F u) v / spec_condition_a M v)) := by
  have hH := member_implies_in_span weighted_step_sum ratio_le_sum_cross
  have e : ∀ u : analytic_group_data g, u ⬝ᵥ sym (shifted_basis_vector M p v) *ᵥ u = ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * period_matrix_col1 M v q.1 q.2 u +
      ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * place_product_bound M v q.1 q.2 := fun u => by
    rw [shifted_basis_vector, sym_is_symm_inv (by simp [transpose_mul, sym_transpose_eq_self, Matrix.mul_assoc]), ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u, mulVec_transpose, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum, period_matrix_col1, projected_coordinate]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have d : ∀ {μ}, mu_axioms μ → ∀ {F}, test_data F → analytic_at_with_derivative v (shifted_basis_vector M p v) (μ F) (Real.pi * I * (∑ q : Fin g × Fin g,
      sym (Pi.single p 1) q.1 q.2 * μ (fun u => period_matrix_col1 M v q.1 q.2 u * F u) v +
      (∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * place_product_bound M v q.1 q.2) * μ F v)) := fun f F hF =>
    ⟨f.and_of_pred F hF v hH, by
      have t := fun q : Fin g × Fin g => moderate_growth_mul weighted_step_sum (pair_function_is_polynomial (M := M) weighted_step_sum v q.1 q.2) hF
      rw [f.frame_derivation_id F hF v hH, ← f.G_sum weighted_step_sum hH _ _ t, ← f.mu_smul _ F,
        ← f.add' hH (poly_fun_finset_sum_is_polynomial weighted_step_sum _ fun q => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (t q)) (moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) hF)]
      simp only [e, add_mul, Finset.sum_mul _ _ (F _), mul_assoc]⟩
  have h0 : spec_condition_a M v ≠ 0 := nonvanishing_of_opaque_evaluation e_operator_linear_combination hM ratio_le_sum_cross 0
  refine ((d f hF).map_div_2 (d (weighted_sum_is_polynomial weighted_step_sum hM 0 0) (const_one_is_polynomial weighted_step_sum)) h0).eq ?_
  have z := theta_function_vanishing_at_zero weighted_step_sum ratio_le_sum_cross e_operator_linear_combination hM
  simp only [Pi.one_apply, mul_one, z, mul_zero, Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum,
    ← mul_div_assoc, ← Finset.sum_div]
  change _ / spec_condition_a M v - _ * (_ * (_ * (_ * spec_condition_a M v))) / spec_condition_a M v = _
  change _ - _ / spec_condition_a M v * _ / _ = _
  field_simp; ring
end

end approximation_growth_bounds.P
