import Proofs.shimura_motivic_growth_conditions
import Proofs.operator_diagonalization
import Proofs.linear_map_determinant_props

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S automorphic_transfer_framework.linear_map_determinant_properties augmented_filter_structure
open matrix_quadratic_form_bounds (matrix_over triplet_structure tau_matrix)
open theta_series_lie_algebra (make_tuple real_cast_bound_at_level submodule_of_sub seminorm_axioms)
section
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ x : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
theorem regular_p_divisibility_factorization (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (o : poly_p D ℂ *ᵥ x = 0) : ∃ S, complex_matrix_linear_combination e x = submodule_of_sub 0 0 (orbit_embedding e x) S := by
  obtain ⟨v, S, h⟩ := submatrix_is_type_A e a.l.seminorm_axioms_2 (identity_map_ofReal x)
  obtain ⟨S', h'⟩ := pair_with_shift e a.l.seminorm_axioms_2 (double_poly_map x)
  have : complex_matrix_linear_combination e x = submodule_of_sub 0 0 v (S + S') := by
    conv_lhs => rw [← c_vertex_element (D := D) x, o, zero_add, map_add, h, h', add_compat_linear_map_determinant_properties _ _ _ _ a.l.seminorm_axioms_2]
    simp
  exact ⟨_, matrix_construction_matches e this ▸ this⟩
theorem determinant_factorization_formula {q d : ℕ} (ε : Fin r → Fin q) (M : seminorm_axioms) {lam : triplet_structure (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
    {main_structure_valuation_subgroup_factorization : vec_2 g ℂ →ₗ[ℂ] Fin q → vec_2 n ℂ} (hm : ∀ b, (∀ t, main_structure_valuation_subgroup_factorization b t ∈ G D ℂ 1) ∧
      vec_single_of_vanishing e ε (main_structure_valuation_subgroup_factorization b) = fromRows (1 : triplet_structure g) (0 : triplet_structure g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : triplet_structure (g + r)) {Γ : sq_matrix n ℂ} {δ : sq_matrix B.D.n ℂ} {γ : matrix_over g ℂ} (ha : map_int_poly_to_rat ℂ e.α * Γ = δ * map_int_poly_to_rat ℂ e.α)
    (hr : ∀ x ∈ G D ℂ 1, ∃ S, complex_matrix_linear_combination e (Γ *ᵥ x) = submodule_of_sub 0 0 (γ * orbit_embedding e x) S) (h2 : ∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) :
    LinearMap.det (topologically_generates e ε lam (K * map_int_poly_to_rat ℂ e.α) T ∘ₗ prod_X_sub_C q Γ ∘ₗ C_complex C₁ main_structure_valuation_subgroup_factorization) =
      (K * δ * (map_int_poly_to_rat ℂ e.α * C₁)).det ^ q * (tau_matrix (theta_series_lie_algebra.delta_i T) * γ * fromRows (1 : triplet_structure g) (0 : triplet_structure g)).det := by
  rw [triangular_matrix_det_equals_product _ (prod_X_sub_C q (K * δ * (map_int_poly_to_rat ℂ e.α * C₁))), det_block_diagonal_map, triangular_matrix_det_equals_product _ (toLin' (tau_matrix (theta_series_lie_algebra.delta_i T) * γ * fromRows (1 : triplet_structure g) (0 : triplet_structure g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (vec_2 g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (main_structure_valuation_subgroup_factorization 0 t + c t)))) = c t
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, h2 _ (c t).2, hl]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (main_structure_valuation_subgroup_factorization b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S boolean_component_weight using fun t => submatrix_is_type_A e M ((hm b).1 t)
    choose S' hS using fun t => pair_with_shift e M (c t).2
    choose S'' hT using fun t => hr _ ((hm b).1 t)
    rw [← mulVec_mulVec, ← (hm b).2, matrix_vector_product_identity e ε boolean_component_weight]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, Y_apply, mulVec_add, h2 _ (c _).2, map_add, hT, hS, add_compat_linear_map_determinant_properties _ _ _ _ M, add_zero, add_zero, add_zero, block_matrix_upper_left_entry,
      Matrix.mul_assoc, matrix_construction_matches e (boolean_component_weight _)]
  · refine fun x y => funext fun t => ?_
    change (K * map_int_poly_to_rat ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (main_structure_valuation_subgroup_factorization y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, kernel_membership_annihilated e ((hm _).1 _), kernel_membership_annihilated e (y.2 t).2, mulVec_zero, add_zero]
end

theorem p_adic_norm_formula (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (property_N : structural_axioms) : m_def_14 := fun n D μ₀ h₀ g r B 𝔲 e => by
  obtain ⟨good_point_struct, M2, block_matrix_type, valuation_integral_closure_convergence, l1, choice_q_H_pi_bound, hc⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨a.l.seminorm_axioms_2, a.l.symplectic_embedding_axioms_2, a.l.orbit_decomposition_axioms_2, a.l.complex_conjugation_axioms_2, a.G.f.complexification_tensor_lift, a.G.f.gram_det_bounds, x.hc⟩
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), (0 < q ∧ q ≤ r + 1) ∧ Function.Injective ε ∧
      ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, ⟨one_pos, le_rfl⟩, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, ⟨r.succ_pos, Nat.le_succ _⟩, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, c₀, c0, -, ⟨C, hC⟩, fr⟩ := x.congruence_lift_step B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := alpha_star_has_right_inverse e
  obtain ⟨main_structure_valuation_subgroup_factorization, hm⟩ := injective_lift_with_group_constraint e ε hε
  obtain ⟨lam, hl⟩ := left_inverse_of_evaluation_map e good_point_struct
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (almost_complex_lattice_automorphic.good_dim B.D.L B.D.y₀)) ℂ) (δ δ' : sq_matrix B.D.n ℂ), δᵀ * transpose_relation B.D.L ℂ * δ = transpose_relation B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * transpose_relation B.D.L ℂ * δ * (map_int_poly_to_rat ℂ e.α * (β * ((transpose_relation B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : transpose_relation B.D.L ℂ * δ = δ'ᵀ * transpose_relation B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (map_int_poly_to_rat ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (M_nonsingular B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ y = good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ affine_set D μ₀, LinearMap.det (topologically_generates e ε lam ((good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ).2)ᵀ * transpose_relation B.D.L ℂ * map_int_poly_to_rat ℂ e.α) (e.σ μ).1 ∘ₗ
      C_complex (β * ((transpose_relation B.D.L ℂ)⁻¹ * Cᵀ)) main_structure_valuation_subgroup_factorization) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (C_complex _ _), show LinearMap.id = prod_X_sub_C q (1 : sq_matrix n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, det_composition_formula e ε good_point_struct hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, make_tuple]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (sigma_mu_properties_linear_map_determinant_properties e h).2.1, tau_matrix]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : matrix_factorization_of_submodule D μ₀ μ F) => det_ratio_via_linear_equivalence (prod_X_sub_C q (of F)ᵀ) _ _ (fun p =>
    (height_inv_le (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨prod_X_sub_C q R p, funext fun t => by rw [block_diagonal_map_eval, block_diagonal_map_eval, mulVec_mulVec, a, one_mulVec]⟩)
    (kernel_equivalence e ε good_point_struct hl valuation_integral_closure_convergence l1 hc property_N h₀ hs f (fr _ (sigma_mu_properties_linear_map_determinant_properties e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  obtain ⟨κ⟩ := let ⟨_, l, _⟩ := (property_linear_map_determinant_properties_2 a x property_N n D μ₀ h₀ g r B 𝔲 e _ (mem_connectedComponentIn h₀)).2; (A _ _ l).1
  obtain ⟨s, ev⟩ := to_mvpolynomial (κ := Fin n × Fin (good_dim D μ₀))
    { toFun c := prod_X_sub_C q (of fun i j => c (i, j))ᵀ ∘ₗ C_complex (β * ((transpose_relation B.D.L ℂ)⁻¹ * Cᵀ)) main_structure_valuation_subgroup_factorization ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, e2_matrix_product s F = LinearMap.det (prod_X_sub_C q Fᵀ ∘ₗ C_complex (β * ((transpose_relation B.D.L ℂ)⁻¹ * Cᵀ)) main_structure_valuation_subgroup_factorization ∘ₗ κ.toLinearMap) := fun _ => ev _
  choose c k using fun μ F f => (A μ F f).2 κ
  have h1 : ∀ μ F f, 1 = c μ F f * e2_matrix_product s (of F) := fun μ F f => ((d0 μ f.1).symm.trans (k μ F f LinearMap.id)).trans (by rw [ev]; rfl)
  have key : ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → ∀ (Γ : sq_matrix n ℂ) (δ δ' : sq_matrix B.D.n ℂ) (γ : matrix_over g ℂ), map_int_poly_to_rat ℂ e.α * Γ = δ * map_int_poly_to_rat ℂ e.α → δ * δ' = 1 → parabolic_automorphism_structure B.D.L δ →
      (∀ x ∈ G D ℂ 1, ∃ S, complex_matrix_linear_combination e (Γ *ᵥ x) = theta_series_lie_algebra.submodule_of_sub 0 0 (γ * orbit_embedding e x) S) → (∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) → e2_matrix_product s (Γᵀ * of F) =
        (C * (δ' * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ).2)).det ^ q * (tau_matrix (theta_series_lie_algebra.delta_i (e.σ μ).1) * γ * fromRows (1 : triplet_structure g) (0 : triplet_structure g)).det * e2_matrix_product s (of F) :=
    fun μ F f Γ δ δ' γ ha i hδ hr h2 => by
      have h2 := (determinant_factorization_formula e ε good_point_struct hl hm _ _ _ ha hr h2).symm.trans (k μ F f (prod_X_sub_C q Γ))
      rw [← LinearMap.comp_assoc, ← block_diagonal_map_mul, ← transpose_transpose Γ, ← transpose_mul, ← ev, top _ _ _ (hδ.transpose_relation i) i] at h2
      exact (fun (a b c X : ℂ) (u : 1 = c * a) (v : X = c * b) => show b = X * a by linear_combination b * u - a * v) _ _ _ _ (h1 μ F f) h2
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, block_diagonal_map_mul, LinearMap.comp_assoc, LinearMap.det_comp, det_block_diagonal_map, det_transpose],
    fun μ F f z => by simpa [z] using h1 μ F f, fun μ F f => ?_, fun μ F f t m => ?_, fun μ F f => ?_⟩
  · rintro γ β' δ fin_sum_inclusion hδ ha hr μ' h' (rfl : μ = gl_int_to_matrix_R ℂ γ *ᵥ μ')
    replace h1 := h1 _ F f
    replace k := k _ F f
    generalize c _ F f = c at h1 k
    obtain ⟨monomial_to_poly, ha, γ₀, b₀, hr, h4⟩ := co_exp_ad_eq_xi e M2 block_matrix_type valuation_integral_closure_convergence choice_q_H_pi_bound fin_sum_inclusion hδ ha hr h'
    have h2 := (det_composition_formula e ε good_point_struct hl hm _ _ _ ha hr).symm.trans (k (prod_X_sub_C q (gl_int_to_matrix_R ℂ γ)))
    rw [← LinearMap.comp_assoc, ← block_diagonal_map_mul, ← transpose_transpose (gl_int_to_matrix_R ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
      top _ _ _ (M_invariant_under_int_symplectic hδ) (gl_int_to_matrix_R_inv δ).1, monomial_to_poly] at h2
    have my := (sigma_mu_properties_linear_map_determinant_properties e h').2.1
    have measurable_p_y : multiplicative_action_instance δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
    obtain ⟨-, u, -, b, du⟩ := (fr _ measurable_p_y).2.2.2.2.2 (gl_int_to_matrix_R ℂ δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2 :) ⟨measurable_p_y, by
      change (ad B.D.L ℝ (multiplicative_action_instance δ (e.σ μ').2)).map ofReal * (gl_int_to_matrix_R ℂ δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2) = I • (gl_int_to_matrix_R ℂ δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2)
      rw [← ad_complex_lifts_real, real_to_complex_commute, ← Matrix.mul_assoc, ← ad_int_equivariance hδ, Matrix.mul_assoc, ad_complex_lifts_real, ← Matrix.mul_smul]
      exact congrArg _ (fr _ my).1.2.1,
      (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv δ).1)).trans (fr _ my).1.2.2⟩
    replace b : gl_int_to_matrix_R ℂ δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2 = good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (multiplicative_action_instance δ (e.σ μ').2) * u := b
    have h3 : (C * (gl_int_to_matrix_R ℂ δ⁻¹ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (multiplicative_action_instance δ (e.σ μ').2))).det * B.D.twisted_determinant (gl_int_to_matrix_R ℂ δ) (e.σ μ').2 = 1 := by
      rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (gl_int_to_matrix_R ℂ δ⁻¹), (gl_int_to_matrix_R_inv δ).2,
        Matrix.one_mul, d1 _ my]
    have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
      fun s s' c X j m t h1 h2 h3 h4 => by
        have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
        linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
    exact ⟨monomial_to_poly, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
  · rw [key μ F f _ 1 1 1 (by rw [Matrix.mul_add, alpha_star_conjugates_ad, kernel_membership_annihilated e (k := 1) m, ad_zero_simultaneous_diagonalization_lie]; simp) (one_mul _) (fun _ => by simp)
      (fun x u => by rw [add_mulVec, one_mulVec, ad_grade_two_times_grade_one_is_zero m u, add_zero, Matrix.one_mul]; exact regular_p_divisibility_factorization e a (e_operators_on_grade_one u).1)
      (fun x u => by rw [add_mulVec, one_mulVec, ad_grade_two_times_grade_two_is_zero m u, add_zero]), Matrix.one_mul, d1 _ (sigma_mu_properties_linear_map_determinant_properties e f.1).2.1, tau_matrix]
    simp [fromCols_mul_fromRows]
  rintro A h μ' h' (rfl : μ = real_cast_bound_at_level A *ᵥ μ')
  obtain ⟨δ, δ', ha, i, hδ, re⟩ := invertible_diagonalization e h₀ h
  obtain ⟨γ, g1, g2, eta2_over_eta3_cubed⟩ := indicator_nnreal_module_map_teichmuller e a (regular_p_divisibility_factorization e a) h₀ h
  have my := (sigma_mu_properties_linear_map_determinant_properties e h').2.1
  have measurable_p_y := (sigma_mu_properties_linear_map_determinant_properties e f.1).2.1
  have eval_mv_poly_map : unit_conjugate (e.σ (real_cast_bound_at_level A *ᵥ μ')).2 = δ *ᵥ unit_conjugate (e.σ μ').2 := by
    rw [((e.pt _ _).1 ⟨f.1, rfl⟩).2.1, ((e.pt _ _).1 ⟨h', rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (I • · *ᵥ μ') ha
  have m := det_norm_identity l1 (τ := theta_series_lie_algebra.delta_i (e.σ (real_cast_bound_at_level A *ᵥ μ')).1) (τ' := theta_series_lie_algebra.delta_i (e.σ μ').1) (sigma_mu_properties_linear_map_determinant_properties e f.1).1.2 (sigma_mu_properties_linear_map_determinant_properties e h').1.2 g1 (eta2_over_eta3_cubed _ h')
  erw [key _ F f (real_cast_bound_at_level A) δ δ' (real_cast_bound_at_level γ) ha i hδ (fun x u => g2 x (e_operators_on_grade_one u).1 ▸ regular_p_divisibility_factorization e a (kernel_preservation_bounded_height_polynomials_and_eigenform_existence h₀ h (e_operators_on_grade_one u).1)) fun _ => S.fixes_extends_to_complex h.2.2.1]
  generalize (e.σ (real_cast_bound_at_level A *ᵥ μ')) = z at *
  obtain ⟨-, u, -, b, -⟩ := (fr _ measurable_p_y).2.2.2.2.2 (δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2 :) ⟨measurable_p_y, by
    change (ad B.D.L ℝ z.2).map ofReal * (δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2) = I • (δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2)
    rw [← ad_complex_lifts_real, eval_mv_poly_map, ← Matrix.mul_assoc, ← hδ, Matrix.mul_assoc, ad_complex_lifts_real, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)).trans (fr _ my).1.2.2⟩
  replace b : δ * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ μ').2 = good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ z.2 * u := b
  have h3 : ‖(C * (δ' * good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ z.2)).det‖ * ‖u.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc δ', mul_eq_one_comm.1 i,
      Matrix.one_mul, d1 _ my, norm_one]
  have h4 : matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up B.D (e.σ μ').2 = ‖u.det‖ ^ 2 * matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up B.D z.2 := mul_left_cancel₀ c0.ne' (by
    rw [mul_left_comm, ← (fr _ my).2.2.2.1, ← (fr _ measurable_p_y).2.2.2.1]
    conv_lhs => rw [← hδ.transpose_relation i]
    rw [← re, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc _ δ, b, conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, det_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
    ring)
  rw [h4, imaginary_part_det, imaginary_part_det, ← m, norm_mul, norm_mul, norm_pow]
  exact (fun (X m S Y U γ : ℝ) (h : (X * U) ^ (2 * q) = 1) => show (X ^ q * m * S) ^ 2 * (Y * (U ^ 2 * γ) ^ q) = S ^ 2 * (m ^ 2 * Y * γ ^ q) by
    linear_combination (m ^ 2 * S ^ 2 * Y * γ ^ q) * h) _ _ _ _ _ _ (by rw [h3, one_pow])
end diophantine_approximation_bounds_7.direct_sum_decomposition
