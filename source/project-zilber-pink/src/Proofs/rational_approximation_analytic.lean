import Proofs.bounded_families_cusp_forms
import Proofs.theta_series_analyticity
import Proofs.matrix_norm_bounds
import Proofs.pattern_combination_convergence
import Proofs.encoding_diophantine_reduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.symplectic_change_of_basis

noncomputable section

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.multivariate_system_framework ideal_geometry_conjectures.multivariate_system_framework.bounded_families_cusp_forms ideal_geometry_conjectures.F.pattern_combinatorics_and_projections ideal_geometry_conjectures.GL.single_index_vector_analyticity

def theta_linear_map {n s : ℕ} (κ : Fin n → Fin s → ℚ) : (Fin s → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v j := ∑ i, ((κ j i : ℚ) : ℂ) * v i
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem theta_linear_map_apply {n s : ℕ} (κ : Fin n → Fin s → ℚ) (v : Fin s → ℂ) (j : Fin n) :
    theta_linear_map κ v j = ∑ i, ((κ j i : ℚ) : ℂ) * v i := rfl

theorem affine_linear_preserves_property {N ℓ : ℕ} {T : ℕ → ℝ} {S : finite_set_sequence_pair N ℓ} (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (a : ℕ → ℂ)
    (L : ℕ → (Fin N → ℂ) →ₗ[ℂ] ℂ) : has_analytic_factorization T S (fun m y => a m + L m y.1) := by
  classical
  refine bounded_add_bounded_families_cusp_forms sum_closure_property_pattern_combinatorics_and_projections hT (bounded_constant_sequence closure_under_scalar_mult_pattern_combinatorics_and_projections constants_and_coordinates_in_class_pattern_combinatorics_and_projections hT a) ?_
  refine bounded_family_eq_subst (bounded_finset_sum_bounded_families_cusp_forms sum_closure_property_pattern_combinatorics_and_projections closure_under_scalar_mult_pattern_combinatorics_and_projections constants_and_coordinates_in_class_pattern_combinatorics_and_projections hT Finset.univ
    (fun i m y => L m (fun j => if i = j then 1 else 0) * y.1 i)
    fun i _ => bounded_scalar_mult_bounded_families_cusp_forms closure_under_scalar_mult_pattern_combinatorics_and_projections hT _ (bounded_projection constants_and_coordinates_in_class_pattern_combinatorics_and_projections hT i)) ?_
  funext m y
  rw [LinearMap.pi_apply_eq_sum_univ (L m) y.1]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem analytic_composition_preserves_property {N ℓ K : ℕ} {T : ℕ → ℝ} (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) {S : finite_set_sequence_pair N ℓ} (hB : Base T S)
    (obtain_laurent : ℕ → Fin K → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] (Fin K → ℂ)) (κ' : Fin K → Fin ℓ → ℚ)
    (φ : (Fin K → ℂ) → ℂ) (qs : Fin K → ℂ) (hφ : AnalyticAt ℂ φ qs) (P : Fin K → Prop)
    (h1 : ∀ j, ¬ P j → κ' j = 0 ∧ Tendsto (fun m => exp_decay_factor (obtain_laurent m j)) good_element_structure_graded_factorization_step (𝓝 (qs j)))
    (h2 : ∀ j, P j → qs j = 0 ∧
      is_pull_family S (fun m x => auxiliary_structure_hypotheses_transcendence_flatness_framework T m < ((obtain_laurent m + (L x.1 + theta_linear_map κ' x.2)) j).im)) :
    has_analytic_factorization T S (fun m x => φ (root_of_unity_map (obtain_laurent m + (L x.1 + theta_linear_map κ' x.2)))) := by
  classical
  let e := Fintype.equivFin {j // P j}
  let π : valid_params_probabilistic_independence_bounds ℓ :=
    { r := K
      p := Fintype.card {j // P j}
      lam := fun m j => if P j then 0 else exp_decay_factor (obtain_laurent m j) - qs j
      c := fun m i => exp_decay_factor (obtain_laurent m (e.symm i).1)
      κ := fun i => κ' (e.symm i).1
      c_is_nonzero := fun _ _ => Complex.exp_ne_zero _
      tendsto_lambda_real_valued := tendsto_pi_nhds.mpr fun j => by
        by_cases h : P j
        · simp [h]
        · simpa [h] using (h1 j h).2.sub_const (qs j) }
  let G : (Fin K → ℂ) × (Fin (Fintype.card {j // P j}) → ℂ) × (Fin N → ℂ) → Fin K → ℂ :=
    fun w j => (if h : P j then w.2.1 (e ⟨j, h⟩) else qs j + w.1 j) * exp_decay_factor (L w.2.2 j)
  refine ⟨π, fun w => φ (G w), ?_, ?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
  · intro C
    obtain ⟨η, hη, h_eta_bound_2⟩ := hB
    have nonvanishing_log_representation : Tendsto (fun m => Real.log (T m)) good_element_structure_graded_factorization_step atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [h_eta_bound_2, Filter.eventually_all.2 (fun j : {j // P j} => (h2 j.1 j.2).2),
      nonvanishing_log_representation.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m b_le_approximation hIm h_support_finite_3
    intro x hx
    have analytic_approx_3 : 1 ≤ T m := hT.2 m
    have h_t_pos_2 : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_t_pos_2.le _)]
    intro i
    show ‖exp_decay_factor (obtain_laurent m (e.symm i).1) * exp_decay_factor (theta_linear_map κ' x.2 (e.symm i).1)‖ ≤ _
    rw [← add_mul_single_index_vector_analyticity, q_param_norm_formula, Real.rpow_def_of_pos h_t_pos_2, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (b_le_approximation x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx_3 (by linarith))
    have h_exp_growth : (L x.1 (e.symm i).1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1 (e.symm i).1).im ≤ |(L x.1 (e.symm i).1).im| := le_abs_self _
        _ ≤ ‖L x.1 (e.symm i).1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(LinearMap.toContinuousLinearMap L) x.1‖ := norm_le_pi_norm (L x.1) _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have h_fx := hIm (e.symm i) x hx
    simp only [Pi.add_apply, Complex.add_im, auxiliary_structure_hypotheses_transcendence_flatness_framework] at h_fx
    exact linear_bound_with_pi _ _ _ _ _ _ (norm_nonneg _) h_exp_growth h_support_finite_3 (by linarith)
  · have h0 : G 0 = qs := by
      funext j
      by_cases h : P j
      · simp [G, h, (h2 j h).1]
      · simp [G, h, theta_zero_x]
    refine AnalyticAt.comp_of_eq hφ (AnalyticAt.pi fun j => ?_) h0
    refine AnalyticAt.mul ?_ (composed_analytic ((LinearMap.proj j).comp L) 0)
    by_cases h : P j
    · simp only [dif_pos h]
      exact parameter_field_analytic _ _
    · simp only [dif_neg h]
      exact analyticAt_const.add (coordinate_projection_analytic_single_index_vector_analyticity _ _)
  · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
    simp only [one_mul]
    congr 1
    funext j
    show exp_decay_factor (obtain_laurent m j + (L y.1 j + theta_linear_map κ' y.2 j)) =
      (if h : P j then π.nonunit_iff_valuation_lt_one m y.2 (e ⟨j, h⟩) else qs j + π.lam m j) * exp_decay_factor (L y.1 j)
    rw [add_mul_single_index_vector_analyticity, add_mul_single_index_vector_analyticity]
    by_cases h : P j
    · rw [dif_pos h]
      simp only [valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, π, Equiv.symm_apply_apply, theta_linear_map_apply]
      ring
    · rw [dif_neg h]
      simp [π, h, theta_linear_map_apply, (h1 j h).1, theta_zero_x]

structure local_chart_structure_nonvanishing_interpolation (M : presentation_data_descent_data_frobenius_lifting) (β L : Type) where
  T : ℕ → ℝ
  g : gl_poly_matrix M
  G : ℕ → β → (Fin M.K → ℂ) → ℂ
  lie_algebra_data : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ
  s' : ℕ
  ℓ : ℕ
  r : ℕ
  μ : Fin s' → Fin M.K → ℚ
  μ' : Fin ℓ → Fin M.K → ℚ
  κ : Fin M.K → Fin s' → ℚ
  κ' : Fin M.K → Fin ℓ → ℚ
  B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)
  ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)
  Pm : M.ι → ℕ → MvPolynomial M.ι ℂ

namespace local_chart_structure_nonvanishing_interpolation

variable {M : presentation_data_descent_data_frobenius_lifting} {β L : Type} [Fintype β] [Fintype L] (cd : local_chart_structure_nonvanishing_interpolation M β L) (x0 : ℕ → X M.K 0)

abbrev separating_model_data : Type := M.ι ⊕ Fin cd.s' ⊕ Fin cd.r

def analytic_with_poly_derivatives : ℕ := Fintype.card cd.separating_model_data

def sum_x_coords : cd.separating_model_data ≃ Fin cd.analytic_with_poly_derivatives := Fintype.equivFin _

def real_to_complex : cd.separating_model_data → ℕ → X M.K 0 → ℂ
  | Sum.inl e, m, x => ((cd.g m x e : ℤ) : ℂ) / ((cd.T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => theta_linear_map cd.μ x.1 i
  | Sum.inr (Sum.inr l), m, x => cd.B m (theta_linear_map cd.μ' x.1) l

def pair_shift (m : ℕ) (x : X M.K 0) : X cd.analytic_with_poly_derivatives cd.ℓ :=
  (fun q => cd.real_to_complex (cd.sum_x_coords.symm q) m x - cd.real_to_complex (cd.sum_x_coords.symm q) m (x0 m), theta_linear_map cd.μ' x.1)

def p_is_unit : (Fin cd.analytic_with_poly_derivatives → ℂ) →ₗ[ℂ] (Fin cd.s' → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.sum_x_coords (Sum.inr (Sum.inl i))

def embed_to_r_vector : (Fin cd.analytic_with_poly_derivatives → ℂ) →ₗ[ℂ] (Fin cd.r → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.sum_x_coords (Sum.inr (Sum.inr i))

def affine_coordinate (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (e : M.ι) : ℂ :=
  ((cd.g m (x0 m) e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.sum_x_coords (Sum.inl e))

def zeta_base_value (m : ℕ) : Fin M.K → ℂ := theta_linear_map cd.κ (theta_linear_map cd.μ (x0 m).1)

def low_level_map_evaluation_maps_and_complement_decomposition_3 : X cd.analytic_with_poly_derivatives cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ) :=
  ((theta_linear_map cd.κ).comp cd.p_is_unit).comp (LinearMap.fst ℂ _ _) + (theta_linear_map cd.κ').comp (LinearMap.snd ℂ _ _)

def zeta (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) : Fin M.K → ℂ :=
  cd.zeta_base_value x0 m + (theta_linear_map cd.κ (cd.p_is_unit y.1) + theta_linear_map cd.κ' y.2)

def h_linear_map (m : ℕ) : X cd.analytic_with_poly_derivatives cd.ℓ →ₗ[ℂ] (Fin cd.r → ℂ) :=
  (cd.B m).comp (LinearMap.snd ℂ _ _) - cd.embed_to_r_vector.comp (LinearMap.fst ℂ _ _)

def h_nonzero (m : ℕ) : Fin cd.r → ℂ := cd.B m (theta_linear_map cd.μ' (x0 m).1)

def zeta_shifted (m : ℕ) (t : Fin cd.analytic_with_poly_derivatives → ℂ) : Fin M.K → ℂ :=
  cd.zeta_base_value x0 m + theta_linear_map cd.κ' (cd.ρ m (cd.h_nonzero x0 m)) +
    (theta_linear_map cd.κ (cd.p_is_unit t) + theta_linear_map cd.κ' (cd.ρ m (cd.embed_to_r_vector t)))

def constraint_function : M.ι ⊕ β ⊕ L → ℕ → X cd.analytic_with_poly_derivatives cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.affine_coordinate x0 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl i), m, y => cd.G m i (cd.zeta x0 m y)
  | Sum.inr (Sum.inr l), m, y =>
      MvPolynomial.eval (Sum.elim (cd.affine_coordinate x0 m y) (cd.zeta_shifted x0 m y.1)) (cd.lie_algebra_data m l)

def period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M where
  analytic_with_poly_derivatives := cd.analytic_with_poly_derivatives
  ℓ := cd.ℓ
  embedding_dim := cd.r
  le_add_dup := Fintype.card (M.ι ⊕ β ⊕ L)
  emb := cd.pair_shift x0
  choose_gal_lift := cd.affine_coordinate x0
  zeta := cd.zeta x0
  f := fun q => cd.constraint_function x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm q)
  h := cd.h_linear_map
  eg := fun e => cd.sum_x_coords (Sum.inl e)
  g_at_base := fun m => cd.g m (x0 m)
  compatible_embedding_structure := cd.μ'

omit [Fintype β] [Fintype L]

theorem h_map_decomposition (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) : cd.h_linear_map m y = cd.B m y.2 - cd.embed_to_r_vector y.1 := rfl

theorem threshold_evaluation_identity (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X M.K 0) :
    cd.affine_coordinate x0 m (cd.pair_shift x0 m x) = nat_matrix_to_int (cd.g m x) := by
  funext e
  have valuation_subring_integral : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := hT m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  simp only [affine_coordinate, pair_shift, Equiv.symm_apply_apply, real_to_complex, nat_matrix_to_int]
  field_simp
  ring

theorem first_component_of_section (m : ℕ) (x : X M.K 0) :
    cd.p_is_unit (cd.pair_shift x0 m x).1 = theta_linear_map cd.μ x.1 - theta_linear_map cd.μ (x0 m).1 := by
  funext i
  simp [p_is_unit, pair_shift, real_to_complex, LinearMap.funLeft_apply]

theorem second_component_of_section (m : ℕ) (x : X M.K 0) :
    cd.embed_to_r_vector (cd.pair_shift x0 m x).1 = cd.B m (theta_linear_map cd.μ' x.1) - cd.h_nonzero x0 m := by
  funext i
  simp [embed_to_r_vector, pair_shift, real_to_complex, h_nonzero, LinearMap.funLeft_apply]

theorem zeta_inverts_section (h_frobenius_defect_eq : ∀ z, theta_linear_map cd.κ (theta_linear_map cd.μ z) + theta_linear_map cd.κ' (theta_linear_map cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : cd.zeta x0 m (cd.pair_shift x0 m x) = x.1 := by
  rw [zeta, first_component_of_section, zeta_base_value, map_sub]
  conv_rhs => rw [← h_frobenius_defect_eq x.1]
  show _ + (_ + theta_linear_map cd.κ' (theta_linear_map cd.μ' x.1)) = _
  abel

theorem on_section (m : ℕ) (x : X M.K 0) : cd.h_linear_map m (cd.pair_shift x0 m x) = cd.h_nonzero x0 m := by
  rw [h_map_decomposition, second_component_of_section]
  show cd.B m (theta_linear_map cd.μ' x.1) - _ = _
  abel

theorem zeta_decomposition_formula (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) (hh : cd.h_linear_map m y = cd.h_nonzero x0 m) :
    cd.zeta x0 m y = cd.zeta_shifted x0 m y.1 + theta_linear_map cd.κ' (y.2 - cd.ρ m (cd.B m y.2)) := by
  rw [zeta_shifted, zeta, ← hh, h_map_decomposition]
  simp only [map_sub]
  abel

theorem zeta_existence_of_correction (h_frobenius_defect_eq : ∀ z, theta_linear_map cd.κ (theta_linear_map cd.μ z) + theta_linear_map cd.κ' (theta_linear_map cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : ∃ E, cd.zeta_shifted x0 m (cd.pair_shift x0 m x).1 = x.1 + theta_linear_map cd.κ' (E - cd.ρ m (cd.B m E)) := by
  have e1 := cd.zeta_decomposition_formula x0 m _ (cd.on_section x0 m x)
  rw [cd.zeta_inverts_section x0 h_frobenius_defect_eq] at e1
  generalize cd.pair_shift x0 m x = y at e1
  refine ⟨-y.2, ?_⟩
  rw [e1]
  simp only [map_neg, map_sub]
  abel

theorem equidistribution_zeta_coordinate_and_equidistribution_2 (hT : Tendsto cd.T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair cd.analytic_with_poly_derivatives cd.ℓ) (e : M.ι) :
    has_analytic_factorization cd.T S (fun m y => cd.affine_coordinate x0 m y e) :=
  bounded_add_bounded_families_cusp_forms sum_closure_property_pattern_combinatorics_and_projections hT (bounded_constant_sequence closure_under_scalar_mult_pattern_combinatorics_and_projections constants_and_coordinates_in_class_pattern_combinatorics_and_projections hT _)
    (bounded_scalar_mult_bounded_families_cusp_forms closure_under_scalar_mult_pattern_combinatorics_and_projections hT _ (bounded_projection constants_and_coordinates_in_class_pattern_combinatorics_and_projections hT _))

theorem equidistribution_zeta_coordinate_and_equidistribution_3 (hT : Tendsto cd.T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair cd.analytic_with_poly_derivatives cd.ℓ) (j : Fin M.K) :
    has_analytic_factorization cd.T S (fun m y => cd.zeta_shifted x0 m y.1 j) := by
  refine bounded_family_eq_subst (affine_linear_preserves_property hT (fun m => (cd.zeta_base_value x0 m + theta_linear_map cd.κ' (cd.ρ m (cd.h_nonzero x0 m))) j)
    (fun m => (LinearMap.proj j).comp
      ((theta_linear_map cd.κ).comp cd.p_is_unit + ((theta_linear_map cd.κ').comp (cd.ρ m)).comp cd.embed_to_r_vector))) ?_
  funext m y
  simp only [zeta_shifted, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.add_apply]

theorem equidistribution_polynomial_family (hT : Tendsto cd.T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair cd.analytic_with_poly_derivatives cd.ℓ) (δ : ℕ)
    (h : ∀ m l, (cd.lie_algebra_data m l).totalDegree ≤ δ) (l : L) :
    has_analytic_factorization cd.T S (cd.constraint_function x0 (Sum.inr (Sum.inr l))) := by
  refine bounded_family_eq_subst (tendsto_mvpolynomial_eval sum_closure_property_pattern_combinatorics_and_projections product_closure_property_elliptic_curve_torsion_height_bounds closure_under_scalar_mult_pattern_combinatorics_and_projections constants_and_coordinates_in_class_pattern_combinatorics_and_projections hT
    (fun k m y => Sum.elim (cd.affine_coordinate x0 m y) (cd.zeta_shifted x0 m y.1) k) ?_ (fun m => cd.lie_algebra_data m l) δ
    (fun m => h m l)) rfl
  rintro (e | j)
  · exact cd.equidistribution_zeta_coordinate_and_equidistribution_2 x0 hT S e
  · exact cd.equidistribution_zeta_coordinate_and_equidistribution_3 x0 hT S j

theorem affine_substitution (hT : Tendsto cd.T good_element_structure_graded_factorization_step atTop) : ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ (obtain_laurent : Fin M.K → ℂ)
    (int_lattice_subgroup : X cd.analytic_with_poly_derivatives cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ)), (∀ x, cd.zeta x0 m x = obtain_laurent + int_lattice_subgroup x) ∧
      ∀ x, ‖int_lattice_subgroup x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [hT.eventually_ge_atTop ‖LinearMap.toContinuousLinearMap cd.low_level_map_evaluation_maps_and_complement_decomposition_3‖] with m hm
  refine ⟨cd.zeta_base_value x0 m, cd.low_level_map_evaluation_maps_and_complement_decomposition_3, fun x => by simp [zeta, low_level_map_evaluation_maps_and_complement_decomposition_3], fun x => ?_⟩
  rw [Real.rpow_one]
  exact ((LinearMap.toContinuousLinearMap cd.low_level_map_evaluation_maps_and_complement_decomposition_3).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem semitriviality_mod_p (analytic_approx_3 : ∀ m, 1 ≤ cd.T m)
    (hinj : ∀ u E u' E', theta_linear_map cd.κ u + theta_linear_map cd.κ' E = theta_linear_map cd.κ u' + theta_linear_map cd.κ' E' → u = u' ∧ E = E')
    (m : ℕ) (y y₀ : X cd.analytic_with_poly_derivatives cd.ℓ) (hh : cd.h_linear_map m y = cd.h_linear_map m y₀)
    (hg : cd.affine_coordinate x0 m y = cd.affine_coordinate x0 m y₀) (hz : cd.zeta x0 m y = cd.zeta x0 m y₀) : y = y₀ := by
  have valuation_subring_integral : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := analytic_approx_3 m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  unfold zeta at hz
  obtain ⟨hu, h2⟩ := hinj _ _ _ _ (add_left_cancel hz)
  refine Prod.ext ?_ h2
  funext q
  obtain ⟨p, rfl⟩ := cd.sum_x_coords.surjective q
  rcases p with e | i | l
  · have := congrFun hg e
    unfold affine_coordinate at this
    exact mul_left_cancel₀ valuation_subring_integral (add_left_cancel this)
  · exact congrFun hu i
  · rw [cd.h_map_decomposition, cd.h_map_decomposition, h2] at hh
    exact congrFun (sub_right_injective hh) l

theorem hb (m : ℕ) (y y' : X cd.analytic_with_poly_derivatives cd.ℓ) :
    ‖cd.B m (y.2 - y'.2)‖ ≤ ‖y.1 - y'.1‖ + ‖cd.h_linear_map m y - cd.h_linear_map m y'‖ := by
  have e : cd.B m (y.2 - y'.2) = cd.embed_to_r_vector (y.1 - y'.1) + (cd.h_linear_map m y - cd.h_linear_map m y') := by
    rw [cd.h_map_decomposition, cd.h_map_decomposition, map_sub, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => norm_le_pi_norm (y.1 - y'.1) _

theorem e2_bv_invertibility (h_matrix_identity_3 : ∀ u E, theta_linear_map cd.μ' (theta_linear_map cd.κ u + theta_linear_map cd.κ' E) = E) (m : ℕ) (y : X cd.analytic_with_poly_derivatives cd.ℓ) :
    y.2 = theta_linear_map cd.μ' (cd.zeta x0 m y) := by
  have := h_matrix_identity_3 (theta_linear_map cd.μ (x0 m).1 + cd.p_is_unit y.1) y.2
  rw [map_add (theta_linear_map cd.κ), add_assoc] at this
  exact this.symm

theorem equidistribution_analytic_function (h_indep_family_2 : ideal_geometry_conjectures.GL.spectral_decomposition_core cd.T) (h_frobenius_defect_eq : ∀ z, theta_linear_map cd.κ (theta_linear_map cd.μ z) + theta_linear_map cd.κ' (theta_linear_map cd.μ' z) = z)
    (S : finite_set_sequence_pair cd.analytic_with_poly_derivatives cd.ℓ) (hbase : Base cd.T S) (𝔉 : Set (Fin M.K → ℂ))
    (h_hermite_cond : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im) (h_eventually_in_f : ∀ᶠ m in good_element_structure_graded_factorization_step, (x0 m).1 ∈ 𝔉) (P : Fin M.K → Prop)
    (h1 : ∀ j, ¬ P j → cd.κ' j = 0)
    (h2 : ∀ j, P j → (∀ᶠ m in good_element_structure_graded_factorization_step, auxiliary_structure_hypotheses_transcendence_flatness_framework cd.T m < ((x0 m).1 j).im) ∧
      is_pull_family S (fun m y => auxiliary_structure_hypotheses_transcendence_flatness_framework cd.T m < (cd.zeta x0 m y j).im))
    (φ : (Fin M.K → ℂ) → ℂ) (hφ : ∀ q ∈ closure (root_of_unity_map '' 𝔉), AnalyticAt ℂ φ q) :
    has_analytic_factorization cd.T S (fun m y => φ (root_of_unity_map (cd.zeta x0 m y))) := by
  obtain ⟨qs, hqs⟩ : ∃ qs, Tendsto (fun m => root_of_unity_map (x0 m).1) good_element_structure_graded_factorization_step (𝓝 qs) := by
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ m in good_element_structure_graded_factorization_step, root_of_unity_map (x0 m).1 ∈ Metric.closedBall (0 : Fin M.K → ℂ) 1 := by
      filter_upwards [h_eventually_in_f] with m hm
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      show ‖exp_decay_factor ((x0 m).1 j)‖ ≤ 1
      rw [q_param_norm_formula, Real.exp_le_one_iff]
      have := mul_nonneg Real.pi_pos.le (h_hermite_cond _ hm j)
      linarith
    obtain ⟨qs, -, hlim⟩ := (isCompact_closedBall (0 : Fin M.K → ℂ) 1).ultrafilter_le_nhds
      (Ultrafilter.map (fun m => root_of_unity_map (x0 m).1) (hyperfilter ℕ))
      (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr homogeneous_form_eval_diophantine_approximation_main_2))
    rw [Ultrafilter.coe_map] at hlim
    exact ⟨qs, hlim⟩
  have hqc : qs ∈ closure (root_of_unity_map '' 𝔉) :=
    mem_closure_of_tendsto hqs (h_eventually_in_f.mono fun m hm => ⟨_, hm, rfl⟩)
  refine analytic_composition_preserves_property h_indep_family_2 hbase (cd.zeta_base_value x0) ((theta_linear_map cd.κ).comp cd.p_is_unit) cd.κ' φ qs (hφ qs hqc) P
    (fun j hj => ?_) (fun j hj => ⟨?_, (h2 j hj).2⟩)
  · have hk := h1 j hj
    refine ⟨hk, (tendsto_pi_nhds.1 hqs j).congr fun m => ?_⟩
    have := congrFun (h_frobenius_defect_eq (x0 m).1) j
    rw [Pi.add_apply, theta_linear_map_apply cd.κ', hk] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    show exp_decay_factor ((x0 m).1 j) = exp_decay_factor (theta_linear_map cd.κ (theta_linear_map cd.μ (x0 m).1) j)
    rw [this]
  · refine tendsto_nhds_unique (tendsto_pi_nhds.1 hqs j) ?_
    have nonvanishing_log_representation : Tendsto (fun m => auxiliary_structure_hypotheses_transcendence_flatness_framework cd.T m) good_element_structure_graded_factorization_step atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp h_indep_family_2.1)
    refine squeeze_zero_norm' ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp nonvanishing_log_representation)
    filter_upwards [(h2 j hj).1] with m h3
    show ‖exp_decay_factor ((x0 m).1 j)‖ ≤ Real.exp (-auxiliary_structure_hypotheses_transcendence_flatness_framework cd.T m)
    rw [q_param_norm_formula, Real.exp_le_exp]
    nlinarith [threshold_nonneg cd.T m, Real.pi_gt_three]

end local_chart_structure_nonvanishing_interpolation

theorem linear_combination_convergence {K : ℕ} {T : ℕ → ℝ} (analytic_approx_3 : ∀ m, 1 ≤ T m) {S : finite_set_sequence_pair K 0} {c : ℝ}
    (hasFDeriv_re_of_hasDerivAt : is_pull_family S (fun _ x => ∀ j, |(x.1 j).re| ≤ c)) (μ : Fin K → ℚ) (hμ : μ ∈ ideal_geometry_conjectures.GL.Loc T S)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖∑ j, ((μ j : ℚ) : ℂ) * x.1 j - c0‖ ≤ C * T m ^ η := by
  have t_pow_eta_ge_one : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (analytic_approx_3 m) hη.le
  have hL : μ ∈ ideal_geometry_conjectures.GL.loc_approximating_set T S := hμ
  obtain ⟨C, hC⟩ := hL η hη
  refine ⟨(∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|, ?_⟩
  filter_upwards [hC, hasFDeriv_re_of_hasDerivAt] with m hc hr
  obtain ⟨c0, hc0⟩ := hc
  refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
  set w : ℂ := ∑ j, ((μ j : ℚ) : ℂ) * x.1 j with hw
  have hasFDeriv_re_of_hasDerivAt : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re := by
    simp [hw, Complex.re_sum, Complex.mul_re]
  have hasFDeriv_im_of_hasDerivAt : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).im - c0 := by
    simp [hw, Complex.im_sum, Complex.mul_im]
  have h1 : |∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hr x hx j).trans (le_abs_self c)) (abs_nonneg _)
  have h2 := hc0 x hx
  have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [t_pow_eta_ge_one m])
  calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
        |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C| * T m ^ η := by
        rw [hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt]
        exact add_le_add h1 (h2.trans h3)
    _ ≤ ((∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|) * T m ^ η := by
        have := t_pow_eta_ge_one m
        have hB : 0 ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith

theorem exists_subsystem_with_imaginary_bound {K : ℕ} {T : ℕ → ℝ} (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) {S : finite_set_sequence_pair K 0} (h_growth_conditions_2 : growth_param_conditions T S)
    (hMax : ideal_geometry_conjectures.GL.loc_stability T S) (hasFDeriv_im_of_hasDerivAt : is_pull_family S (fun _ x => ∀ j, 0 ≤ (x.1 j).im)) :
    ∃ S' : finite_set_sequence_pair K 0, good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ ∀ j : Fin K,
      (Pi.single j (1 : ℚ) : Fin K → ℚ) ∉ ideal_geometry_conjectures.GL.Loc T S →
        is_pull_family S' (fun m x => auxiliary_structure_hypotheses_transcendence_flatness_framework T m < (x.1 j).im) := by
  classical
  let lattice_vector_bound : ℕ → X K 0 → Fin K → Bool := fun m x j => decide (auxiliary_structure_hypotheses_transcendence_flatness_framework T m < (x.1 j).im)
  obtain ⟨P, S', hs, hb, hsF⟩ := ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer.finite_cover_decomposition_property_holds (X K 0) T hT.1 S (Fin K → Bool)
    (fun P m => (S m).filter (fun x => lattice_vector_bound m x = P)) h_growth_conditions_2
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, lattice_vector_bound m x = P := fun m x hx => (Finset.mem_filter.mp (hsF m hx)).2
  refine ⟨S', hs, hb, fun j hj => ?_⟩
  have hP : P j = true := by
    by_contra h2
    apply hj
    rw [← hMax S' hs hb]
    show _ ∈ ideal_geometry_conjectures.GL.loc_approximating_set T S'
    intro η hη
    refine ⟨4 / η ^ 2, ?_⟩
    filter_upwards [hasFDeriv_im_of_hasDerivAt] with m hm
    refine ⟨0, fun y hy => ?_⟩
    have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin K → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
        (y.1 j).im := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb'
        simp [Pi.single_eq_of_ne hb']
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    rw [← hpat m y hy] at h2
    have h3 : (y.1 j).im ≤ auxiliary_structure_hypotheses_transcendence_flatness_framework T m := by simpa [lattice_vector_bound] using h2
    rw [hsum, sub_zero, abs_of_nonneg (hm y (hs m hy) j)]
    exact h3.trans (log_sq_le_pow η hη (T m) (hT.2 m))
  refine Filter.Eventually.of_forall fun m x hx => ?_
  rw [← hpat m x hx] at hP
  simpa [lattice_vector_bound] using hP

def tower_approximation_with_linear_map_decomposition {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : finite_set_sequence_pair K 0) (lie_algebra_data : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)
    (Q : Prop) : Prop :=
  ∀ (s' ℓ : ℕ) (μ : Fin s' → Fin K → ℚ) (μ' : Fin ℓ → Fin K → ℚ) (κ : Fin K → Fin s' → ℚ)
    (κ' : Fin K → Fin ℓ → ℚ), (∀ z, theta_linear_map κ (theta_linear_map μ z) + theta_linear_map κ' (theta_linear_map μ' z) = z) →
    (∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ c0, ∀ x ∈ S m, ‖theta_linear_map μ x.1 - c0‖ ≤ C * T m) →
    ∃ (r : ℕ) (B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)),
      r ≤ ℓ ∧ (∀ᶠ m in good_element_structure_graded_factorization_step, ∃ c0, ∀ x ∈ S m, ‖B m (theta_linear_map μ' x.1) - c0‖ ≤ 1) ∧
      (∀ᶠ m in good_element_structure_graded_factorization_step, ∀ d ζ E, projection_pair_data (lie_algebra_data m) d ζ → projection_pair_data (lie_algebra_data m) d (ζ + theta_linear_map κ' (E - ρ m (B m E)))) ∧
      (Q → r = ℓ → ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ E, ‖E‖ ≤ T m ^ C * ‖B m E‖)

theorem main_diophantine_approximation_theorem (M : presentation_data_descent_data_frobenius_lifting) (T : ℕ → ℝ) (S : finite_set_sequence_pair M.K 0) (g : gl_poly_matrix M) (h_indep_family_2 : ideal_geometry_conjectures.GL.spectral_decomposition_core T)
    (h_growth_conditions_2 : growth_param_conditions T S) (hMax : ideal_geometry_conjectures.GL.loc_stability T S) {α β L : Type} [Fintype α] [Fintype β] [Fintype L]
    (F : α → (Fin M.K → ℂ) → ℂ) (a : ℕ → β → α → ℂ) (𝔉 : Set (Fin M.K → ℂ)) (c : ℝ)
    (lie_algebra_data : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ) (extended_derivation_iterated_derivations_taylor_expansion : ℕ)
    (h_hermite_cond : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (root_of_unity_map '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q)
    (h_sign_order_bounds : ∀ m l, (lie_algebra_data m l).totalDegree ≤ extended_derivation_iterated_derivations_taylor_expansion)
    (radius_bound_2 : ∀ m d ζ, M.respects_quadratic_scaling m d ζ ↔ bezout_coprime_data F (a m) ζ ∧ projection_pair_data (lie_algebra_data m) d ζ)
    (hS : is_pull_family S (fun m x => x.1 ∈ 𝔉 ∧ M.respects_quadratic_scaling m (nat_matrix_to_int (g m x)) x.1 ∧ ∀ e, |((g m x e : ℤ) : ℝ)| ≤ T m))
    (Q : Prop) (h_special_eigenvector_3 : tower_approximation_with_linear_map_decomposition T S lie_algebra_data Q)
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ) (total_coeff_degree : ∀ e m, (Pm e m).totalDegree ≤ δ)
    (p_eq_maximal_ideal : ∀ e, is_pull_family S (fun m x => MvPolynomial.eval (nat_matrix_to_int (g m x)) (Pm e m) = 0)) :
    ∃ (S' : finite_set_sequence_pair M.K 0) (period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework M), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧
      D.encoding_data period_domain_seminorm_axiom_bundle T S' g (ideal_geometry_conjectures.GL.Loc T S) Pm ∧
      (Q → period_domain_seminorm_axiom_bundle.embedding_dim = period_domain_seminorm_axiom_bundle.ℓ → ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∀ x x' : X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ,
        ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖period_domain_seminorm_axiom_bundle.h m x - period_domain_seminorm_axiom_bundle.h m x'‖)) := by
  classical
  obtain ⟨s', ℓ, μ, μ', κ, κ', group_action_jet_smoothness, hli, exists_integer_valued_element_sharing_kernel, h_homogeneous_span_3, h_comp_cond, hcomp, h_last_9⟩ :=
    ideal_geometry_conjectures.GL.rational_matrix_norm_bounds.rational_submodule_basis_decomposition_rational_matrix_norm_bounds M.K (ideal_geometry_conjectures.GL.Loc T S)
  have analytic_approx_3 : ∀ m, 1 ≤ T m := h_indep_family_2.2
  have h_tendsto_3 : Tendsto T good_element_structure_graded_factorization_step atTop := h_indep_family_2.1
  have hμ : ∀ i, μ i ∈ ideal_geometry_conjectures.GL.Loc T S := fun i => exists_integer_valued_element_sharing_kernel ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_frobenius_defect_eq : ∀ z, theta_linear_map κ (theta_linear_map μ z) + theta_linear_map κ' (theta_linear_map μ' z) = z := fun z =>
    funext fun j => standard_basis_decomposition_complex μ μ' κ κ' h_homogeneous_span_3 z j
  have hinj : ∀ u E u' E', theta_linear_map κ u + theta_linear_map κ' E = theta_linear_map κ u' + theta_linear_map κ' E' → u = u' ∧ E = E' := by
    intro u E u' E' h
    have := @h_last_9 0 (u, E) (u', E') (by
      funext j
      have := congrFun h j
      simpa [theta_linear_map_apply] using this)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have h_matrix_identity_3 : ∀ u E, theta_linear_map μ' (theta_linear_map κ u + theta_linear_map κ' E) = E := fun u E => (hinj _ _ _ _ (h_frobenius_defect_eq _)).2
  have hasFDeriv_re_of_hasDerivAt : is_pull_family S (fun _ x => ∀ j, |(x.1 j).re| ≤ c) :=
    holds_monotone hS fun m x h j => (h_hermite_cond _ h.1 j).2
  obtain ⟨r, B, ρ, hr, h_extra_bound_2, hinv, hQ⟩ := h_special_eigenvector_3 s' ℓ μ μ' κ κ' h_frobenius_defect_eq (by
    choose C hC using fun i => linear_combination_convergence analytic_approx_3 hasFDeriv_re_of_hasDerivAt (μ i) (hμ i) 1 one_pos
    refine ⟨∑ i, |C i|, ?_⟩
    filter_upwards [Filter.eventually_all.2 hC] with m hm
    choose c0 hc0 using hm
    have valuation_subring_integral : 0 ≤ T m := by linarith [analytic_approx_3 m]
    refine ⟨c0, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    refine (hc0 i x hx).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) valuation_subring_integral)
  obtain ⟨S1, hs1, hb1, h_indicator_sum⟩ := exists_subsystem_with_imaginary_bound h_indep_family_2 h_growth_conditions_2 hMax (holds_monotone hS fun m x h j => (h_hermite_cond _ h.1 j).1)
  let cd : local_chart_structure_nonvanishing_interpolation M β L := ⟨T, g, fun m k ζ => ∑ i, a m k i * F i (root_of_unity_map ζ), lie_algebra_data, s', ℓ, r, μ, μ', κ, κ', B, ρ, Pm⟩
  obtain ⟨S', x0, η', union_subset_2, h_cell_property, eta_bound, hx0, hcb⟩ := ideal_geometry_conjectures.GL.rational_matrix_norm_bounds.concentration_refined_cover_point
    ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer.finite_cover_decomposition_property_holds ideal_geometry_conjectures.F.analytic_extension_and_refinement_transfer.f_holds (X M.K 0) T h_indep_family_2 S1 cd.analytic_with_poly_derivatives
    (fun q => cd.real_to_complex (cd.sum_x_coords.symm q)) (by
      intro q η hη
      have t_pow_eta_ge_one : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (analytic_approx_3 m) hη.le
      generalize cd.sum_x_coords.symm q = p
      rcases p with e | i | l
      · refine ⟨1, ?_⟩
        filter_upwards [hS] with m hm
        refine ⟨0, fun x hx => ?_⟩
        have hb := (hm x (hs1 m hx)).2.2 e
        have h_cd_positive : 0 < T m := by linarith [analytic_approx_3 m]
        show ‖((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ) - 0‖ ≤ _
        rw [sub_zero, one_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h_cd_positive]
        exact ((div_le_one h_cd_positive).2 hb).trans (t_pow_eta_ge_one m)
      · obtain ⟨C, hC⟩ := linear_combination_convergence analytic_approx_3 hasFDeriv_re_of_hasDerivAt (μ i) (hμ i) η hη
        exact ⟨C, hC.mono fun m ⟨c0, h⟩ => ⟨c0, fun x hx => h x (hs1 m hx)⟩⟩
      · refine ⟨1, h_extra_bound_2.mono fun m ⟨c0, h⟩ => ⟨c0 l, fun x hx => ?_⟩⟩
        rw [one_mul]
        exact ((norm_le_pi_norm (B m (theta_linear_map μ' x.1) - c0) l).trans (h x (hs1 m hx))).trans (t_pow_eta_ge_one m))
    hb1
  have hsub : good_decomposition_data_basis_existence_decomposition S' S := fun m => (union_subset_2 m).trans (hs1 m)
  have hS' := holds_respects_refinement hS hsub
  have dual_pair_separation_iff : ∀ {m : ℕ} {y : X cd.analytic_with_poly_derivatives cd.ℓ}, y ∈ (cd.period_domain_seminorm_axiom_bundle x0).pushforward_x S' m ↔ ∃ x ∈ S' m, cd.pair_shift x0 m x = y :=
    fun {m y} => ideal_geometry_conjectures.multivariate_system_framework.analytic_linear_factor_bounds.image_membership_iff_analytic_linear_factor_bounds (period_domain_seminorm_axiom_bundle := cd.period_domain_seminorm_axiom_bundle x0)
  have h_pull_2 : ∀ {P : ℕ → X cd.analytic_with_poly_derivatives cd.ℓ → Prop}, is_pull_family S' (fun m x => P m (cd.pair_shift x0 m x)) →
      is_pull_family ((cd.period_domain_seminorm_axiom_bundle x0).pushforward_x S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := dual_pair_separation_iff.1 hy
    exact hm x hx
  have hbase : Base T ((cd.period_domain_seminorm_axiom_bundle x0).pushforward_x S') := by
    refine ⟨η', eta_bound, h_pull_2 ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [analytic_approx_3 m]) _)).2
      fun q => hm q x hx
  have h_eventually_in_f : ∀ᶠ m in good_element_structure_graded_factorization_step, (x0 m).1 ∈ 𝔉 := by
    filter_upwards [hx0, hS'] with m h1 h2 using (h2 _ h1).1
  have bound_A_by_F : ∀ G, has_analytic_factorization T ((cd.period_domain_seminorm_axiom_bundle x0).pushforward_x S') (cd.constraint_function x0 G) := by
    rintro (e | k | l)
    · exact tendsto_mvpolynomial_eval sum_closure_property_pattern_combinatorics_and_projections product_closure_property_elliptic_curve_torsion_height_bounds closure_under_scalar_mult_pattern_combinatorics_and_projections constants_and_coordinates_in_class_pattern_combinatorics_and_projections h_tendsto_3 _ (cd.equidistribution_zeta_coordinate_and_equidistribution_2 x0 h_tendsto_3 _) (Pm e) δ
        (total_coeff_degree e)
    · refine bounded_finset_sum_bounded_families_cusp_forms sum_closure_property_pattern_combinatorics_and_projections closure_under_scalar_mult_pattern_combinatorics_and_projections constants_and_coordinates_in_class_pattern_combinatorics_and_projections h_tendsto_3 Finset.univ
        (fun i m y => a m k i * F i (root_of_unity_map (cd.zeta x0 m y)))
        fun i _ => bounded_scalar_mult_bounded_families_cusp_forms closure_under_scalar_mult_pattern_combinatorics_and_projections h_tendsto_3 (fun m => a m k i) ?_
      refine cd.equidistribution_analytic_function x0 h_indep_family_2 h_frobenius_defect_eq _ hbase 𝔉 (fun ζ h j => (h_hermite_cond ζ h j).1) h_eventually_in_f
        (fun j => (Pi.single j (1 : ℚ) : Fin M.K → ℚ) ∉ ideal_geometry_conjectures.GL.Loc T S)
        (fun j hj => (h_comp_cond j).1 (not_not.1 hj)) (fun j hj => ⟨?_, h_pull_2 ?_⟩) (F i)
        (fun q hq => hF q hq i)
      · filter_upwards [hx0, h_indicator_sum j hj] with m h1 h2 using h2 _ (union_subset_2 m h1)
      · filter_upwards [h_indicator_sum j hj] with m hm x hx
        rw [cd.zeta_inverts_section x0 h_frobenius_defect_eq]
        exact hm x (union_subset_2 m hx)
    · exact cd.equidistribution_polynomial_family x0 h_tendsto_3 _ extended_derivation_iterated_derivations_taylor_expansion h_sign_order_bounds l
  have canonical_lift_to_function : ∀ G, is_pull_family S' (fun m x => cd.constraint_function x0 G m (cd.pair_shift x0 m x) = 0) := by
    intro G
    filter_upwards [hS', Filter.eventually_all.2 p_eq_maximal_ideal, hinv] with m h1 h2 h3 x hx
    have h4 := (radius_bound_2 _ _ _).1 (h1 x hx).2.1
    rcases G with e | i | l
    · show MvPolynomial.eval (cd.affine_coordinate x0 m _) _ = 0
      rw [cd.threshold_evaluation_identity x0 analytic_approx_3]
      exact h2 e x (hsub m hx)
    · show cd.G m i (cd.zeta x0 m _) = 0
      rw [cd.zeta_inverts_section x0 h_frobenius_defect_eq]
      exact h4.1 i
    · show MvPolynomial.eval (Sum.elim (cd.affine_coordinate x0 m _) (cd.zeta_shifted x0 m _)) (lie_algebra_data m l) = 0
      obtain ⟨E, e2⟩ := cd.zeta_existence_of_correction x0 h_frobenius_defect_eq m x
      rw [cd.threshold_evaluation_identity x0 analytic_approx_3, e2]
      exact h3 _ _ _ h4.2 l
  have hfG : ∀ {m : ℕ} {y : X cd.analytic_with_poly_derivatives cd.ℓ}, (∀ i, (cd.period_domain_seminorm_axiom_bundle x0).f i m y = 0) →
      ∀ G, cd.constraint_function x0 G m y = 0 := by
    intro m y hf G
    have := hf (Fintype.equivFin (M.ι ⊕ β ⊕ L) G)
    simpa [local_chart_structure_nonvanishing_interpolation.period_domain_seminorm_axiom_bundle] using this
  refine ⟨S', cd.period_domain_seminorm_axiom_bundle x0, hsub, h_cell_property, ?_, ?_⟩
  · exact {
      inj := fun m x _ x' _ h => by
        have h' : cd.pair_shift x0 m x = cd.pair_shift x0 m x' := h
        have h1 : x.1 = x'.1 := by
          rw [← cd.zeta_inverts_section x0 h_frobenius_defect_eq m x, ← cd.zeta_inverts_section x0 h_frobenius_defect_eq m x', h']
        exact Prod.ext h1 (Subsingleton.elim _ _)
      base := hbase
      analytic_factorization_3 := fun q => bound_A_by_F _
      is_pull_family_cond := fun q => h_pull_2 (canonical_lift_to_function _)
      eval_polarization := fun e => ⟨Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e), fun m x => by
        show cd.constraint_function x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm
          (Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      gal_lift_eq_embedding := fun m x _ => cd.threshold_evaluation_identity x0 analytic_approx_3 m x
      zeta_emb_eq := fun m x _ => cd.zeta_inverts_section x0 h_frobenius_defect_eq m x
      eg_injective := fun e e' h => Sum.inl_injective (cd.sum_x_coords.injective h)
      h_gal_lift_eq_2 := fun m x e => rfl
      laurent_exists := cd.affine_substitution x0 h_tendsto_3
      ad_single_basis_image := fun m x => cd.e2_bv_invertibility x0 h_matrix_identity_3 m x
      eq_drop := by
        show ℓ + Module.finrank ℚ (ideal_geometry_conjectures.GL.Loc T S) = M.K
        rw [← exists_integer_valued_element_sharing_kernel, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      not_in_lambda := fun kappa_witness hκ hm => hκ (hcomp kappa_witness hm)
      w_bound_2 := hr
      h_eventually_equal := Filter.Eventually.of_forall fun m y hy y' hy' => by
        obtain ⟨x, -, rfl⟩ := dual_pair_separation_iff.1 hy
        obtain ⟨x', -, rfl⟩ := dual_pair_separation_iff.1 hy'
        exact (cd.on_section x0 m x).trans (cd.on_section x0 m x').symm
      encode := by
        filter_upwards [hinv] with m h3 y0_in_domain_X hy0
        obtain ⟨x, -, rfl⟩ := dual_pair_separation_iff.1 hy0
        refine Filter.Eventually.of_forall fun y hf hh => ?_
        have hh' : cd.h_linear_map m y = cd.h_nonzero x0 m := hh.trans (cd.on_section x0 m x)
        refine (radius_bound_2 _ _ _).2 ⟨fun i => hfG hf (Sum.inr (Sum.inl i)), ?_⟩
        show projection_pair_data (lie_algebra_data m) (cd.affine_coordinate x0 m y) (cd.zeta x0 m y)
        rw [cd.zeta_decomposition_formula x0 m y hh']
        exact h3 _ _ _ fun l => hfG hf (Sum.inr (Sum.inr l))
      semitriviality_mod_p := Filter.Eventually.of_forall fun m y₀ _ =>
        Filter.Eventually.of_forall fun y _ hh hg hz => cd.semitriviality_mod_p x0 analytic_approx_3 hinj m y y₀ hh hg hz }
  · intro hq hl
    obtain ⟨C, hC⟩ := hQ hq hl
    refine ⟨C, hC.mono fun m hm y y' => (hm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (cd.hb m y y') (Real.rpow_nonneg (by linarith [analytic_approx_3 m]) _)

end

end matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.symplectic_change_of_basis
