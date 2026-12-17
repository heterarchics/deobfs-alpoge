import Proofs.continuity_lie_algebra_maps
import Proofs.bounded_function_subalgebra
import Proofs.series_uniform_convergence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open Matrix Complex Filter Topology automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.compact_range_matrix_bounds automorphic_forms.integer_matrix_properties
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition arc_relation_property structural_axioms)
open almost_complex_lattice_automorphic.Lie (main_structural_properties)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure domain_topology_conditions)
variable {D : data_bundle_almost_complex_lattice_automorphic} {y y₁ : vec_2 D.n ℝ} {M : ℕ}

theorem has_sum_congr_torus_fourier_theta_series {ι α : Type} [AddCommMonoid α] [TopologicalSpace α] {f g : ι → α} {a : α} (h : HasSum f a)
    (e : ∀ i, g i = f i) : HasSum g a := (funext e : g = f) ▸ h
theorem galois_fixed_point_implies_condition {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) : is_good_transform D (gl_int_to_matrix_R ℝ γ) := ⟨isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv γ).1, ad_int_equivariance h⟩
theorem galois_coefficient_uniform_bound (hc : main_structural_properties) : ∃ C, 0 ≤ C ∧ ∀ γ, preserves_structure D.L D.y₀ γ → ∀ y ∈ D.X, ∀ i j,
    |(γ.1 i j : ℝ)| ≤ C * ((1 + ‖y‖) * (1 + ‖multiplicative_action_instance γ y‖)) := by
  obtain ⟨C, h⟩ := sequence_selector_def (D := D)
  refine ⟨D.n * (C * C), mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg C), fun γ a y hy i j => ?_⟩
  obtain ⟨Y, -, b, rfl⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y hy
  generalize NormedSpace.exp (ad D.L ℝ Y) = e at b
  have u := (isUnit_iff_isUnit_det e).1 b.1
  have h1 := h (gl_int_to_matrix_R ℝ γ * e) ⟨by rw [det_mul]; exact (galois_fixed_point_implies_condition a).1.mul u, L.parabolic_automorphism_structure.mul (ad_int_equivariance a) b.2⟩ i
  rw [← mulVec_mulVec] at h1
  refine (congrArg (fun A : sq_matrix D.n ℝ => |A i j|) (mul_nonsing_inv_cancel_right e (gl_int_to_matrix_R ℝ γ) u).symm).trans_le ?_
  beta_reduce
  rw [mul_apply]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (abs_mul _ _).trans_le
      (mul_le_mul (h1 k).1 (h e ⟨u, b.2⟩ k j).2 (abs_nonneg _) ((abs_nonneg _).trans (h1 k).1))).trans_eq ?_))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, multiplicative_action_instance]
  ring

theorem of_card_le_r (lv : F.theta_abelian_variety_heights) (h3 : 3 ∣ M) (hy : y ∈ D.X) (γ : D.tag_of M) (e : multiplicative_action_instance γ.1 y = y) : γ = 1 := by
  have a := inverse_transform_action (galois_fixed_point_implies_condition (((lv D M).1 _).1 γ.2).1) y
  choose T hT using fun i j => (Int.natCast_dvd_natCast.2 h3).trans ((((lv D M).1 _).1 γ⁻¹.2).2 i j)
  have b : gl_int_to_matrix_R ℝ γ.1⁻¹ = 1 + (3 : ℝ) • (of T).map (Int.cast : ℤ → ℝ) := Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hT i j))
    refine this.trans ?_
    simp [one_apply]
  rw [show gl_int_to_matrix_R ℝ γ.1 *ᵥ y = y from e, inv_eq_right_inv (gl_int_to_matrix_R_inv γ.1).1, b] at a
  have z := level3_element_fixes_z (scaled_y0 hy).2 (of T) a.symm
  exact inv_eq_one.1 (Subtype.ext (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    (hT i j).trans (mul_eq_zero_of_right _ (congrFun (congrFun z i) j))))))

theorem summable_family_analytic_membership (c : chart_data_structure D) {ι : Type} {F : ι → vec_2 D.n ℝ → ℂ} (h : ∀ i, D.smooth_decay_condition (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) :
    (fun y => ∑' i, F i y) ∈ D.tempered_analytic_functions ∧ ∀ y ∈ D.X, Summable fun i => F i y := by
  classical
  refine ⟨⟨uniform_limit_analytic c (l := atTop) (sum_elim_preserves_property h) fun K matrix_right_inverse matrix_left_inverse => ?_, _, q, fun y hy =>
    tsum_of_norm_bounded (hu.hasSum.mul_right _) fun i => (b i).2 y hy⟩,
    fun y hy => .of_norm_bounded (hu.mul_right _) fun i => (b i).2 y hy⟩
  obtain ⟨R, hR⟩ := matrix_left_inverse.isBounded.exists_norm_le
  exact tendstoUniformlyOn_tsum (hu.mul_right ((1 + R) ^ q)) fun i y hy => ((b i).2 y (matrix_right_inverse hy)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hR y hy)) q) (b i).1)

theorem eisenstein_series_continuous_on (ch : arc_relation_property) : ContinuousOn (inner_product_of_Z_up D) D.X :=
  ((((continuous_galois_analytic_approximation_4 _).comp ((continuous_galois_analytic_approximation_3.comp e2_continuity).matrix_mul e2_continuity)).matrix_det.norm).comp_continuousOn ((ch D).1 _ zero_mem_V).1).congr
    fun y _ => iterated_sum_expansion y

variable (M y₁) in
def pair_element (γ : D.tag_of M) (y : vec_2 D.n ℝ) : ℂ := D.twisted_determinant (proj_second_component D y₁ * integer_cast_bound_at_level D γ.1) y / D.twisted_determinant (proj_second_component D y₁) y
def filter_mul_step (h : y₁ ∈ D.X) (y : vec_2 D.n ℝ) : ℝ := √(inner_product_of_Z_up (bool_flag_fin4 h) y)
theorem sqrt_metric_factor_nonneg (h : y₁ ∈ D.X) (y : vec_2 D.n ℝ) : 0 ≤ filter_mul_step h y := Real.sqrt_nonneg _
theorem series_reindex_identity (H : D.tag_of M → ℂ) (k : ℕ) : (∑' γ, H γ / D.twisted_determinant (proj_second_component D y₁ * integer_cast_bound_at_level D γ.1) y ^ k) * D.twisted_determinant (proj_second_component D y₁) y ^ k =
    ∑' γ, H γ / pair_element y₁ M γ y ^ k := by
  simp only [← tsum_mul_right, pair_element, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]

structure good_element_structure_graded_factorization_step : Prop where
  cn : image_density_property
  ch : arc_relation_property
  property_N : structural_axioms
  hc : main_structural_properties
  matrix_entry_bound_conjTranspose : domain_topology_conditions
  lv : F.theta_abelian_variety_heights
variable (H : good_element_structure_graded_factorization_step) (h₁ : y₁ ∈ D.X)
include H
theorem good_element_structure_graded_factorization_step.gamma_in_level3_implies_L_property (γ : D.tag_of M) : preserves_structure D.L D.y₀ γ.1 := (((H.lv D M).1 _).1 γ.2).1
theorem norm_sqrt_factor_squared_identity (hy : y ∈ D.X) : (‖D.twisted_determinant (proj_second_component D y₁) y‖ * filter_mul_step h₁ y) ^ 2 = inner_product_of_Z_up D y * inner_product_of_Z_up D y₁ := by
  rw [mul_pow, filter_mul_step, Real.sq_sqrt (show 0 ≤ inner_product_of_Z_up (bool_flag_fin4 h₁) y from norm_nonneg _), mul_comm, mul_comm (inner_product_of_Z_up D y)]
  exact equiv_extension_pointwise_iff H.ch H.property_N h₁ hy
include h₁
theorem denominator_nonzero_galois_analytic_approximation (hy : y ∈ D.X) : D.twisted_determinant (proj_second_component D y₁) y ≠ 0 := fun z =>
  (mul_pos (positive_galois_analytic_approximation H.ch H.property_N hy) (positive_galois_analytic_approximation H.ch H.property_N h₁)).ne' (by rw [← norm_sqrt_factor_squared_identity H h₁ hy, z]; simp)
theorem sqrt_factor_less_than_one (hy : y ∈ D.X) (ne : y ≠ y₁) : filter_mul_step h₁ y < 1 := by
  have := (H.cn D).2.2.2.1 y₁ h₁ y hy ne.symm
  rw [← equiv_extension_pointwise_iff H.ch H.property_N h₁ hy, mul_lt_iff_lt_one_left (pow_pos (norm_pos_iff.2 (denominator_nonzero_galois_analytic_approximation H h₁ hy)) 2)] at this
  exact (Real.sqrt_lt' one_pos).2 (this.trans_eq (one_pow 2).symm)
theorem sqrt_factor_at_basepoint : filter_mul_step h₁ y₁ = 1 := Real.sqrt_eq_one.2 (mul_right_cancel₀ (pow_ne_zero 2 (positive_galois_analytic_approximation H.ch H.property_N h₁).ne')
  ((equiv_extension_pointwise_iff H.ch H.property_N h₁ h₁).trans (by ring)))

theorem rational_num_bound : automorphic_data_axioms D.X (fun γ : D.tag_of M => multiplicative_action_instance γ.1) (pair_element y₁ M) (filter_mul_step h₁) fun y => 1 + ‖y‖ where
  mem γ y hy := group_action_preserves_subset (H.gamma_in_level3_implies_L_property γ) hy
  one y _ := gl_rep_one y
  mul γ δ y hy := ⟨action_composition_group_action_height_bounds_2 _ _ y, by
    have := denominator_nonzero_galois_analytic_approximation H h₁ (group_action_preserves_subset (H.gamma_in_level3_implies_L_property δ) hy)
    rw [pair_element, pair_element, pair_element, Subgroup.coe_mul, int_matrix_mul_compat_complex, ← mul_assoc, (vector_x H.cn (H.gamma_in_level3_implies_L_property δ) hy).2.1, (vector_x H.cn (H.gamma_in_level3_implies_L_property δ) hy).2.1 (proj_second_component D y₁)]
    field_simp⟩
  teichm_ller_lift γ y hy := by
    have a := norm_pos_iff.2 (denominator_nonzero_galois_analytic_approximation H h₁ hy)
    rw [pair_element, (vector_x H.cn (H.gamma_in_level3_implies_L_property γ) hy).2.1, norm_div, norm_mul, div_mul_eq_mul_div, div_eq_iff a.ne', mul_right_comm]
    refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (sqrt_metric_factor_nonneg h₁ _)) (norm_nonneg _))
      (mul_nonneg (sqrt_metric_factor_nonneg h₁ _) (norm_nonneg _))).1 ?_
    rw [mul_pow, norm_sqrt_factor_squared_identity H h₁ (group_action_preserves_subset (H.gamma_in_level3_implies_L_property γ) hy), mul_comm (filter_mul_step h₁ y), norm_sqrt_factor_squared_identity H h₁ hy, ← (vector_x H.cn (H.gamma_in_level3_implies_L_property γ) hy).2.2,
      mul_right_comm]
  pos y hy := ⟨Real.sqrt_pos.2 (positive_galois_analytic_approximation (D := bool_flag_fin4 h₁) H.ch H.property_N ((localized_domain_carrier_is_X h₁).ge hy)), lam_ge_1 y⟩
  dec := by
    obtain ⟨C, c, h, -⟩ := (H.cn (bool_flag_fin4 h₁)).2.2.2.2
    refine ⟨1 + C, 2, two_pos, fun y hy => ?_⟩
    obtain ⟨a, b, d, -⟩ := h y ((localized_domain_carrier_is_X h₁).ge hy)
    rw [filter_mul_step, Real.sq_sqrt a.le]
    linarith
  sum := by
    obtain ⟨C, C0, h⟩ := galois_coefficient_uniform_bound (D := D) H.hc
    have n := fun γ : D.tag_of M => Finset.sum_nonneg (s := Finset.univ)
      fun (p : Fin D.n × Fin D.n) _ => abs_nonneg (γ.1.1 p.1 p.2 : ℝ)
    obtain ⟨m, s⟩ := summable_power_decay (fun (γ : D.tag_of M) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j))))
      (fun γ => 1 + ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)|) 1 1 (fun γ => le_add_of_nonneg_right (n γ)) fun γ p => by
        rw [one_mul, pow_one]
        exact (Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨m, _, s.mul_left ((1 + (Finset.univ : Finset (Fin D.n × Fin D.n)).card * C) ^ m), fun γ y hy => ?_⟩
    have a := Finset.sum_le_card_nsmul Finset.univ _ _ fun (p : Fin D.n × Fin D.n) _ => h _ (H.gamma_in_level3_implies_L_property γ) y hy p.1 p.2
    have b := one_le_mul_of_one_le_of_one_le (lam_ge_1 y) (lam_ge_1 (multiplicative_action_instance γ.1 y))
    have := n γ
    rw [nsmul_eq_mul] at a
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith

theorem final_property (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ F : D.tag_of M → vec_2 D.n ℝ → ℂ, (∀ γ, D.smooth_decay_condition (F γ)) →
    (∃ (C : ℝ) (p : ℕ), ∀ γ, ∀ y ∈ D.X, ‖F γ y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖multiplicative_action_instance γ.1 y‖)) ^ p) →
    (∀ᶠ k in atTop, (fun y => ∑' γ, F γ y / D.twisted_determinant (proj_second_component D y₁ * integer_cast_bound_at_level D γ.1) y ^ k) ∈ D.tempered_analytic_functions ∧
      ∀ y ∈ D.X, Summable fun γ => F γ y / D.twisted_determinant (proj_second_component D y₁ * integer_cast_bound_at_level D γ.1) y ^ k) ∧
    TendstoUniformlyOn (fun k y => (∑' γ, F γ y / D.twisted_determinant (proj_second_component D y₁ * integer_cast_bound_at_level D γ.1) y ^ k) * D.twisted_determinant (proj_second_component D y₁) y ^ k) (F 1) atTop O := by
  have K := rational_num_bound (M := M) H h₁
  have cm : ContinuousOn (filter_mul_step h₁) D.X := ((eisenstein_series_continuous_on (D := bool_flag_fin4 h₁) H.ch).mono (localized_domain_carrier_is_X h₁).ge).sqrt
  obtain ⟨r, height_zero_real, r1, o⟩ := K.Z_satisfies_relation (l := 𝓝[D.X] y₁) (x := y₁) (eventually_mem_nhdsWithin.and
    ((continuous_const.add continuous_norm).continuousWithinAt.eventually_le_const (lt_add_one _)))
    (sqrt_factor_at_basepoint H h₁ ▸ cm y₁ h₁) (fun γ => (cm.comp (continuous_const.matrix_mulVec continuous_id).continuousOn (K.mem γ)) y₁ h₁)
    fun γ e => sqrt_factor_less_than_one H h₁ (K.mem γ y₁ h₁) fun z => e (of_card_le_r H.lv h3 h₁ γ z)
  refine ⟨_, o, fun F hF b => ⟨?_, by simp only [series_reindex_identity]; exact K.equiv_extension_preserves_injectivity b height_zero_real r1 fun _ h => h⟩⟩
  obtain ⟨c, -⟩ := H.matrix_entry_bound_conjTranspose D
  obtain ⟨C, n, h, -⟩ := (H.cn D).2.2.2.2
  have g1 := (h y₁ h₁).1
  filter_upwards [K.eventually_summable_domination b] with k ⟨u, q, hu, e⟩
  refine summable_family_analytic_membership c (fun γ => division_preserves_membership (hF γ) (evaluation_map_well_defined H.cn _).1 (fun y hy => (div_ne_zero_iff.1 (K.nonvanishing_of_jacobian γ hy)).1) k)
    (hu.mul_right ((|C| / inner_product_of_Z_up D y₁) ^ k)) (q := q + n * k)
    fun γ => ⟨mul_nonneg (e γ).1 (by positivity), fun y hy => ?_⟩
  have a := (K.p_adic_norm_formula (F γ y) k γ hy).trans_le ((e γ).2 y hy)
  have s := norm_sqrt_factor_squared_identity H h₁ hy
  have p := mul_pos (norm_pos_iff.2 (denominator_nonzero_galois_analytic_approximation H h₁ hy)) (K.pos y hy).1
  obtain ⟨g2, eta2_over_eta3_cubed, -, analytic_zeta_polynomial_dependence_result, -⟩ := h y hy
  rw [pair_element, div_pow, div_div_eq_mul_div, ← div_mul_eq_mul_div, norm_mul, norm_pow, mul_assoc, ← mul_pow] at a
  have integer_null_vector_existence_result := (h y₁ h₁).2.1
  generalize ‖D.twisted_determinant (proj_second_component D y₁) y‖ * filter_mul_step h₁ y = ν at a s p
  generalize inner_product_of_Z_up D y = G at s g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result
  generalize inner_product_of_Z_up D y₁ = G₁ at s g1 integer_null_vector_existence_result ⊢
  have n1 : ν ^ 2 ≤ ν := pow_le_of_le_one p.le
    ((sq_le_one_iff₀ p.le).1 (s.trans_le (mul_le_one₀ eta2_over_eta3_cubed g1.le integer_null_vector_existence_result))) two_ne_zero
  have z : 0 ≤ |C| / G₁ * (1 + ‖y‖) ^ n := mul_nonneg (div_nonneg (abs_nonneg C) g1.le) (by positivity)
  have shift_two : 1 ≤ ν * (|C| / G₁ * (1 + ‖y‖) ^ n) := calc
    _ ≤ |C| * (1 + ‖y‖) ^ n * G := analytic_zeta_polynomial_dependence_result.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) g2.le)
    _ = ν ^ 2 * (|C| / G₁ * (1 + ‖y‖) ^ n) := by rw [s]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right n1 z
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) shift_two)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (pow_nonneg z k)).trans_eq (by rw [mul_pow, pow_add, pow_mul]; ring)

theorem prove_x (h3 : 3 ∣ M) : ∃ O ∈ 𝓝[D.X] y₁, ∀ f ∈ D.tempered_analytic_functions, ∃ E : ℕ → vec_2 D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.symplectic_change_of_basis M k (E k) ∧ shift_le_out D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.tag_of M => f (multiplicative_action_instance γ.1 y) / D.twisted_determinant (proj_second_component D y₁ * integer_cast_bound_at_level D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.twisted_determinant (proj_second_component D y₁) y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.tag_of M, multiplicative_action_instance γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (inner_product_of_Z_up D y * inner_product_of_Z_up D y₁) ^ k) atTop (𝓝 0) := by
  obtain ⟨O, o, s⟩ := final_property H h₁ h3
  obtain ⟨c, -⟩ := H.matrix_entry_bound_conjTranspose D
  have K := rational_num_bound (M := M) H h₁
  refine ⟨O, o, fun f hf => ?_⟩
  have b : ∃ (C : ℝ) (p : ℕ), ∀ γ : D.tag_of M, ∀ y ∈ D.X, ‖f (multiplicative_action_instance γ.1 y)‖ ≤ C * ((1 + ‖y‖) * (1 + ‖multiplicative_action_instance γ.1 y‖)) ^ p :=
    let ⟨C, p, e⟩ := hf.2
    ⟨|C|, p, fun γ y hy => (e _ (K.mem γ y hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (lam_ge_1 y)) p) (by positivity) (abs_nonneg C))⟩
  obtain ⟨s1, s2⟩ := s (fun γ y => f (multiplicative_action_instance γ.1 y)) (fun γ => (analytic_invariant_under_group c (H.gamma_in_level3_implies_L_property γ) hf).1) b
  have sq : ∀ k, ∀ y ∈ D.X, (‖∑' γ, f (multiplicative_action_instance γ.1 y) / pair_element y₁ M γ y ^ k‖ * filter_mul_step h₁ y ^ k) ^ 2 = ‖∑' γ : D.tag_of M, f (multiplicative_action_instance γ.1 y) /
      D.twisted_determinant (proj_second_component D y₁ * integer_cast_bound_at_level D γ.1) y ^ k‖ ^ 2 * (inner_product_of_Z_up D y * inner_product_of_Z_up D y₁) ^ k := fun k y hy => by
    rw [← series_reindex_identity, ← norm_sqrt_factor_squared_identity H h₁ hy, norm_mul, norm_pow]
    ring
  refine ⟨fun k y => ∑' γ : D.tag_of M, f (multiplicative_action_instance γ.1 y) / D.twisted_determinant (proj_second_component D y₁ * integer_cast_bound_at_level D γ.1) y ^ k, ?_,
    s2.congr_right fun y _ => congrArg f (gl_rep_one y), fun y hy ne => ?_⟩
  · filter_upwards [s1, K.bounded_on hf.2] with k ⟨m, submatrix_2⟩ ⟨B, e⟩
    refine ⟨⟨m, fun δ hδ y hy => ?_⟩, ⟨B ^ 2 / inner_product_of_Z_up D y₁ ^ k, fun y hy => ?_⟩, fun y hy => (submatrix_2 y hy).hasSum⟩
    · have l := K.measure_m_equals_opaque_constant (h := f) k ⟨δ, hδ⟩ hy
      simp only [subgroup_finiteness_property_base, twisted_coeval_term, ← series_reindex_identity] at l
      rw [pair_element, (vector_x H.cn (H.gamma_in_level3_implies_L_property ⟨δ, hδ⟩) hy).2.1, mul_left_comm, ← mul_pow, div_mul_cancel₀ _ (denominator_nonzero_galois_analytic_approximation H h₁ hy), mul_pow] at l
      exact mul_right_cancel₀ (pow_ne_zero k (denominator_nonzero_galois_analytic_approximation H h₁ (K.mem ⟨δ, hδ⟩ y hy))) (l.trans (by unfold integer_cast_bound_at_level; ring))
    · rw [le_div_iff₀ (pow_pos (positive_galois_analytic_approximation H.ch H.property_N h₁) k), mul_assoc, ← mul_pow]
      exact (sq k y hy).symm.trans_le (pow_le_pow_left₀ (by unfold filter_mul_step; positivity) (e y hy) 2)
  · simpa only [sq _ y hy, zero_pow two_ne_zero] using
      (K.integrable_zero_2 b hy fun γ => sqrt_factor_less_than_one H h₁ (K.mem γ y hy) (ne _ γ.2)).pow 2
omit h₁

theorem injective_map_reflects : integer_matrix_properties := fun _ _ _ h3 _ h₁ => let ⟨O, o, h⟩ := prove_x H h₁ h3; ⟨_, O, o, fun _ => denominator_nonzero_galois_analytic_approximation H h₁, h⟩
theorem general_approximation_existence : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : sq_matrix D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
    ‖D.twisted_determinant g y₁‖ = inner_product_of_Z_up D y₁ ∧ ∀ f ∈ D.tempered_analytic_functions, ∃ E : ℕ → vec_2 D.n ℝ → ℂ, (∀ᶠ k in atTop, D.symplectic_change_of_basis M k (E k) ∧ shift_le_out D k (E k)) ∧
      TendstoUniformlyOn (fun k y => E k y * D.twisted_determinant g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.tag_of M, multiplicative_action_instance γ y ≠ y₁) →
        Tendsto (fun k => ‖E k y‖ ^ 2 * (inner_product_of_Z_up D y * inner_product_of_Z_up D y₁) ^ k) atTop (𝓝 0) := fun _ _ _ h3 _ h₁ =>
  let ⟨O, o, h⟩ := prove_x H h₁ h3
  ⟨_, O, o, rfl, fun f hf => (h f hf).imp fun _ e => ⟨e.1.mono fun _ a => ⟨a.1, a.2.1⟩, e.2⟩⟩

theorem equivariant_matrix_family_exists : equivariance_of_matrix_family := fun D M _ h3 y₁ h₁ => by
  obtain ⟨O, o, s⟩ := final_property H h₁ h3
  obtain ⟨c, -⟩ := H.matrix_entry_bound_conjTranspose D
  obtain ⟨C, C0, h⟩ := galois_coefficient_uniform_bound (D := D) H.hc
  obtain ⟨C₁, n, h', -⟩ := (H.cn D).2.2.2.2
  obtain ⟨B, hB⟩ := matrix_eq_entrywise ((has_relatively_compact_range.norm_bound_via_submatrix_reindex fun y : D.X => (h' y y.2).2.2.2.2).map (e2_continuity.matrix_map continuous_norm) fun _ => rfl)
  have s' := fun i j => s (fun γ y => (integer_cast_bound_at_level D γ.1⁻¹ * E D (multiplicative_action_instance γ.1 y)) i j)
    (fun γ => (analytic_invariant_under_group c (H.gamma_in_level3_implies_L_property γ) (((matrix_entries_in_subalgebra_galois_analytic_approximation.const (integer_cast_bound_at_level D γ.1⁻¹)).mul (E_in_algebra H.cn)) i j)).1) ⟨D.n * (C * B), 1, fun γ y hy => by
      have m := group_action_preserves_subset (H.gamma_in_level3_implies_L_property γ) hy
      have a := h _ (H.gamma_in_level3_implies_L_property γ⁻¹) _ m i
      rw [← action_composition_group_action_height_bounds_2, Subgroup.coe_inv, inv_mul_cancel, gl_rep_one] at a
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => (norm_mul _ _).trans_le (mul_le_mul
        ((norm_intCast _).trans_le (a k)) (le_of_abs_le (hB ⟨_, m⟩ k j)) (norm_nonneg _) (by positivity))).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring⟩
  let G : ℕ → vec_2 D.n ℝ → sq_matrix D.n ℂ := fun k y =>
    of fun i j => ∑' γ : D.tag_of M, (integer_cast_bound_at_level D γ.1⁻¹ * E D (multiplicative_action_instance γ.1 y)) i j / D.twisted_determinant (proj_second_component D y₁ * integer_cast_bound_at_level D γ.1) y ^ k
  have l : Tendsto (fun k => D.twisted_determinant (proj_second_component D y₁) y₁ ^ k • G k y₁) atTop (𝓝 (integer_cast_bound_at_level D 1⁻¹ * E D (multiplicative_action_instance 1 y₁))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      ((s' i j).2.tendsto_at (mem_of_mem_nhdsWithin h₁ o)).congr fun k => mul_comm _ _
  rw [inv_one, gl_rep_one, show integer_cast_bound_at_level D 1 = 1 from gl_int_to_matrix_R_one, one_mul] at l
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (s' i j).1,
    ((continuous_id.matrix_det.tendsto _).comp l).eventually_ne (E_relates_diag_y0_diag_y H.ch H.property_N h₁).u.ne_zero] with k a d
  have hs : ∀ y ∈ D.X, HasSum (fun γ : D.tag_of M => (D.twisted_determinant (proj_second_component D y₁ * integer_cast_bound_at_level D γ.1) y ^ k)⁻¹ • (integer_cast_bound_at_level D γ.1⁻¹ * E D (multiplicative_action_instance γ.1 y)))
      (G k y) := fun y hy => Pi.hasSum.2 fun i => Pi.hasSum.2 fun j =>
    has_sum_congr_torus_fourier_theta_series ((a i j).2 y hy).hasSum fun γ => by simp only [div_eq_inv_mul]; rfl
  refine ⟨G k, fun i j => (a i j).1, fun z => d ((det_smul _ _).trans (mul_eq_zero_of_right _ z)), fun y hy =>
    ⟨(((hs y hy).mul_left _).mul_right _).unique (has_sum_congr_torus_fourier_theta_series hasSum_zero fun γ => ?_), fun δ hδ =>
      (hs _ (group_action_preserves_subset (H.gamma_in_level3_implies_L_property ⟨δ, hδ⟩) hy)).unique (has_sum_congr_torus_fourier_theta_series ((((Equiv.mulRight (⟨δ, hδ⟩ : D.tag_of M)).hasSum_iff.2
        (hs y hy)).mul_left (integer_cast_bound_at_level D δ)).const_smul (D.twisted_determinant (integer_cast_bound_at_level D δ) y ^ k)) fun γ => ?_)⟩⟩
  · have m := (map_submodule_by_linear hy (gamma_decomposition_galois_analytic_approximation (H.gamma_in_level3_implies_L_property γ)).1 ((gamma_decomposition_galois_analytic_approximation (H.gamma_in_level3_implies_L_property γ)).2.2 y hy)).b
    rw [show (integer_cast_bound_at_level D γ.1)⁻¹ = integer_cast_bound_at_level D γ.1⁻¹ from inv_eq_right_inv (gl_int_to_matrix_R_inv γ.1).1] at m
    beta_reduce
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc, mul_assoc, ← (E_relates_diag_y0_diag_y H.ch H.property_N (group_action_preserves_subset (H.gamma_in_level3_implies_L_property γ) hy)).a,
      ← mul_assoc (integer_cast_bound_at_level D _), sub_mul, one_mul, matrix_mul_right_cancel m, sub_self, smul_zero]
  · have z := vector_x (γ := δ) H.cn (H.gamma_in_level3_implies_L_property ⟨δ, hδ⟩) hy
    simp only [Function.comp, Equiv.coe_mulRight, Subgroup.coe_mul, Matrix.mul_smul, smul_smul, action_composition_group_action_height_bounds_2]
    rw [← mul_assoc (integer_cast_bound_at_level D δ), ← int_matrix_mul_compat_complex, _root_.mul_inv_rev, mul_inv_cancel_left, int_matrix_mul_compat_complex, ← mul_assoc (proj_second_component D y₁), z.2.1, mul_pow,
      mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero k z.1), mul_one]

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
