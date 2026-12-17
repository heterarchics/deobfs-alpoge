module

public import Proofs.kahler_wedge_period_integral
public import Proofs.adjoin_transitivity_valuation
public import Proofs.kahler_differential_derivations
public import Proofs.complex_poly_evaluation
public import Proofs.analytic_poly_eval
public import Proofs.analytic_zero_set_measure
public import Proofs.gaussian_summability_theta_3
public import Proofs.gaussian_theta_summability_4

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory Filter Topology complex_poly_evaluation

private def jacobian_matrix_gaussian_theta_transformations {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun s t => Fin.cases (h s z) (fun j => fderiv ℂ (h s) z (Pi.single j 1)) t

private theorem det_quotient_scaling {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (q : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) (hh : ∀ s, DifferentiableAt ℂ (h s) z)
    (hq : DifferentiableAt ℂ q z) (zero_character_bounded_denominator : q z ≠ 0) :
    (jacobian_matrix_gaussian_theta_transformations (fun s w => h s w / q w) z).det =
      (jacobian_matrix_gaussian_theta_transformations h z).det / q z ^ (g + 1) := by
  classical
  set U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun a t =>
    if a = t then 1 else if a = 0 then
      Fin.cases (0 : ℂ) (fun j => -fderiv ℂ q z (Pi.single j 1) / q z) t else 0 with hU
  have det_norm_eq_one : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hU]
    · intro a t hypotheses_imply_all_satisfying
      have kernel_nonzero : a ≠ t := fun h => lt_irrefl _ (h ▸ hypotheses_imply_all_satisfying)
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact Fin.not_lt_zero _ hypotheses_imply_all_satisfying
      simp [hU, kernel_nonzero, ha0]
  have hderiv : ∀ s (v : Fin g → ℂ), fderiv ℂ (fun w => h s w / q w) z v =
      fderiv ℂ (h s) z v / q z - h s z * fderiv ℂ q z v / q z ^ 2 := by
    intro s v
    have hinv := (hasFDerivAt_inv zero_character_bounded_denominator).comp z hq.hasFDerivAt
    have hm := (hh s).hasFDerivAt.mul hinv
    have h_sum_elim_eq : (fun w => h s w / q w) = fun w => h s w * ((fun x => x⁻¹) ∘ q) w := by
      funext w; simp [div_eq_mul_inv]
    rw [h_sum_elim_eq, show (fun w => h s w * ((fun x => x⁻¹) ∘ q) w) = h s * ((fun x => x⁻¹) ∘ q) from rfl,
      hm.fderiv]
    simp [ContinuousLinearMap.comp_apply]
    field_simp
    ring
  have h_matrix_def : jacobian_matrix_gaussian_theta_transformations (fun s w => h s w / q w) z =
      (q z)⁻¹ • (jacobian_matrix_gaussian_theta_transformations h z * U) := by
    ext s t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [jacobian_matrix_gaussian_theta_transformations, Matrix.mul_apply, hU, div_eq_mul_inv, mul_comm]
    · simp only [jacobian_matrix_gaussian_theta_transformations, Matrix.of_apply, Fin.cases_succ, Matrix.smul_apply,
        Matrix.mul_apply, hderiv, smul_eq_mul]
      rw [Fin.sum_univ_succ]
      simp [hU, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, Fin.succ_inj]
      field_simp
      ring
  rw [h_matrix_def, Matrix.det_smul, Matrix.det_mul, det_norm_eq_one, Fintype.card_fin, mul_one, inv_pow,
    eq_div_iff (pow_ne_zero _ zero_character_bounded_denominator), mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ zero_character_bounded_denominator),
    one_mul]

private theorem det_equals_bilinear_form_determinant {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (e : Fin (g + 1) → derivation_rank_kernel_structure g M) :
    extended_jacobian_determinant M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) =
      (jacobian_matrix_gaussian_theta_transformations (fun s w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (e s)) z).det := by
  rw [← Matrix.det_reindex_self (_root_.finSuccEquiv g) (jacobian_matrix_gaussian_theta_transformations _ z), extended_jacobian_determinant]
  congr 1
  ext s t
  cases s <;> cases t <;> simp [jacobian_matrix_gaussian_theta_transformations, Matrix.reindex_apply]

private theorem jacobian_det_expansion {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (z : Fin g → ℂ) :
    (jacobian_matrix_gaussian_theta_transformations h z).det = ∑ k : Fin (g + 1), (-1) ^ (k : ℕ) * h k z *
      (Matrix.of fun j l : Fin g => fderiv ℂ (h (k.succAbove j)) z (Pi.single l 1)).det := by
  rw [jacobian_matrix_gaussian_theta_transformations, Matrix.det_succ_column_zero]
  rfl

private theorem morphism_nonzero {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g) : m.canonical_kahler_generator L K ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    m.isTranscendenceBasis.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) :=
    charZero_of_injective_algebraMap (algebraMap L _).injective
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, homogeneous_submodule_as_span⟩ := derivation_basis_conjecture_package_gaussian_theta_transformations_2 main_result_wrapper_gaussian_theta_transformations
    derivation_basis_preserved_under_separable_extension_instance L K g (fun j => (m.coord j : K)) ⟨m.isTranscendenceBasis, hsep⟩
  have hb := determinant_bound_composition.exterior_power_basis_nonzero (Module.Basis.mk hli homogeneous_submodule_as_span.ge)
  rw [Module.Basis.coe_mk] at hb
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  simp only [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, Algebra.algebraMap_self, RingHom.id_apply]
  exact smul_ne_zero hc hb

theorem main_result_144 : period_matrix_divisibility_property := by
  intro g M hM τ hτ L _ _ i y κ hθ hκ F _ _ ρ hρ m₀ h_diff_determinant b e V hyb hW
  have h_aeval_nonzero := lindemann_weierstrass_zero_set_and_aeval theta_function_analytic_on_univ zero_set_of_analytic_function_is_null
  have hS : torsion_valuation_setup i τ ρ := ⟨hρ, fun c =>
    differentiableOn_univ.1 (theta_function_analytic_on_univ g M τ hτ c).differentiableOn,
    fun Q hQ => h_aeval_nonzero g M τ hτ L i Q hQ⟩
  have hdiff : ∀ c, Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := hS.differentiable
  set c₀ := zero_cocycle (g := g) hM with hc₀
  set r : Fin (g + 1) → intermediate_field_from_ratio hM ρ := fun j => normalized_evaluation hM ρ (e j) with hr
  set prop_to_sign : Fin (g + 1) → intermediate_field_from_ratio hM ρ :=
    fun k => algebraMap L (intermediate_field_from_ratio hM ρ) ((-1 : L) ^ (k : ℕ)) with approx_alt_form
  have weight_decomposition_proximity_2 := fun k : Fin (g + 1) => main_result_20 theta_function_analytic_on_univ h_aeval_nonzero g M hM τ hτ
    L i F ρ hρ m₀ (fun j => r (k.succAbove j))
  choose J left_kernel_of_one_minus_eps h_witness_76 using weight_decomposition_proximity_2
  have hω : (∑ k, prop_to_sign k * r k * J k) = V * algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2) := by
    apply smul_left_injective (intermediate_field_from_ratio hM ρ) (morphism_nonzero m₀)
    show (∑ k, prop_to_sign k * r k * J k) • m₀.canonical_kahler_generator L _ =
      (V * algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2)) • m₀.canonical_kahler_generator L _
    rw [mul_smul, ← hW, kaehler_differential_wedge_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [left_kernel_of_one_minus_eps k, smul_smul]
    simp [approx_alt_form, hr]
  have h_siegel_exists : ρ (X c₀) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := nonvanishing_of_period_matrix_gaussian_theta_transformations_3 g M τ hτ c₀
    have h1 := poly_eval_vanishes_on_ideal hρ h0 z
    simp [poly_eval_complex, twisted_polynomial_eval] at h1
    exact hz h1
  have h_ratio_in_oval : ∀ c, ∀ᶠ z in cozero_open_filter g, ∀ᶠ w in 𝓝 z,
      theta_series_with_shift_gaussian_theta_transformations_3 M τ w c₀ ≠ 0 ∧
        field_elem_eval i τ (normalized_evaluation hM ρ c) w = theta_series_with_shift_gaussian_theta_transformations_3 M τ w c / theta_series_with_shift_gaussian_theta_transformations_3 M τ w c₀ := by
    intro c
    have h1 := rational_function_eval_eq hS h_siegel_exists (P := X c) (k := ((normalized_evaluation hM ρ c : _) : F)) rfl
    filter_upwards [cozero_filter_nhdr_eventually h1] with z hz
    filter_upwards [hz] with w hw
    simpa [poly_eval_complex, twisted_polynomial_eval] using hw
  have h_eval_sign_formula : ∀ k, ∀ᶠ z in cozero_open_filter g, field_elem_eval i τ (prop_to_sign k) z = (-1) ^ (k : ℕ) := by
    intro k
    filter_upwards [field_elem_eval_algebra_map (hM := hM) hS ((-1 : L) ^ (k : ℕ))] with z hz
    rw [approx_alt_form]
    simpa using hz
  have hopen : ∀ᶠ z in cozero_open_filter g,
      (∀ k, ∀ᶠ w in 𝓝 z, theta_series_with_shift_gaussian_theta_transformations_3 M τ w c₀ ≠ 0 ∧
        field_elem_eval i τ (r k) w = theta_series_with_shift_gaussian_theta_transformations_3 M τ w (e k) / theta_series_with_shift_gaussian_theta_transformations_3 M τ w c₀) ∧
      (∀ k, field_elem_eval i τ (prop_to_sign k) z = (-1) ^ (k : ℕ)) ∧
      (∀ k, field_elem_eval i τ (prop_to_sign k * r k * J k) z =
        field_elem_eval i τ (prop_to_sign k * r k) z * field_elem_eval i τ (J k) z) ∧
      (∀ k, field_elem_eval i τ (prop_to_sign k * r k) z = field_elem_eval i τ (prop_to_sign k) z * field_elem_eval i τ (r k) z) ∧
      field_elem_eval i τ (∑ k, prop_to_sign k * r k * J k) z = ∑ k, field_elem_eval i τ (prop_to_sign k * r k * J k) z ∧
      field_elem_eval i τ (V * algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2)) z =
        field_elem_eval i τ V z * field_elem_eval i τ (algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2)) z ∧
      field_elem_eval i τ (algebraMap L (intermediate_field_from_ratio hM ρ) (y b ^ 2)) z = i (y b ^ 2) := by
    refine (eventually_all.2 fun k => h_ratio_in_oval (e k)).and ((eventually_all.2 h_eval_sign_formula).and
      ((eventually_all.2 fun k => field_elem_eval_mul hS (prop_to_sign k * r k) (J k)).and
      ((eventually_all.2 fun k => field_elem_eval_mul hS (prop_to_sign k) (r k)).and
      ((field_elem_eval_finset_sum hS Finset.univ fun k => prop_to_sign k * r k * J k).and
      ((field_elem_eval_mul hS V _).and (field_elem_eval_algebra_map hS _))))))
  filter_upwards [cozero_filter_ae hopen, h_diff_determinant, ae_all_iff.2 h_witness_76] with z hz det_nonzero j_eq_inv_mul
  obtain ⟨h_log_deriv_eq, log_height_upper_bound_height_bounds_and_monotonicity, hm1, exponential_inverse_for_level_two, hsum, h_finite_dim_sub, hya⟩ := hz
  have self_of_nhds_2 := fun k => (h_log_deriv_eq k).self_of_nhds
  have zero_character_bounded_denominator : theta_series_with_shift_gaussian_theta_transformations_3 M τ z c₀ ≠ 0 := (self_of_nhds_2 0).1
  have fderiv_of_smooth_map_differentiable : ∀ k (v : Fin g → ℂ), fderiv ℂ (field_elem_eval i τ (r k)) z v =
      fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (e k) / theta_series_with_shift_gaussian_theta_transformations_3 M τ w c₀) z v := by
    intro k v
    rw [Filter.EventuallyEq.fderiv_eq ((h_log_deriv_eq k).mono fun w hw => hw.2)]
  have v_le_bound_expr : field_elem_eval i τ V z * i (y b) ^ 2 * (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) =
      extended_jacobian_determinant M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) /
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z c₀ ^ (g + 1) := by
    rw [det_equals_bilinear_form_determinant, ← det_quotient_scaling _ _ z (fun s => hdiff _ z) (hdiff _ z) zero_character_bounded_denominator,
      jacobian_det_expansion, ← det_nonzero, ← map_pow, ← hya, ← h_finite_dim_sub, ← hω, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm1, exponential_inverse_for_level_two, log_height_upper_bound_height_bounds_and_monotonicity, (self_of_nhds_2 k).2, mul_assoc, j_eq_inv_mul k]
    congr 1
    congr 1
    ext j l
    simp only [Matrix.of_apply]
    exact fderiv_of_smooth_map_differentiable _ _
  have hb : theta_series_zero_linear_term M τ b = κ * i (y b) := by
    simpa using congrFun hθ b
  have hi : i (y b) ≠ 0 := (map_ne_zero i).2 hyb
  have h_two_pi_i_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  show field_elem_eval i τ V z = _
  rw [normalized_period_integral, hb, div_div, eq_div_iff (by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_two_pi_i_ne_zero) (pow_ne_zero _ (mul_ne_zero hκ hi)))
      (pow_ne_zero _ zero_character_bounded_denominator))]
  rw [eq_div_iff (pow_ne_zero _ zero_character_bounded_denominator)] at v_le_bound_expr
  linear_combination v_le_bound_expr

end bounded_height_framework_2.gaussian_theta_transformations
