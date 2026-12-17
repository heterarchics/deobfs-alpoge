import Proofs.gauss_sum_periodicity
import Proofs.field_adjoin_transfer
import Proofs.valuation_roots_unity
import Proofs.analytic_algebraic_closure
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.R
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym main_result_3_2 transcendence_flatness_framework product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions upper_half_plane_abc_analytic_foundation fiber_action_on_point extend_action upper_to_real_block)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (IC over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence lattice_reindexing_linear_maps T_structure)
variable {g M m n : ℕ}

theorem exists_decomposition_with_divisibility (hM : 0 < M) (h4 : 4 ∣ M) (b : finite_index_full_lattice g) : ∃ (c : extended_index_type_sieve_bilinear_intersection_axioms g M) (b₀ k : finite_index_full_lattice g), b = b₀ + (4 : ℤ) • k ∧
    ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b₀ i := by
  obtain ⟨e, rfl⟩ := h4
  have h : ∀ i, ∃ a : ℕ, a < 4 ∧ (a : ℤ) = b i % 4 := fun i => ⟨(b i % 4).toNat, by omega, by omega⟩
  choose a h1 h2 using h
  refine ⟨fun i => ⟨a i * e, Nat.mul_lt_mul_of_pos_right (h1 i) (by omega)⟩, fun i => a i, fun i => b i / 4,
    funext fun i => ?_, fun i => by push_cast; ring⟩
  have := h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
theorem shifted_function_scales_by_root_of_unity {F : Type} [CommRing F] {l : ℤ} {ζ : ℤ → F} {u : finite_index_full_lattice g → F} (S : graded_system (2 * l) ζ u) (b k : finite_index_full_lattice g) :
    ∃ j, u (l • (b + (4 : ℤ) • k)) = ζ j * u (l • b) :=
  ⟨_, by rw [← S.affine_transform (l • b) k]; congr 1; module⟩
theorem gauss_sum_identity_gauss_sum_identities (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : extended_index_type_sieve_bilinear_intersection_axioms g M} {b : finite_index_full_lattice g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (τ : valuation_ring_structure g) : theta_function_evaluation_at_scaled_point (2 * l) τ ((l : ℤ) • b) = rational_theta_series M τ c := by
  rw [theta_function_evaluation_at_scaled_point, rational_theta_series]; congr 1; ext i
  have : (4 : ℚ) * (c i : ℕ) = M * b i := by exact_mod_cast h i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast; field_simp; linear_combination -this
theorem generalized_gauss_sum_identity (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : extended_index_type_sieve_bilinear_intersection_axioms g M} {b : finite_index_full_lattice g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (τ : valuation_ring_structure g) : unit_is_type_fn l c₀ τ ((l : ℤ) • b) = boltzmann_factor M c₀ τ c := by rw [unit_is_type_fn, gauss_sum_identity_gauss_sum_identities hM hl h, boltzmann_factor]
theorem gauss_sum_multiplicative_and_nonvanishing (H : transcendence_basis_derivation_transfer) {l : ℕ} (hl : 0 < l) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    graded_system (2 * (l : ℤ)) (complex_exponential_at_rational (2 * l)) (theta_function_evaluation_at_scaled_point (2 * l) τ) ∧ injective_family_def (2 * (l : ℤ)) (theta_function_evaluation_at_scaled_point (2 * l) τ) := H g (2 * l) (by omega) τ hτ
theorem gauss_sum_multiplicative_property (H : transcendence_basis_derivation_transfer) {l : ℕ} (hl : 0 < l) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    graded_system (2 * (l : ℤ)) (complex_exponential_at_rational (2 * l)) (unit_is_type_fn l c₀ τ) := by
  have : unit_is_type_fn l c₀ τ = fun a => (rational_theta_series M τ c₀)⁻¹ * theta_function_evaluation_at_scaled_point (2 * l) τ a := by ext a; rw [unit_is_type_fn, div_eq_inv_mul]
  rw [this]; exact valuation_gauss_sum_transcendence.structure_scale_u (gauss_sum_multiplicative_and_nonvanishing H hl hτ).1 _
theorem gauss_sum_values_in_ideal_closure {F : Type} [Field F] (hM : 0 < M) (h4 : 4 ∣ M) {l : ℤ} (hl : l ≠ 0) {ζ : ℤ → F} {u : finite_index_full_lattice g → F}
    (S : graded_system (2 * l) ζ u) (s : Set F)
    (h : ∀ (b : finite_index_full_lattice g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → u (l • b) ∈ IC s) :
    (∀ k, ζ k ∈ IC s) ∧ ∀ a, 2 ^ g * u a ∈ IC s := by
  have h0 : 2 * l ≠ 0 := by omega
  refine ⟨fun k => linear_recurrence_and_polynomial_bounds.mem_integral_closure_iff_valuation_subring.2 fun O _ => (O.valuation_le_one_iff _).1 (valuation_gauss_sum_transcendence.valuation_of_zeta_is_one _ S h0 k).le,
    fun a => linear_recurrence_and_polynomial_bounds.mem_integral_closure_iff_valuation_subring.2 fun O hO => (O.valuation_le_one_iff _).1 (valuation_gauss_sum_transcendence.scaled_product_lower_bound _ S h0 (fun x => ?_) a)⟩
  obtain ⟨c, b, k, e, hc⟩ := exists_decomposition_with_divisibility hM h4 ((2 : ℤ) • x)
  obtain ⟨j, hj⟩ := shifted_function_scales_by_root_of_unity S b k
  rw [mul_comm, mul_smul, e, hj, map_mul, valuation_gauss_sum_transcendence.valuation_of_zeta_is_one _ S h0, one_mul]
  exact (O.valuation_le_one_iff _).2 (linear_recurrence_and_polynomial_bounds.mem_integral_closure_iff_valuation_subring.1 (h b c hc) O hO)

theorem aeval_integral_iff_algebraic_independence {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} :
    (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.IsIntegralElem a ↔ a ∈ integral_closure_with_rationals T := by
  rw [linear_recurrence_and_polynomial_bounds.int_independent_of_index, linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_3]
  refine ⟨fun h O h1 h2 => h O fun x => ?_, fun h O h1 => h O (fun i => by simpa using h1 (MvPolynomial.X i))
    fun q => by simpa using h1 (MvPolynomial.C q)⟩
  induction x using MvPolynomial.induction_on with
  | C q => simpa using h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using h1 i)
theorem ring_hom_preserves_algebraic_set {σ L : Type} [Field L] [CharZero L] {T : σ → L} (φ : integral_closure_with_rationals T →+* ℂ) {a : L} (h : a ∈ integral_closure_with_rationals T) :
    val φ a ∈ integral_closure_with_rationals fun i => val φ (T i) := by
  obtain ⟨P, hP, e⟩ := aeval_integral_iff_algebraic_independence.2 h
  let j := (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.codRestrict (integral_closure_with_rationals T) fun x =>
    aeval_integral_iff_algebraic_independence.1 (RingHom.isIntegralElem_map _)
  have h1 : P.eval₂ j ⟨a, h⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ P j (integral_closure_with_rationals T).subtype _).trans e)
  have h2 : (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℚ →ₐ[ℚ] ℂ).toRingHom = φ.comp j :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
      refine (MvPolynomial.aeval_X _ i).trans ((linear_recurrence_and_polynomial_bounds.val_apply_coe φ (linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T i)).trans (congrArg φ (Subtype.ext ?_)))
      exact (MvPolynomial.aeval_X T i).symm
  refine aeval_integral_iff_algebraic_independence.1 ⟨P, hP, ?_⟩
  rw [h2, linear_recurrence_and_polynomial_bounds.val_apply_coe φ h, ← Polynomial.hom_eval₂, h1, map_zero]
theorem is_relation_preserved_under_ring_hom {L : Type} [Field L] {A : Subring L} (φ : A →+* ℂ) {I : index_data_structure g M m} {X : ℕ} {ξ : Fin m → L}
    (hξ : ∀ i, ξ i ∈ A) {t : adic_completion_fundamentals g M} (h : Is I X ξ t) : Is I X (fun i => val φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · rw [← linear_recurrence_and_polynomial_bounds.val_phi_finset_prod φ T fun c _ => hξ _, ← linear_recurrence_and_polynomial_bounds.valuation_val_mul φ (hξ _) (prod_mem fun c _ => hξ _), h2, linear_recurrence_and_polynomial_bounds.val_phi_one]
    · rw [← linear_recurrence_and_polynomial_bounds.val_phi_finset_prod φ T fun c _ => hξ _, ← linear_recurrence_and_polynomial_bounds.valuation_val_mul φ (hξ _) (prod_mem fun c _ => hξ _), h3, linear_recurrence_and_polynomial_bounds.val_phi_one]
    · exact (congrArg (val φ) h4).trans (linear_recurrence_and_polynomial_bounds.val_map_sub φ (hξ _) (hξ _))
    · exact (linear_recurrence_and_polynomial_bounds.val_map_sub φ (hξ _) (hξ _)).symm.trans ((congrArg (val φ) (h5 c)).trans (linear_recurrence_and_polynomial_bounds.valuation_val_mul φ (hξ _) (hξ _)))
  · obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
    refine ⟨h1, h2, h3, congrArg (val φ) h4, fun c => congrArg (val φ) (h5 c),
      fun c hc => (congrArg (val φ) (reduction_coordinate_height_dichotomy c hc)).trans (linear_recurrence_and_polynomial_bounds.val_zero_eq_zero_cost_monotonicity_and_valuation_properties φ), fun c hc => ⟨?_, ?_⟩, z_sub_x_ne_zero⟩
    · rw [← linear_recurrence_and_polynomial_bounds.val_map_pow φ (hξ _), ← linear_recurrence_and_polynomial_bounds.val_map_pow φ (hξ _), ← linear_recurrence_and_polynomial_bounds.valuation_val_mul φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1]
    · rw [← linear_recurrence_and_polynomial_bounds.valuation_val_mul φ (hξ _) (hξ _), (h7 c hc).2, linear_recurrence_and_polynomial_bounds.val_phi_one]

section
variable {d : Type} [Fintype d] {r : ℝ} {y : d → ℂ} {f f' : ℂ → ℂ}
theorem iff_analytic_integral : analytic_function_algebraic_dependence r y f ↔ AnalyticOnNhd ℂ f upper_half_plane_abc_analytic_foundation ∧ ∀ u ∈ upper_half_plane_abc_analytic_foundation, f u ∈ integral_closure_with_rationals (upper_set r y u) := by
  refine ⟨fun ⟨a, P, b, c⟩ => ⟨a, fun u hu => aeval_integral_iff_algebraic_independence.1 ⟨P, b, c u hu⟩⟩, fun ⟨a, b⟩ => ⟨a, torus_fourier_theta_series.integral_element_uniform_minpoly
    (isOpen_lt continuous_const continuous_im) ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩) ?_ a
    fun u hu => aeval_integral_iff_algebraic_independence.2 (b u hu)⟩⟩
  rintro (_ | i)
  · exact fun u _ => (torus_fourier_theta_series.complex_exp_differentiable_torus_fourier_theta_series.const_mul (r : ℂ)).analyticAt u
  · exact analyticOnNhd_const
theorem mul_analytic_combinatorics (h : analytic_function_algebraic_dependence r y f) (h' : analytic_function_algebraic_dependence r y f') : analytic_function_algebraic_dependence r y fun u => f u * f' u :=
  iff_analytic_integral.2 ⟨h.1.mul h'.1, fun u hu => mul_mem ((iff_analytic_integral.1 h).2 u hu) ((iff_analytic_integral.1 h').2 u hu)⟩
theorem pred_sub_gauss_sum_identities (h : analytic_function_algebraic_dependence r y f) (h' : analytic_function_algebraic_dependence r y f') : analytic_function_algebraic_dependence r y fun u => f u - f' u :=
  iff_analytic_integral.2 ⟨h.1.sub h'.1, fun u hu => sub_mem ((iff_analytic_integral.1 h).2 u hu) ((iff_analytic_integral.1 h').2 u hu)⟩
theorem pred_pow_gauss_sum_identities (h : analytic_function_algebraic_dependence r y f) (k : ℕ) : analytic_function_algebraic_dependence r y fun u => f u ^ k :=
  iff_analytic_integral.2 ⟨h.1.pow k, fun u hu => pow_mem ((iff_analytic_integral.1 h).2 u hu) k⟩
theorem pred_const_gauss_sum_identities (q : ℚ) : analytic_function_algebraic_dependence r y fun _ => (q : ℂ) := iff_analytic_integral.2 ⟨analyticOnNhd_const, fun _ _ => linear_recurrence_and_polynomial_bounds.mem_adjoin_of_ratCast _ q⟩
theorem pred_congr_gauss_sum_identities (h : analytic_function_algebraic_dependence r y f) (e : ∀ u ∈ upper_half_plane_abc_analytic_foundation, f u = f' u) : analytic_function_algebraic_dependence r y f' :=
  iff_analytic_integral.2 ⟨h.1.congr (isOpen_lt continuous_const continuous_im) e, fun u hu => e u hu ▸ (iff_analytic_integral.1 h).2 u hu⟩
theorem decay_pow {q : ℚ} (h : exponential_growth_rate f q) (k : ℕ) : exponential_growth_rate (fun u => f u ^ k) (k * q) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ k, pow_ne_zero k hc, (h.pow k).congr fun u => ?_⟩
  rw [div_pow, ← zpow_natCast (ex _), ← torus_fourier_theta_series.exp_integer_power]; congr 2; push_cast; ring
theorem pigeonhole_large_coordinate : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (comap im atTop) :=
  tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp)
theorem decay_positive_tendsto_zero {q : ℚ} (h : exponential_growth_rate f q) (hq : 0 < q) : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0) := by
  obtain ⟨c, -, h⟩ := h
  have h1 : Tendsto (fun t : ℝ => ex (q * (t * I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (r := 2 * Real.pi * q) (by positivity))).congr fun t => ?_
    simp [torus_fourier_theta_series.complex_exp_norm_torus_fourier_theta_series, mul_assoc]
  have := (h.comp pigeonhole_large_coordinate).mul h1
  rw [mul_zero] at this
  exact this.congr fun t => div_mul_cancel₀ _ (torus_fourier_theta_series.exp_complex_nonzero _)
theorem decay_zero_tendsto_nonzero (h : exponential_growth_rate f 0) : ∃ c, c ≠ 0 ∧ Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, (h.comp pigeonhole_large_coordinate).congr fun t => by simp [torus_fourier_theta_series.ex_zero]⟩
theorem pred_tendsto_exists (pu : analytic_growth_rate_existence) (h : analytic_function_algebraic_dependence r y f) : ∃ c, Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  by_cases h0 : ∃ u ∈ upper_half_plane_abc_analytic_foundation, f u ≠ 0
  · obtain ⟨q, hq, a⟩ := pu d r y f h h0
    rcases hq.eq_or_lt with rfl | hq
    · exact let ⟨c, _, b⟩ := decay_zero_tendsto_nonzero a; ⟨c, b⟩
    · exact ⟨0, decay_positive_tendsto_zero a hq⟩
  · refine ⟨0, tendsto_const_nhds.congr' ((pigeonhole_large_coordinate.eventually eventually_in_set_gauss_sum_identities).mono fun t ht => ?_)⟩
    by_contra e; exact h0 ⟨_, ht, Ne.symm e⟩
end
theorem sym_is_symm_inv {τ : valuation_ring_structure g} (h : τ.IsSymm) : sym (main_result_3_2 τ) = τ := by
  ext i j; simp only [sym, main_result_3_2, of_apply]; split_ifs
  exacts [rfl, h.apply i j]
theorem sym_inv_x (v : upper_triangle_function g) : main_result_3_2 (sym v) = v := by ext p; simp [sym, main_result_3_2, p.2]
theorem sym_tendsto_eval (theta_norm_determinant_power_holds_unconditionally : analytic_on_symmetric_domain_number_theoretic_transfer) {β : ℂ → upper_triangle_function g} {b : upper_triangle_function g} (h : structure_good_function β b) (x : fin_g_coproduct g → ℚ) :
    Tendsto (fun t : ℝ => coefficient_true_branch (sym (β (t * I))) x) atTop (𝓝 (coefficient_true_branch (sym b) x)) :=
  (theta_norm_determinant_power_holds_unconditionally g x b h.1).continuousAt.tendsto.comp h.2

end matrix_quadratic_form_bounds.number_theoretic_transfer.R
