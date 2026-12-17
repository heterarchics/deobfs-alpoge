import Proofs.eigenform_cocycle_existence

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S automorphic_transfer_framework.theta_operator_algebra automorphic_transfer_framework.augmented_filter_structure MvPolynomial
open theta_series_lie_algebra (co at_5 coefficient_sum_type)
open approximation_growth_bounds (E Le growth_param_conditions approximate_function le_R_implies_le_E)
open fast_growing_bounds_algebraic.B (bounded_at_level)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)

theorem scaling_factor_existence {X C : ℝ} {a : ℕ} (a0 : a ≠ 0) (h : X ^ a ≤ C) : X ≤ max 1 C :=
  (le_total X 1).elim le_max_of_le_left fun c => le_max_of_le_right ((le_self_pow₀ c a0).trans h)
theorem product_power_inequality_bounded_height_polynomials_and_eigenform_existence {ψ p η J X Y d γ C C₁ C₂ : ℝ} {m N q j a : ℕ} (combined_map_first_component : 0 ≤ ψ) (p0 : 0 ≤ p) (eta_pos : 0 ≤ η) (eisenstein_lambert_series : 0 ≤ J) (d0 : 0 ≤ d) (h_gamma_nonneg : 0 ≤ γ)
    (a0 : a ≠ 0) (e : q * m = j * N) (h : ψ ≤ C * X * Y) (h₁ : (p * X) ^ 4 * d ^ (2 * m) ≤ C₁)
    (h₂ : (η * Y) ^ (2 * a) * (J ^ 2 * γ ^ j) ^ (a * N) ≤ C₂) :
    (ψ * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m ≤ C ^ 2 * (max 1 C₁ * max 1 C₂) :=
  calc _ ≤ (C * X * Y * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m := by gcongr
    _ = C ^ 2 * (((p * X) ^ 2 * d ^ m) * ((η * Y) ^ 2 * (J ^ 2 * γ ^ j) ^ N)) := by
      rw [mul_pow d, ← pow_mul γ, e, mul_pow (J ^ 2), ← pow_mul γ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (scaling_factor_existence two_ne_zero (le_of_eq_of_le (by ring) h₁))
      (scaling_factor_existence a0 (le_of_eq_of_le (by rw [mul_pow (_ ^ 2) (_ ^ N), ← pow_mul, ← pow_mul _ N, mul_comm N]) h₂)) (by positivity)
      (zero_le_one.trans (le_max_left _ _))) (sq_nonneg C)
theorem nz {C x y : ℝ} {k : ℕ} (kappa_injective : k ≠ 0) (h : 1 ≤ C * (x ^ k * y)) : x ≠ 0 ∧ y ≠ 0 :=
  have : x ^ k * y ≠ 0 := right_ne_zero_of_mul (one_pos.trans_le h).ne'
  ⟨ne_zero_pow kappa_injective (left_ne_zero_of_mul this), right_ne_zero_of_mul this⟩

theorem final_classification (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (property_N : structural_axioms) (fiber_norm_scaling : m_def_14) : def_vanishing_condition := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 sign_form ab₁ ab₂ symplectic_block_from_XZ sr fs sc lw δ P ⟨⟨k, delta_power_in_integral_ring, hP⟩, -⟩
  obtain ⟨q, s, fiber_norm_scaling⟩ := fiber_norm_scaling n D μ₀ h₀ g r B 𝔲 e
  refine separating_extension (D := D.bot_2) (fun _ => And.left) fun μ₁ m₁ c₁ => ?_
  replace m₁ : μ₁ ∈ affine_set D μ₀ := m₁
  obtain ⟨a0, h_gamma_weighted, ring_int_embedding, q0⟩ : 0 < a₁ ∧ 0 < a₂ ∧ 0 < j ∧ 0 < q := ⟨fs.law.1, sc.jet_implies.1, sc.jet_implies.2.1, fiber_norm_scaling.le.1⟩
  obtain ⟨U, exists_le_witness, upper_sub, hU⟩ := fs.construct_lattice_data _ (scaled_y0 e m₁).1
  obtain ⟨k', bound_composed, h, hh, h0, hH⟩ := sc.construct_lattice_data _ (scaled_y0 e m₁).2.1
  have z₁ := fun T m => nz four_ne_zero (fs.low.choose_spec T m)
  have z₂ := fun y m => nz (by positivity) (sc.low.choose_spec y m)
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₁ _ (scaled_y0 e m₁).1).1)
  obtain ⟨c_prime, n₀'⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₂ _ (scaled_y0 e m₁).2.1).1)
  have d0 : ∀ μ ∈ affine_set D μ₀, 0 < imaginary_part_det (e.σ μ).1 := fun μ m => (scaled_y0 e m).1.2.2.det_pos
  have g_at_base : ∀ μ ∈ affine_set D μ₀, 0 < inner_product_of_Z_up B.D (e.σ μ).2 := fun μ m =>
    (norm_nonneg _).lt_of_ne' (ne_zero_pow ring_int_embedding.ne' (right_ne_zero_of_mul (z₂ _ (scaled_y0 e m).2.1).2))
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + k ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ ring_int_embedding).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + k ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ (mul_pos q0 a0)).trans (Nat.le_mul_of_pos_left _ h_gamma_weighted)))
  let T := bounded_degree_condition_witness_weighted_valuation D μ₀ (fun μ => co M (e.σ μ).1) (fun μ => t (e.σ μ).2) (E 1 b)
  have T₁ : ∀ c, T 1 0 (property_R_monotone_with_params e (theta_series_lie_algebra.fin_enum_to_poly_ring c.1)) fun μ => co M (e.σ μ).1 c := fun c => by
    have v : ∀ {l} p, bounded_at_level l b (theta_series_lie_algebra.fin_enum_to_poly_ring c.1 p) := fun p => by
      obtain ⟨_ | o, c⟩ := c
      exacts [⟨1, ⟨by simp [theta_series_lie_algebra.fin_enum_to_poly_ring], by simp [theta_series_lie_algebra.fin_enum_to_poly_ring]⟩, .rational_num_bound⟩, .ite_bound _ .one_2]
    have cr : ∀ {l}, Le l b (Fintype.card (Fin r)) := .le_of_le_R ((Fintype.card_fin r).trans_le sr.2.1)
    refine ⟨⟨(coefficient_satisfies_relation property_N h₀ e a x M c).ho, (coefficient_satisfies_relation property_N h₀ e a x M c).fintype_index⟩, integral_valued_implies_bounded_denominator fun i => bounded_at_level.approximate_function (k := 0) (j := 50) sign_form ?_,
      fun μ μ' s s' y _ => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
    rw [property_R_monotone_with_params, div_eq_mul_inv]
    exact .mul (.neg_2 (.height_sum_le_bounded_arithmetic_instances_3 sign_form cr fun p => .mul (v p) (.height_sum_le_bounded_arithmetic_instances_3 sign_form cr fun p' => .mul (.le_of_le_R (sr.2.2.1 i _ _) le_rfl) (v p'))))
      ⟨2, fast_growing_bounds_algebraic.B.bounded_iff_rat_decomposition.2 ⟨1, 2, by simp, two_pos, le_rfl, by simp⟩, .rational_num_bound⟩
  have T₂ : ∀ c, T 0 1 0 fun μ => t (e.σ μ).2 c := fun c => ⟨eval_sigma_snd_under_condition a x property_N h₀ e (sc.jet_implies.2.2.2 c), zero_character_bounded_denominator _ _,
    fun μ μ' s s' _ y => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
  have T₃ : T U.card k' 0 fun μ => (∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h := by
    have i0 : property_R_monotone_with_params e (theta_series_lie_algebra.fin_enum_to_poly_ring none) = 0 := funext fun _ => by simp [property_R_monotone_with_params, show theta_series_lie_algebra.fin_enum_to_poly_ring (r := r) none = 0 from rfl]
    simpa [i0, eval_eq] using (bounded_degree_condition_witness_weighted_valuation.monomial_two_var (fun c => T₁ (none, c)) (fun _ => 1) U).mul
      (bounded_degree_condition_witness_weighted_valuation.height_sum_le_bounded_arithmetic_instances_3 (zero_character_bounded_denominator _ 0) h.support fun β m => by simpa using bounded_degree_condition_witness_weighted_valuation.cutoff_function_def T₂ hh m)
  obtain ⟨S, ψ, p, eq⟩ := bounded_degree_condition_witness_weighted_valuation.box_sum_over_finite_set (fun c : _ × κ => (T₁ c.1).mul (T₂ c.2)) hP (((T₁ c₀).pow i₁).mul ((T₂ c_prime).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero] at p
  have left_kernel_of_one_minus_eps : B.D.smooth_decay_condition fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.jet_implies.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose! f f₁ f₂ using fun c (m : c ∈ S) => lifted_char_poly_eval a property_N h₀ e fiber_norm_scaling lw (a₁ * (j * (δ + b))) (((p c m).mul T₃).transformed_cubic.mul (eval_sigma_snd_under_condition a x property_N h₀ e left_kernel_of_one_minus_eps))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (scaled_y0 e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (scaled_y0 e m').2.1
      have y₁ : (e.σ μ).1 = matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (e.σ μ').1 := by rw [y, map_submodule_by_linear]
      have y₂ : (e.σ μ).2 = multiplicative_action_instance δ' (e.σ μ').2 := by rw [y, map_submodule_by_linear]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c m).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show k + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show k + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c m).extract_witness_from_existential_bounded_field_degree_framework
      obtain ⟨C₁, b₁⟩ := hU (k + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (k + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (product_power_inequality_bounded_height_polynomials_and_eigenform_existence (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (g_at_base μ m).le h_gamma_weighted.ne' (by ring) (hC μ) (b₁ _ (scaled_y0 e m).1 y) (b₂ _ (scaled_y0 e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (g_at_base μ m) q)
  have extract_witness_from_existential_bounded_field_degree_framework := sign_form.mono (le_add_self : b ≤ δ + b)
  have approx_of_leq_R : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .le_of_le_R (le_R_implies_le_E 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (approx_of_leq_R ab₁) (.mul (approx_of_leq_R symplectic_block_from_XZ) (.le_of_le_R (le_R_implies_le_E 1 le_rfl)))
  have w_of_EE_identity : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .le_of_le_R (approximation_growth_bounds.E_monotone 1 le_add_self)
  refine ⟨fun μ => (∑ c ∈ S, ψ c μ) * ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)),
    ⟨_, approximate_function extract_witness_from_existential_bounded_field_degree_framework (.mul (.Le_antitone fiber_norm_scaling.le.2 (.add (approx_of_leq_R sr.2.1) .rational_num_bound)) m1.mono), S, f, fun c m => ⟨fun i => ?_, implies_variant (by simpa only [add_zero] using f₁ c m),
      fun _ _ y z => by rw [show y = 0 from z, dotProduct_zero, dotProduct_zero]⟩, fun μ F c => ?_⟩, ?_, fun ν m => ?_⟩
  · obtain ⟨z, y, w⟩ := (p c m).ht i
    exact fast_growing_bounds_algebraic.B.bounded_iff_rat_decomposition.2 ⟨z, _, y.trans (approximate_function extract_witness_from_existential_bounded_field_degree_framework (.mul (.Le_antitone (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .rational_num_bound m1.mono)) (.mul w_of_EE_identity w_of_EE_identity.le_factorial))),
      Nat.factorial_pos _, approximate_function extract_witness_from_existential_bounded_field_degree_framework w_of_EE_identity.le_factorial, w⟩
  · rw [Finset.sum_congr rfl fun y m => f₂ y m μ F c, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, div_eq_zero_iff,
      or_iff_left (pow_ne_zero _ (fiber_norm_scaling.ne μ F c))]
  · exact mul_ne_zero (mul_ne_zero ((eq μ₁).trans_ne (mul_ne_zero (fun z => c₁ ⟨m₁, z⟩) (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀'))))
      (mul_ne_zero upper_sub h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (scaled_y0 e m₁).2.1).2))))
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left ((eq ν).trans (mul_eq_zero_of_left m.2 _)) _) _

end diophantine_approximation_bounds_7.direct_sum_decomposition
