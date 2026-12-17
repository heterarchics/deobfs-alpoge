import Proofs.theta_covering_conditions
import Proofs.power_bound_classification
import Proofs.bounded_height_eigenform_2
import Proofs.power_chain_shimura
import Proofs.flat_poly_structure

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.Q.triangular_group_structure
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S automorphic_transfer_framework.theta_operator_algebra automorphic_transfer_framework.augmented_filter_structure MvPolynomial diophantine_approximation_bounds_7.direct_sum_decomposition
open theta_series_lie_algebra (co at_5 coefficient_sum_type)
open approximation_growth_bounds (E Le growth_param_conditions approximate_function le_R_implies_le_E)
open fast_growing_bounds_algebraic.B (bounded_at_level)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)

def bounded_approximation_property_bounded_approximation_lift : Prop := uniformly_for_all_pairs fun n D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ, 1 ≤ δ → ∀ μ₁ ∈ affine_set D μ₀, ∃ k ≤ E 2 (δ + b),
  ∃ (χ : κ → vec_2 n ℚ) (f : κ → automorphic_transfer_framework.period_domain_seminorm_axiom_bundle D μ₀ → ℂ), (∀ i, diophantine_approximation_bounds_7.rational_bounded_by (E 2 (δ + b)) (χ i) ∧ modular_form_structure D μ₀ Γ k (χ i) (f i)) ∧
    ∀ μ Y, matrix_factorization_of_submodule D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * Θ (e.σ μ) i

theorem bounded_approximation_from_copositivity (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (property_N : structural_axioms) (fiber_norm_scaling : m_def_14) : bounded_approximation_property_bounded_approximation_lift := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 sign_form ab₁ ab₂ symplectic_block_from_XZ sr fs sc lw δ delta_power_in_integral_ring μ₁ m₁
  obtain ⟨q, s, fiber_norm_scaling⟩ := fiber_norm_scaling n D μ₀ h₀ g r B 𝔲 e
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
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + 1 ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ ring_int_embedding).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + 1 ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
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
  have p := fun c : _ × κ => ((T₁ c.1).mul (T₂ c.2)).mul (((T₁ c₀).pow i₁).mul ((T₂ c_prime).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero, smul_zero] at p
  have left_kernel_of_one_minus_eps : B.D.smooth_decay_condition fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.jet_implies.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose f f₁ f₂ using fun c => lifted_char_poly_eval a property_N h₀ e fiber_norm_scaling lw (a₁ * (j * (δ + b))) (((p c).mul T₃).transformed_cubic.mul (eval_sigma_snd_under_condition a x property_N h₀ e left_kernel_of_one_minus_eps))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (scaled_y0 e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (scaled_y0 e m').2.1
      have y₁ : (e.σ μ).1 = matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (e.σ μ').1 := by rw [y, map_submodule_by_linear]
      have y₂ : (e.σ μ).2 = multiplicative_action_instance δ' (e.σ μ').2 := by rw [y, map_submodule_by_linear]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show 1 + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show 1 + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c).extract_witness_from_existential_bounded_field_degree_framework
      obtain ⟨C₁, b₁⟩ := hU (1 + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (1 + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (product_power_inequality_bounded_height_polynomials_and_eigenform_existence (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (g_at_base μ m).le h_gamma_weighted.ne' (by ring) (hC μ) (b₁ _ (scaled_y0 e m).1 y) (b₂ _ (scaled_y0 e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (g_at_base μ m) q)
  have extract_witness_from_existential_bounded_field_degree_framework := sign_form.mono (le_add_self : b ≤ δ + b)
  have approx_of_leq_R : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .le_of_le_R (le_R_implies_le_E 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (approx_of_leq_R ab₁) (.mul (approx_of_leq_R symplectic_block_from_XZ) (.le_of_le_R (le_R_implies_le_E 1 le_rfl)))
  have w_of_EE_identity : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .le_of_le_R (approximation_growth_bounds.E_monotone 1 le_add_self)
  refine ⟨_, approximate_function extract_witness_from_existential_bounded_field_degree_framework (.mul (.Le_antitone fiber_norm_scaling.le.2 (.add (approx_of_leq_R sr.2.1) .rational_num_bound)) m1.mono), _, f,
    fun c => ⟨fun i => ?_, by simpa only [add_zero] using f₁ c⟩, fun μ Y c => ⟨co M (e.σ μ).1 c₀ ^ i₁ * t (e.σ μ).2 c_prime ^ i₂ *
      ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)) /
        e2_matrix_product s (of Y) ^ (a₁ * (j * (δ + b))), ?_, fun i => (f₂ i μ Y c).trans (by rw [slice_by_index]; ring)⟩⟩
  · obtain ⟨z, y, w⟩ := (p c).ht i
    exact fast_growing_bounds_algebraic.B.bounded_iff_rat_decomposition.2 ⟨z, _, y.trans (approximate_function extract_witness_from_existential_bounded_field_degree_framework (.mul (.Le_antitone (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .rational_num_bound m1.mono)) (.mul w_of_EE_identity w_of_EE_identity.le_factorial))),
      Nat.factorial_pos _, approximate_function extract_witness_from_existential_bounded_field_degree_framework w_of_EE_identity.le_factorial, w⟩
  · rintro rfl
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀')) (mul_ne_zero upper_sub h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (scaled_y0 e m₁).2.1).2)))))
      (pow_ne_zero _ (fiber_norm_scaling.ne _ Y c))

theorem proportional_entries_from (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (property_N : structural_axioms) (fiber_norm_scaling : m_def_14) (matrix_map_subtype : matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.covering_condition_graded_module_integrality) (fst : def_approximation_existence_bounded_height_polynomials_and_eigenform_existence) (sr : def_growth_condition) (F : ℕ → ℕ) (S : zeta_measure_structure) (G : fast_growing_bounds_algebraic.fast_growing_structure F)
    (nm : fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S) : cross_domain_galois_bound (fast_growing_bounds_algebraic.iterate_99 F) S := by
  intro n D μ₀ p g r B 𝔲 e R M Γ property_embedding_monotone_in_R lv right_mul_end gp μ₁ m₁
  have h_block_diag_support : 65536 ≤ R := property_embedding_monotone_in_R.2.2.1.1.1
  have ad_J_is_idempotent_cubed := diophantine_height_bound.scaled_cardinality lv
  obtain ⟨-, ⟨k, kl, bs⟩, -⟩ := nm.nm B.D M R property_embedding_monotone_in_R.2.2.1.1 ⟨lv.1, ad_J_is_idempotent_cubed, right_mul_end⟩
  have r1 := (F_strictly_exceeds_identity G R).le
  have r2 := approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 (F R)
  obtain ⟨a₁, al, fs⟩ := fst g M r (F R) lv ⟨(approximation_growth_bounds.E_monotone 95 right_mul_end).trans (iterate_bound_step_diophantine_approximation_bounds_8 G (m := 0) h_block_diag_support le_rfl), property_embedding_monotone_in_R.2.1.trans r1⟩
  have minimum_exponential_sum_implies_zero_derivative : E 3 R ≤ E 1 (F R) := (iterate_bound_step_diophantine_approximation_bounds_8 G (m := 0) h_block_diag_support le_rfl).trans r2
  have shift_two : E 1 (F R) ≤ F^[2] R := iterate_bound_step_diophantine_approximation_bounds_8 G (m := 1) (h_block_diag_support.trans r1) le_rfl
  generalize E 1 (F R) = b at r2 al fs minimum_exponential_sum_implies_zero_derivative shift_two
  have sign_form : 65536 ≤ b := h_block_diag_support.trans (r1.trans r2)
  have l : E 2 (1 + b) ≤ fast_growing_bounds_algebraic.iterate_99 F R := (iterate_bound_step_diophantine_approximation_bounds_8 G (m := 3) (le_add_left sign_form) ((show 1 + b ≤ F b by have := F_strictly_exceeds_identity G b; omega).trans
    (iterate_F_succ_bound G shift_two))).trans (iterate_F_monotone_diophantine_approximation_bounds_8 G (by norm_num) R)
  obtain ⟨j, j_invariant_like, χ, f, u, v⟩ := bounded_approximation_from_copositivity a x property_N fiber_norm_scaling n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ sign_form al (by omega) (kl.trans r2)
    ((sr n D μ₀ p g r B 𝔲 e R property_embedding_monotone_in_R).mono minimum_exponential_sum_implies_zero_derivative) fs (approximation_and_span_properties.main_result (b := b) x matrix_map_subtype lv.1 ad_J_is_idempotent_cubed (by omega) bs) (fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩)
    1 le_rfl μ₁ m₁
  exact ⟨j, j_invariant_like.trans l, χ, f, fun i => ⟨fun c => ⟨((u i).1 c).1.trans l, ((u i).1 c).2.trans l⟩, (u i).2⟩, v⟩
end diophantine_approximation_bounds_7.Q.triangular_group_structure
