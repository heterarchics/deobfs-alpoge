import Proofs.diophantine_size_bounds
import Proofs.growth_function_iterates
import Proofs.iterate_size_bound
import Proofs.size_tower_growth_bounds
import Proofs.degree_monotone_schwarz
import Proofs.algebraic_independent_ratios

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_3
open diophantine_approximation_height_bounds MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.distance_completeness
open bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds bounded_height_framework.transcendence_degree_height_bounds

namespace monomial_degree_dependence

theorem monomial_degree_bound_monomial_degree_dependence {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    main_estimates_and_descent g (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem one_has_property {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

theorem m_le_a_plus_two_squared {m : ℕ} (a : ℕ) (h : m ≤ 4) : m ≤ (a + 2) ^ 2 :=
  h.trans (by simpa using Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K}

theorem product_power_in (hF : closure_properties_transcendence_degree_height_bounds a G z) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : bounded_dependence_with_constant g z κ) (hφ : bounded_dependence_with_constant g z φ) (hh : bounded_dependence_with_constant g z h) (hj : bounded_dependence_with_constant g z j) (phi_bound : φ ≠ 0)
    (hj0 : j ≠ 0) : bounded_dependence_with_constant (G (2 * g + 1)) z ((κ / (φ * j)) ^ d * h ^ m) := by
  have h2 : g ≤ 2 * g + 1 := by omega
  refine hF.quot (2 * g + 1) (Fin 4) ![κ, φ, h, j] _ (m_le_a_plus_two_squared a (by simp)) (fun l => ?_) ?_
  · fin_cases l
    exacts [height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 h2 hκ, height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 h2 hφ,
      height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 h2 hh, height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      monomial_degree_bound_monomial_degree_dependence _ _ (by omega),
      monomial_degree_bound_monomial_degree_dependence _ _ (by omega), ?_, ?_⟩
    · simp [phi_bound, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

theorem closure_under_power_product_dependence (hF : closure_properties_transcendence_degree_height_bounds a G z) {g d : ℕ} (hd : 1 + d ≤ g) {x y : K} (hx : bounded_dependence_with_constant g z x)
    (hy : bounded_dependence_with_constant g z y) : bounded_dependence_with_constant (G g) z (x * y ^ d) := by
  refine hF.quot g (Fin 2) ![x, y] _ (m_le_a_plus_two_squared a (by simp)) (fun l => ?_)
    ⟨MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ d, 1, monomial_degree_bound_monomial_degree_dependence _ _ hd, one_has_property g, by simp, by simp⟩
  fin_cases l
  exacts [hx, hy]

theorem iterate_bound_on_threshold_time (g : ℕ) :
    (function_growth_bounds (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1) + 9] (2 * g + 1) ≤ size (step_three g) := by
  have h := size_growth_bounds.iterate_monotone_in_exponent_height_bounds_transfer (f := function_growth_bounds (g + 1)) (s := 10 ^ 5 * (g + 1 + 1) + 1)
    (fun b L hb => size_growth_bounds.size_add_bound hb) (99 ^ 2 * (2 * (g + 1) + 1) + 9) (size_growth_bounds.g_plus_two_le_size_g (2 * g + 1))
  refine le_trans (by omega) (h.trans (size_monotone_inductive_step_arithmetic ?_))
  unfold step_three
  nlinarith [Nat.zero_le g]

theorem wronskian_product_formula {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k} {q s : ℕ} (𝒜 : V.covering_data_divisor_valuation_covering_data q s)
    (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (u : Fin V.dim → V.K) :
    wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv u = (construct_pair_from_basis 𝒜 shift_deriv).determinant_ratio u := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  rw [← Matrix.det_transpose]
  rfl

end monomial_degree_dependence

open monomial_degree_dependence in
theorem ideal_sheaf_main_implication_exists : monomial_degree_dependence := by
  intro h_transpose_commute h_intro_68 subordinate_pair_2 h_val_bound_12 g k _ _ V q s 𝒜 shift_deriv K φ κ i Y W c h j h𝒜 hU homogeneous_poly_deriv_at_zero hK hφ hκ hYW hc hY hW h_coeff_vanishes
  classical
  have hbound := iterate_bound_on_threshold_time g
  have t1 : admissible_growth (g + 1) (function_growth_bounds (g + 1)) := by
    have := subordinate_pair_2 (g + 1) 1 one_pos
    rwa [Function.iterate_one] at this
  have term_goebxp := h_val_bound_12 g
  generalize 99 ^ 2 * (2 * (g + 1) + 1) = N at hbound term_goebxp
  have hqs := h𝒜.1
  have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hds : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hinj
  have product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis ℚ 𝒜.τ :=
    (h_intro_68 V.K V.dim 𝒜.τ).1 g ⟨𝒜.independent, by omega, s, by omega, 𝒜.t 0, fun l => h𝒜.2 0 l, 𝒜.unit_ratio_nonvanishing⟩
  have h_extra_23 : pair_transcendence_condition (g + 1) (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜) :=
    ⟨product_valuation_bound_relation_valuation_construction, show V.dim ≤ g + 1 by omega, show s + 1 ≤ g + 1 by omega⟩
  have spectrum_map_composition_2 : closure_properties_transcendence_degree_height_bounds (g + 1) (function_growth_bounds (g + 1)) 𝒜.τ := t1.field V.K V.dim 𝒜.τ product_valuation_bound_relation_valuation_construction (by omega)
  have phi_bound : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_nonneg_expression : κ ≠ 0 := nonzero_on_dense_open hU hκ.1
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := h_transpose_commute k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ shift_deriv K φ κ Y W c h j hU
    (𝒜.variable_inclusion_map_substitution_polynomial_construction i) homogeneous_poly_deriv_at_zero hK hκ.1 hYW hY hW
  refine ⟨⟨l₀, hl₀⟩, fun l hjl O h_nonvanish_2 => ?_⟩
  set x₀ := 2 * g + 1 with hx₀
  have wronskian_valuation_bounds_2 := t1.c_plus_8_le_C x₀
  let b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num
  have hbs : ∀ i', bounded_dependence_with_constant (function_growth_bounds (g + 1) x₀) 𝒜.τ (b i') := fun i' =>
    product_power_in spectrum_map_composition_2 (by omega) hκ.2 hφ (h_coeff_vanishes i').1 (h_coeff_vanishes l).2 phi_bound hjl
  have corollary_Q : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero h_nonneg_expression (mul_ne_zero phi_bound hjl))) (pow_ne_zero _ hi₀)
  have hLog : pair_valuation_witness_property (function_growth_bounds (g + 1) x₀) (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜) c.den (𝒜.t i) b :=
    ⟨degree_bound_from_schwarz_lemma_height_bounds h𝒜 (by omega) shift_deriv, dual_basis_property_schwarz_lemma_height_bounds 𝒜 shift_deriv homogeneous_poly_deriv_at_zero, by omega,
      fun l' => height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (h𝒜.2 i l'), hbs, ⟨i₀, corollary_Q⟩,
      fun O' h_comap_bound h_in_subring => hO l hjl O' h_comap_bound h_in_subring⟩
  obtain ⟨u, i', ⟨hu, -⟩, boolean_component_weight⟩ := term_goebxp _ _ _ _ _ _ _ _ h_extra_23 hLog O h_nonvanish_2
  refine ⟨u, i', ?_⟩
  have hu' : ∀ a, bounded_dependence_with_constant ((function_growth_bounds (g + 1))^[N + 1] x₀) 𝒜.τ (u a) := fun a => by
    have := hu a
    rwa [← Function.iterate_succ_apply] at this
  have left_kernel_of_one_minus_eps : bounded_dependence_with_constant ((function_growth_bounds (g + 1))^[N + 5] x₀) 𝒜.τ ((construct_pair_from_basis 𝒜 shift_deriv).determinant_ratio u) := by
    have := t1.pair_iterate_four_bound h_extra_23 (dual_basis_property_schwarz_lemma_height_bounds 𝒜 shift_deriv homogeneous_poly_deriv_at_zero) hu'
    rw [← Function.iterate_add_apply] at this
    exact height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 (t1.iterate_monotone_field_jacobian_criterion_main (by omega) le_rfl) this
  have hstart := t1.iterate_g_sum_bound (N + 5) x₀
  have main_hypothesis_chain_two_unconditional : bounded_dependence_with_constant ((function_growth_bounds (g + 1))^[N + 5] x₀) 𝒜.τ (b i') :=
    height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3
      (by simpa using t1.iterate_monotone_field_jacobian_criterion_main (i := 1) (j := N + 5) (by omega) (le_refl x₀)) (hbs i')
  have H_product_rule := closure_under_power_product_dependence spectrum_map_composition_2 (d := c.den) (by omega) main_hypothesis_chain_two_unconditional left_kernel_of_one_minus_eps
  have hΦ : ∀ {m : ℕ} {f : V.K}, m ≤ N + 9 → bounded_dependence_with_constant ((function_growth_bounds (g + 1))^[m] x₀) 𝒜.τ f →
      bounded_dependence_with_constant (size (step_three g)) 𝒜.τ f := fun hm hf =>
    height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 ((t1.iterate_monotone_field_jacobian_criterion_main hm le_rfl).trans hbound) hf
  rw [← wronskian_product_formula 𝒜 shift_deriv u] at left_kernel_of_one_minus_eps H_product_rule boolean_component_weight
  have reduction_coordinate_height_dichotomy : bounded_dependence_with_constant ((function_growth_bounds (g + 1))^[N + 6] x₀) 𝒜.τ (b i' * wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv u ^ c.den) :=
    height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 (t1.iterate_bound_apply_g le_rfl) H_product_rule
  exact ⟨fun a => hΦ (m := N + 1) (by omega) (hu' a), hΦ (m := N + 5) (by omega) left_kernel_of_one_minus_eps,
    hΦ (m := N + 6) (by omega) reduction_coordinate_height_dichotomy, boolean_component_weight⟩

end bounded_height_framework.diophantine_height_bounds_3
