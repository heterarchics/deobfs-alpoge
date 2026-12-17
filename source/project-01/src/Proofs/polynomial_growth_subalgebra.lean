import Mathlib
import Proofs.symmetric_matrix_foundation_2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

theorem poly_bound_inductive.mono {v : upper_triangle_function g} (ratio_le_sum_cross : v ∈ transcendence_flatness_framework g) {X X' : ℝ} (h : poly_bound_inductive v X) (hX : X ≤ X') : poly_bound_inductive v X' :=
  ⟨fun p => (h.1 p).trans hX, fun m => (h.2 m).trans (mul_le_mul_of_nonneg_right hX
    (by simpa using ratio_le_sum_cross.2.posSemidef.dotProduct_mulVec_nonneg m))⟩

def implies_polynomial_growth_symmetric_matrix_foundation (g : ℕ) : Subalgebra ℂ (upper_triangle_function g → ℂ) where
  carrier := {F | ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ v ∈ transcendence_flatness_framework g, ∀ X : ℝ, 1 ≤ X → poly_bound_inductive v X → ‖F v‖ ≤ C * X ^ n}
  mul_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C * C', n + n', mul_nonneg hC hC', fun v ratio_le_sum_cross X hX hs => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h v ratio_le_sum_cross X hX hs) (h' v ratio_le_sum_cross X hX hs) (norm_nonneg _) (by positivity)
  add_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C + C', n + n', add_nonneg hC hC', fun v ratio_le_sum_cross X hX hs => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h v ratio_le_sum_cross X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC))
      ((h' v ratio_le_sum_cross X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC'))
  algebraMap_mem' := fun c => ⟨‖c‖, 0, norm_nonneg _, fun v _ X _ _ => by simp⟩

theorem modular_growth_bound.implies_polynomial_growth_symmetric_matrix_foundation {F : upper_triangle_function g → ℂ} (h : modular_growth_bound F) : F ∈ implies_polynomial_growth_symmetric_matrix_foundation g := by
  obtain ⟨-, C, n, h⟩ := h
  exact ⟨|C|, n, abs_nonneg _, fun v ratio_le_sum_cross X hX hs =>
    (h v ratio_le_sum_cross X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

theorem det_norm_in_growth_subalgebra (γ : multiplicative_submultiplicative g) : (fun v : upper_triangle_function g => ((‖(den γ.1 (sym v)).det‖ : ℝ) : ℂ)) ∈ implies_polynomial_growth_symmetric_matrix_foundation g := by
  have hs : matrix_meromorphic_entries (implies_polynomial_growth_symmetric_matrix_foundation g) (sym (g := g)) := fun i j =>
    ⟨1, 1, zero_le_one, fun v _ X _ hs => by simpa [sym_apply_via_unordered_pair] using hs.1 _⟩
  obtain ⟨C, n, hC, h⟩ := matrix_meromorphic_entries.det (𝓜 := implies_polynomial_growth_symmetric_matrix_foundation g) (f := fun v => den γ.1 (sym v)) fun i j =>
    (implies_polynomial_growth_symmetric_matrix_foundation g).add_mem (((matrix_meromorphic_entries.const _).mul hs) i j) (constant_function_is_meromorphic _)
  exact ⟨C, n, hC, fun v ratio_le_sum_cross X hX hs => by simpa using h v ratio_le_sum_cross X hX hs⟩

theorem poly_times_exp_bounded (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ N * Real.exp (-(δ * t)) ≤ C := by
  refine ⟨N.factorial * Real.exp δ / δ ^ N, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) N
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have h2 := Real.exp_pos (δ * t)
  calc (1 + t) ^ N * (Real.exp (δ * t))⁻¹ * δ ^ N = δ ^ N * (1 + t) ^ N * (Real.exp (δ * t))⁻¹ := by ring
    _ ≤ Real.exp δ * Real.exp (δ * t) * N.factorial * (Real.exp (δ * t))⁻¹ := by gcongr
    _ = _ := by field_simp

theorem boundedness_decreases {c c' : ℝ} (h0 : 0 < c') (hc : c' ≤ c) {τ : valuation_ring_structure g} (h : hermite_reduction_conditions c τ) : hermite_reduction_conditions c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((h0.le.trans hc).trans (h.2.1 i)) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩

theorem weighted_function_bound (j_cusp_form_discriminant_decay : s_unit_equation_bound) (prove_group_action_analyticity : group_action_analytic_cocycle) (height_bound_4 : bounded_growth_and_height_bound) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (hM : 0 < M)
    (hc : 0 < c) (hB : Base g M c 𝒯) {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)} (hT : T ∈ 𝒯) (k : ℕ) {F : upper_triangle_function g → ℂ} (hF : modular_growth_bound F)
    (γ : multiplicative_submultiplicative g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ transcendence_flatness_framework g, hermite_reduction_conditions c (sym (extend_action γ v)) →
      ‖chi_extended M T (sym v) * F v‖ ≤ C * ‖rational_theta_series M (sym v)‖ ^ (k + 4 ^ g) := by
  obtain ⟨C1, h1⟩ := (height_bound_4 g).2 c hc
  obtain ⟨main_rank_bound, h2⟩ := (height_bound_4 g).1 γ⁻¹
  obtain ⟨ring_hom_commutes, n, valuation_bound_4, h3⟩ := (implies_polynomial_growth_symmetric_matrix_foundation g).mul_mem ((implies_polynomial_growth_symmetric_matrix_foundation g).pow_mem ((implies_polynomial_growth_symmetric_matrix_foundation g).add_mem (implies_polynomial_growth_symmetric_matrix_foundation g).one_mem (det_norm_in_growth_subalgebra γ)) k)
    hF.implies_polynomial_growth_symmetric_matrix_foundation
  obtain ⟨small_height_null_vector, δ, hδ, h4⟩ := hB.decay
  obtain ⟨pigeonhole_height_bound_height_comparison_framework, h5⟩ := poly_times_exp_bounded (6 * n) hδ
  obtain ⟨π, ζ, hζ, hπ, hs⟩ := hB.mono γ
  refine ⟨|small_height_null_vector| * (ring_hom_commutes * ((|main_rank_bound| + 1) * (|C1| + 1) ^ 6) ^ n) * |pigeonhole_height_bound_height_comparison_framework| / δ ^ (k + 4 ^ g), by positivity, fun v ratio_le_sum_cross hr => ?_⟩
  obtain ⟨hd, hv', -, hact⟩ := (j_cusp_form_discriminant_decay g).2.2.2 γ v ratio_le_sum_cross
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ := hs _ ratio_le_sum_cross
  rw [← ((prove_group_action_analyticity g v).2 γ hd).2.1] at pfaffian_as_determinant_of_submatrix
  set t := sum_of_diagonal_imaginary_parts (sym (extend_action γ v)) with ht
  have height_of_finite_family_nonneg : 0 ≤ t := Finset.sum_nonneg fun i _ => hc.le.trans (hr.2.1 i)
  have hX : 1 ≤ (|C1| + 1) * (1 + t) := one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  have term_one_x : poly_bound_inductive (extend_action γ v) ((|C1| + 1) * (1 + t)) := by
    have := h1 _ hr
    rw [sym_inv_x] at this
    exact this.mono hv' (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C1]) (by linarith))
  have total_scale := h2 _ hv' _ hX term_one_x
  rw [← hact, inv_mul_cancel, (j_cusp_form_discriminant_decay g).2.2.1 v ratio_le_sum_cross] at total_scale
  have power_p_minus_one_in_closure := h3 v ratio_le_sum_cross ((|main_rank_bound| + 1) * ((|C1| + 1) * (1 + t)) ^ 6)
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hX))
    (total_scale.mono ratio_le_sum_cross (mul_le_mul_of_nonneg_right (by linarith [le_abs_self main_rank_bound]) (by positivity)))
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have := congrArg norm (hζ i)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 this
  have h_unit_valuation_2 : ‖s‖ ^ 2 = ‖(den γ.1 (sym v)).det‖ := by
    have := congrArg norm hs1
    rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at this
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hN).1 this
  have four_vector_interleave : ‖s‖ ^ k * ‖F v‖ ≤ ring_hom_commutes * ((|main_rank_bound| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n) := by
    refine le_trans ?_ (power_p_minus_one_in_closure.trans_eq (by
      rw [pow_mul, mul_pow (|C1| + 1), ← mul_assoc (|main_rank_bound| + 1), mul_pow _ ((1 + t) ^ 6), ← mul_assoc]))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, norm_mul, norm_pow]
    gcongr
    rw [← h_unit_valuation_2, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg s]
  obtain ⟨⟨i, hi⟩, -, hχ⟩ := h4 _ hr
  have convexity_bound_2 : δ ≤ ‖s‖ * ‖rational_theta_series M (sym v)‖ := by
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [pfaffian_as_determinant_of_submatrix, norm_mul, norm_mul, hζ1, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _))
  have value_preservation_2 : ‖s‖ ^ 4 ^ g * ‖chi_extended M T (sym v)‖ ≤ |small_height_null_vector| * Real.exp (-(δ * t)) := by
    have := hχ _ (hπ T hT)
    rw [Finset.prod_map] at this
    simp only [Equiv.coe_toEmbedding, pfaffian_as_determinant_of_submatrix, norm_prod, norm_mul, hζ1, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const, hB.card T hT, norm_pow, one_pow] at this
    rw [chi_extended, norm_prod]
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), norm_mul]
  calc ‖chi_extended M T (sym v)‖ * ‖F v‖ * δ ^ (k + 4 ^ g)
      ≤ ‖chi_extended M T (sym v)‖ * ‖F v‖ * (‖s‖ * ‖rational_theta_series M (sym v)‖) ^ (k + 4 ^ g) := by gcongr
    _ = (‖s‖ ^ 4 ^ g * ‖chi_extended M T (sym v)‖) * (‖s‖ ^ k * ‖F v‖) * ‖rational_theta_series M (sym v)‖ ^ (k + 4 ^ g) := by
        rw [mul_pow, pow_add ‖s‖]; ring
    _ ≤ (|small_height_null_vector| * Real.exp (-(δ * t))) * (ring_hom_commutes * ((|main_rank_bound| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n)) *
          ‖rational_theta_series M (sym v)‖ ^ (k + 4 ^ g) := by gcongr
    _ = |small_height_null_vector| * (ring_hom_commutes * ((|main_rank_bound| + 1) * (|C1| + 1) ^ 6) ^ n) * ((1 + t) ^ (6 * n) * Real.exp (-(δ * t))) *
          ‖rational_theta_series M (sym v)‖ ^ (k + 4 ^ g) := by ring
    _ ≤ _ := by
        gcongr
        exact (h5 t height_of_finite_family_nonneg).trans (le_abs_self _)

theorem hypotheses_c_holds : hypotheses_c_implies_eigenvalue_scaling := by
  intro a2 j_cusp_form_discriminant_decay prove_group_action_analyticity height_bound_4 g M 𝒯 hL T hT k F hF analyticity_hyp_2
  obtain ⟨hstab, -, hfin, kernel_nonzero, -⟩ := a2 g M 𝒯 hL
  obtain ⟨hM, -, c, c', η, hc', hcc, -, h_main_bound_3, -, hB⟩ := hL
  have sym_index_var : ∀ τ ∈ symm_implies g, main_result_3_2 τ ∈ transcendence_flatness_framework g := fun τ h => by
    show sym _ ∈ symm_implies g
    rwa [(j_cusp_form_discriminant_decay g).1 τ h]
  have hinv : ∀ τ ∈ symm_implies g, ∀ τ' ∈ symm_implies g, ∀ s : ℂ, rational_theta_series M τ' = s • rational_theta_series M τ →
      chi_extended M T τ' * F (main_result_3_2 τ') = s ^ (k + 4 ^ g) * (chi_extended M T τ * F (main_result_3_2 τ)) := fun τ hτ τ' hτ' s hs => by
    have h1 : chi_extended M T τ' = s ^ 4 ^ g * chi_extended M T τ := by
      simp only [chi_extended, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hB.card T hT]
    by_cases h0 : chi_extended M T τ = 0
    · simp [h1, h0]
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, fun h => kernel_nonzero τ' hτ' (by rw [hs, h, zero_smul]), hs⟩
    have h2 : extend_action γ (main_result_3_2 τ) = main_result_3_2 (H_det_one γ.1 τ) := by rw [extend_action, (j_cusp_form_discriminant_decay g).1 τ hτ]
    have h3 := analyticity_hyp_2 γ hγ _ (sym_index_var τ hτ) s (by rwa [h2, (j_cusp_form_discriminant_decay g).1 _ hτ', (j_cusp_form_discriminant_decay g).1 τ hτ]) (by rwa [(j_cusp_form_discriminant_decay g).1 τ hτ])
    rw [h1, ← h2, h3]
    ring
  have h_eval_product : ∀ T' : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M), DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => chi_extended M T' (of τ))
      {τ | of τ ∈ symm_implies g} := fun T' => by
    classical
    unfold chi_extended
    induction T' using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hB.c_prime_is_valid a).fun_mul ih
  refine ⟨DifferentiableOn.fun_mul (h_eval_product T) fun τ hτ => ?_, hinv, ?_⟩
  · exact (DifferentiableAt.comp (f := fun τ : Fin g → Fin g → ℂ => main_result_3_2 (of τ)) τ
      (hF.1 _ (sym_index_var _ hτ)).differentiableAt (differentiableAt_pi.2 fun p => by
        show DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => τ p.1.1 p.1.2) τ
        fun_prop)).differentiableWithinAt
  choose C valuation_compat_3 hC using weighted_function_bound j_cusp_form_discriminant_decay prove_group_action_analyticity height_bound_4 hM hc' hB hT k hF
  have : Fintype (multiplicative_submultiplicative g ⧸ stab_u g M) := Fintype.ofFinite _
  refine ⟨∑ q : multiplicative_submultiplicative g ⧸ stab_u g M, C q.out, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := h_main_bound_3 τ hτ
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (stab_u g M) γ
  have ratio_le_sum_cross := sym_index_var τ hτ
  obtain ⟨hd, hv', -, hact⟩ := (j_cusp_form_discriminant_decay g).2.2.2 h.1⁻¹ _ ratio_le_sum_cross
  have h1 := hC (γ * h.1) _ hv' (by
    rw [← hact, mul_inv_cancel_right, ((prove_group_action_analyticity g _).2 γ ((j_cusp_form_discriminant_decay g).2.2.2 γ _ ratio_le_sum_cross).1).2.1, (j_cusp_form_discriminant_decay g).1 τ hτ]
    exact boundedness_decreases hc' hcc hγ)
  obtain ⟨s, hs0, hs⟩ := (hstab _).1 ((stab_u g M).inv_mem h.2) τ hτ
  have h2 : sym (extend_action h.1⁻¹ (main_result_3_2 τ)) = H_det_one (h.1⁻¹).1 τ := by rw [((prove_group_action_analyticity g _).2 _ hd).2.1, (j_cusp_form_discriminant_decay g).1 τ hτ]
  have h3 := hinv τ hτ _ hv' s (h2 ▸ hs)
  rw [sym_inv_x] at h3
  rw [h3, h2, hs, norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm,
    mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.2 hs0) _), ← hh] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun q : multiplicative_submultiplicative g ⧸ stab_u g M => C q.out) (fun q _ => valuation_compat_3 _) (Finset.mem_univ _))
    (by positivity))

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
