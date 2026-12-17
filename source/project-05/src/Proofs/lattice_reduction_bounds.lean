import Proofs.bilinear_form_isomorphism_scaling
import Proofs.root_of_unity_sum_2

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem theta_function_polynomial_bound_matrix_quadratic_forms_3 : theta_function_polynomial_bound_matrix_quadratic_forms_2 := by
  intro g R Ω hR h a j
  have local_term_lattice_bound : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR.bot_lt
  obtain ⟨s, b⟩ := exp_sum_bound_multidim (t := 2 / R) (by positivity) a.1
  refine (tsum_of_norm_bounded (s.mul_left (R * Real.exp g)).hasSum fun l => ?_).trans ?_
  · change ‖j.elim 1 (shifted_polynomial_map a l) * term Ω a l‖ ≤ _
    have q := h fun i => l i + a.1 i
    have e : ∀ i, shifted_polynomial_map a l i = ((l i + a.1 i : ℝ) : ℂ) := fun i => by simp [shifted_polynomial_map]
    simp only [add_comm (a.1 _)]
    rw [norm_mul, term_norm_formula]
    obtain ⟨x, hx⟩ : ∃ x : Fin g → ℝ, ∀ i, l i + a.1 i = x i := ⟨_, fun _ => rfl⟩
    simp only [hx] at q e ⊢
    have n : 0 ≤ 1 / R * ∑ i, |x i| := by positivity
    have w : ‖j.elim 1 (shifted_polynomial_map a l)‖ ≤ R * Real.exp (1 / R * ∑ i, |x i|) := by
      cases j with
      | none => exact norm_one.trans_le (one_le_mul_of_one_le_of_one_le local_term_lattice_bound (Real.one_le_exp n))
      | some i =>
        rw [Option.elim_some, e, norm_real, Real.norm_eq_abs, ← inv_mul_le_iff₀ (by
          positivity), inv_eq_one_div]
        refine .trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        gcongr
        exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ i)
    have d : ∑ i, |x i| - g * (1 / 4) ≤ x ⬝ᵥ x := by
      simpa [dotProduct] using Finset.sum_le_sum (s := .univ) fun i _ =>
        show |x i| - 1 / 4 ≤ x i * x i by
        nlinarith [sq_nonneg (|x i| - 1 / 2), abs_mul_abs_self (x i)]
    have z : 0 ≤ 1 / R * (x ⬝ᵥ x) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have u : 1 / R * (g : ℝ) ≤ g :=
      mul_le_of_le_one_left g.cast_nonneg (div_le_one_of_le₀ local_term_lattice_bound (by positivity))
    refine (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, div_eq_mul_one_div 2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) R.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left d (by
      positivity : (0 : ℝ) ≤ 1 / R), g.cast_nonneg (α := ℝ),
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (z.trans q)]
  · rw [tsum_mul_left, pow_succ']
    rw [div_div_cancel₀ two_ne_zero, Fintype.card_fin] at b
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    rw [← Real.exp_one_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]) g) (by positivity) (by positivity)

theorem hermite_reduction_conditions.hermite_lattice_point_norm_bound (h : hermite_reduction_conditions Ω) {a : phase_space_pair (Fin g)}
    (ha : congruent_mod_lattice_matrix_quadratic_forms_3 2 a (scaled_lattice_vector_matrix_quadratic_forms_3 4 (1, 0))) :
    ‖gauss_sum_shifted Ω a‖ ≤ 12 ^ (2 * (g + 1).factorial * g) *
      Real.exp (-(Real.pi / (32 * (g + 1).factorial) * trace_imaginary Ω)) := by
  obtain ⟨k, hk⟩ := ha
  have := h.gen_set_at_j.product_term_growth_bound (option_elim_has_property none) a fun l => h.quadratic_form_lower_bound_matrix_quadratic_forms fun i => by
    have e := congrFun (congrArg Prod.fst hk) i
    simp only [scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.one_apply,
      Int.cast_one, Nat.cast_ofNat] at e
    rcases le_or_gt 0 (k.1 i + 2 * l i) with c | c
    · have : (0 : ℝ) ≤ k.1 i + 2 * l i := by exact_mod_cast c
      exact le_abs.2 (.inl (by linarith))
    · have : (k.1 i + 2 * l i : ℝ) + 1 ≤ 0 := by exact_mod_cast c
      exact le_abs.2 (.inr (by linarith))
  rw [← partial_theta_as, theta_none_identity h.symm, Fintype.card_fin] at this
  convert this using 4
  ring

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem lattice_function_norm_lower_bound (h : valid_kahler_potential Ω) {t : ℝ} (k : ∀ a,
    ‖gauss_sum_shifted Ω a‖ ≤ t) :
    1 ≤ t := by
  have e := theta_one_shift_formula h 0
  have z : int_to_complex_embedding_gaussian_sum_identities (0 : Fin g → ℤ) = 0 := funext fun i => by simp [int_to_complex_embedding_gaussian_sum_identities]
  simp only [oscillatory_integral, torus_map_zero, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, complex_exp_zero, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := unit_half_open_box 0) (f := fun x =>
    gauss_sum_shifted Ω (0, x))
    (by simp [fundamental_domain_volume_one_gaussian_sum_identities]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, fundamental_domain_volume_one_gaussian_sum_identities] using this

private theorem lattice_function_norm_bounded (h : valid_kahler_potential Ω) :
    ∃ t : ℝ, ∀ a, ‖gauss_sum_shifted Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := exists_K_from_positive_definite h.2
  simp only [← theta_none_identity h.1, partial_theta_as]
  exact ⟨_, fun a => k.product_term_growth_bound (option_elim_has_property none) a (m := 0) fun l => by
    simpa [imaginary_quadratic_form_matrix_quadratic_forms] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem lattice_reduction_preserves_norms (h : valid_kahler_potential Ω) :
    ∃ W, ReflTransGen matrix_reduction_step Ω W ∧ valid_kahler_potential W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    reduced_form_condition (W.map im) ∧ ∀ c, ∃ a, ‖gauss_sum_shifted W c‖ = ‖gauss_sum_shifted Ω a‖ := by
  obtain ⟨U, hU⟩ := exists_gl_reduction h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := matrix_reduction_step.rotate Ω _ u
  have n₁ := norm_preserved_under_unimodular_congruence h _ u
  have e : gl_transform U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [gl_transform, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map
    (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.symmetric_implies h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := matrix_reduction_step.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.symmetric_implies h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := norm_preserved_under_symmetric_integer_shift h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem image_decomposition_System (h : valid_kahler_potential Ω) : ∃ W, hermite_reduction_conditions W ∧ ReflTransGen matrix_reduction_step Ω W := by
  obtain ⟨t, ht⟩ := lattice_function_norm_bounded h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖gauss_sum_shifted Ω a‖ ^ 4 ≤ 2 ^ k :=
    fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := lattice_function_norm_lower_bound h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, positive_definite_lattice_reduction_holds, n⟩ := lattice_reduction_preserves_norms h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, positive_definite_lattice_reduction_holds⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((matrix_reduction_step.invert W i).symmetric_implies hW) fun c => by
      obtain ⟨a, ha⟩ := norm_relation_for_row_operation hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), diagonal_imaginary_positive hW i]
      have := hk b
      rw [show ‖gauss_sum_shifted (matrix_invert_step i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖gauss_sum_shifted Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (gauss_sum_shifted Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (matrix_reduction_step.invert W i)).trans s'⟩

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Matrix Complex

theorem factorial_growth_dominates_polynomial (g : ℕ) :
    4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (def_factorial_power_bound g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (def_factorial_power_bound g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [def_factorial_power_bound, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by
    positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have g_at_base : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem lattice_set_is_countable (g : ℕ) : reduction_set_properties_matrix_quadratic_forms_3 (def_factorial_power_bound g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | hermite_reduction_conditions Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = trace_imaginary Ω := by simp [trace, trace_imaginary]
  refine ⟨fun Ω h => h.symmetric_implies, fun Ω h => image_decomposition_System h, fun Ω h x => ?_, fun r =>
    ⟨_, set_property_bounded_compact g r, fun Ω h => h.1.symmetric_implies, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.existence_large_norm_shift le_rfl, ⟨1 / (2 * (def_factorial_power_bound g : ℝ) ^ g), _, _, _, ?_,
      factorial_growth_dominates_polynomial g, fun Ω h => ⟨fun a => ?_, scaled_lattice_vector_matrix_quadratic_forms_3 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.hermite_lattice_point_norm_bound ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z morphism_evaluation_at_points k => h.symmetric_matrix_is_zero le_rfl morphism_evaluation_at_points k⟩
  · have := h.gen_set_at_j x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [imaginary_quadratic_form_matrix_quadratic_forms, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold def_factorial_power_bound
    positivity
  · refine (h.approximation_lower_bound_exp le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold def_factorial_power_bound; positivity)]

theorem zmod_witt_cast_ring_homomorphism : reduction_map_structure :=
  ⟨def_factorial_power_bound, fun g => 4 * (g + 1).factorial, by
    unfold def_factorial_power_bound; fun_prop, by fun_prop, fun g =>
    ⟨by unfold def_factorial_power_bound; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by
      omega)) _, by positivity,
      _, lattice_set_is_countable g⟩⟩

end matrix_quadratic_forms
