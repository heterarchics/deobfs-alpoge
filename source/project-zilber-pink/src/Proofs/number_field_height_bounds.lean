import Proofs.parametric_subspace_poly
import Proofs.height_theta_series_approximation
import Proofs.bounded_by_iterate

set_option autoImplicit false

noncomputable section
namespace number_field_height_bounds
open NumberField Module

def fractional_tail_sum (G : ℕ → ℕ) : schmidt_evertse_ferretti_toolkit.One.rank_function_type := fun n F _ _ =>
  ((G n * (3 * (G n).factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F)

theorem log_discriminant_nonneg_number_field_height_bounds_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

section
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

theorem degree_times_bound_le_height_bound (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * height_error_bound B F ≤
    ((B * (3 * B.factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have h0 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [div_le_iff₀ (by linarith), Real.exp_add, Real.exp_log d0] at h0
  have h1 := mul_le_mul_of_nonneg_right (h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) d0.le) (by linarith))) d0.le
  have h2 := mul_le_mul_of_nonneg_right f1 (log_discriminant_nonneg_number_field_height_bounds_2 F)
  have h3 : finrank ℚ F * normalized_log_discriminant_algebraic_number_theory_minkowski F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [height_error_bound, mul_left_comm, Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast
  linarith [log_discriminant_nonneg_number_field_height_bounds_2 F]

theorem growth_condition_implies_height_bound_number_field_height_bounds_2 {G : ℕ → ℕ} (h : uniform_filtration_lift_structure.determinant_height_bound_statement G) : schmidt_evertse_ferretti_toolkit.One.parametric_subspace_theorem_hypothesis G (fractional_tail_sum G) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 => (h n σ ν B β ρ h1 h2 F x v ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (degree_times_bound_le_height_bound _ F))

end

open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.N theta_series_lie_algebra theta_series_lie_algebra.height_bounds_and_theta_series_approximation

def tower_height (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  step_family G g * (multivariable_power_series_bounds.auxiliary_height_coefficient (matrix_quadratic_forms.aux_total_bound_g_M_R g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (step_family G g), G n * (3 * (G n).factorial)

open matrix_quadratic_forms in
theorem single_zero_zmod_telemetry_and_teichmuller_units_3 {G : ℕ → ℕ} (h : schmidt_evertse_ferretti_toolkit.One.parametric_subspace_theorem_hypothesis G (fractional_tail_sum G)) {g M : ℕ} (M0 : M ≠ 0) (hM : N_factorial_bound G g ∣ M)
    (k : vector_field_and_frame_conditions) [NumberField k] (z : theta_data_structure g M k) :
    Height.logHeight z.y / finrank ℚ k ≤ tower_height G g M * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + finrank ℚ k) := by
  have triangular_action_conditions : def_factorial_power_bound g ≠ 0 := by unfold def_factorial_power_bound; positivity
  have bilinear_trace_bound : 4 ∣ def_factorial_power_bound g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have p_adic_prime_nonzero := log_discriminant_nonneg_number_field_height_bounds_2 k
  have d1 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 finrank_pos
  have := combined_norm_upper_bound h symmetric_matrix_vanishing_condition_holds height_bounded_proportional_point_exists weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3
    (final_conclusion_matrix_quadratic_forms_2 symmetric_matrix_vanishing_condition_holds height_bounded_proportional_point_exists weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3) (even_iff_two_dvd.2 (dvd_trans (by norm_num) bilinear_trace_bound))
    ((matrix_set_nonempty g).period_lattice_property theta_quasi_periodicity_holds reduction_implies_equivalence_holds triangular_action_conditions) M0 hM
    ((matrix_set_nonempty g).divisibility_conclusion theta_quasi_periodicity_holds reduction_implies_equivalence_holds theta_nonvanishing_holds derivation_nilpotence_bounded_matrix_quadratic_forms tangent_approximation_property_holds (by positivity) M0 bilinear_trace_bound
      ((dvd_mul_right _ _).trans hM)) k (fun m => by unfold fractional_tail_sum; positivity) z
  rw [div_le_iff₀ (by linarith), mul_assoc, add_mul, normalized_log_discriminant_height_bounds_and_theta_series_approximation, div_mul_cancel₀ _ (by linarith), tower_height, Nat.cast_add, add_mul,
    Nat.cast_sum, Finset.sum_mul]
  refine this.trans (add_le_add ?_ le_rfl)
  rw [← step_family]
  push_cast
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

def height_bound_property_number_field_height_bounds_2 (g M C : ℕ) : Prop := ∀ τ ∈ symm_implies g, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (y : separating_model_data g M × separating_model_data g M → k),
  height_bounds_and_theta_series_approximation.epsilon_M M ∈ k → (∀ c, (y c : ℂ) = rational_theta_series M τ c.1 / rational_theta_series M τ c.2) → ht y ≤ C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + finrank ℚ k)

open matrix_quadratic_form_bounds.extended_scheme_height_properties bounded_height_framework.gaussian_theta_transformations Complex in
theorem height_bound_to_embedding_bound (h0 : quotient_ker_one_minus_sigma_mod_range) {g M C : ℕ} (hM : 0 < M) (h : ∀ (k : vector_field_and_frame_conditions) [NumberField k] (z : matrix_quadratic_forms.theta_data_structure g M k),
    Height.logHeight z.y / finrank ℚ k ≤ C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + finrank ℚ k)) : height_bound_property_number_field_height_bounds_2 g M (Fintype.card (separating_model_data g M) ^ 2 * C) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  intro τ hτ k _ Y hζ hY
  have p_adic_prime_nonzero : 0 ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation k := div_nonneg (log_discriminant_nonneg_number_field_height_bounds_2 k) (Nat.cast_nonneg _)
  rw [Nat.cast_mul, Nat.cast_pow]
  by_cases n0 : rational_theta_series M τ = 0
  · have : Y = 0 := _root_.funext fun c => Subtype.ext (by simp [hY, n0])
    rw [this, ht]
    simp only [Pi.zero_apply, Height.logHeight₁_zero, Finset.sum_const_zero, zero_div]
    positivity
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 n0
  have hc₀ : rational_theta_series M τ c₀ ≠ 0 := hc₀
  let y : separating_model_data g M → k := fun c => Y (c, c₀)
  choose n hn using fun i => symmetric_tau_power_decay (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← exp_mul_int]
    refine Eq.trans ?_ (exp_int_one 1)
    congr 1
    push_cast; field_simp
  have hb := h k ⟨τ, algebraMap k ℂ, fun c => y (prod_pow_units.symm c) / ζ ^ n (prod_pow_units.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ring_automorphism_lifting.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, rational_theta_series M τ c₀, hc₀, _root_.funext fun c => by
      obtain ⟨i, rfl⟩ := prod_pow_units.surjective c
      have h1 : algebraMap k ℂ (y i) = rational_theta_series M τ i / rational_theta_series M τ c₀ := hY (i, c₀)
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := complex_exp_ne_zero_torus_fourier_theta_series (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : shift_pair g M => y (prod_pow_units.symm c) / ζ ^ n (prod_pow_units.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (prod_pow_units (g := g) (M := M)).symm y]
    refine matrix_quadratic_forms.logHeight_eq_of_absVal_eq fun v c => ?_
    have boolean_component_weight : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, boolean_component_weight, one_pow, div_one]
    rfl
  have e : minimal_height_height_bounds_and_theta_series_approximation (rational_theta_series M τ) = Height.logHeight y / Module.finrank ℚ k := ((h0.1 _ _).1 _ ⟨k, inferInstance, y, _, hc₀,
    fun c => by simpa [hc₀] using (hY (c₀, c₀)).symm.trans (congrArg Subtype.val (congrFun c c₀)),
    fun i => by rw [show (y i : ℂ) = _ from hY (i, c₀), mul_div_cancel₀ _ hc₀],
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
  rw [mul_assoc]
  refine ((h0.1 _ _).2.2.2 k Y n0 hY).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e, ← he]
  exact hb

theorem height_bound_property_number_field_height_bounds_2.mono {g M C C' : ℕ} (h : height_bound_property_number_field_height_bounds_2 g M C) (l : C ≤ C') : height_bound_property_number_field_height_bounds_2 g M C' := fun τ hτ k _ y h1 h2 =>
  (h τ hτ k y h1 h2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l)
    (add_nonneg (div_nonneg (log_discriminant_nonneg_number_field_height_bounds_2 k) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

open approximation_growth_bounds approximation_growth_bounds.G in
theorem card_times_constant_le_explicit_bound {c R g M : ℕ} {G : ℕ → ℕ} (h : structure_equiv_lift c G) (hR : growth_param_conditions R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    Fintype.card (separating_model_data g M) ^ 2 * tower_height G g M ≤ E 7 R := by
  have h0 := le_E3 h hR hg hc
  have h1 : ∑ n ∈ Finset.range (step_family G g), G n * (3 * (G n).factorial) ≤ E 6 R := up (approximate_function (k := 4) hR (Le.height_sum_le_bounded_arithmetic_instances_3
    (Le.le_of_le_R (by rw [Finset.card_range]; exact up h0)) fun n hn => by
      have := h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)
      repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.rational_num_bound))
  have h2 : step_family G g * (multivariable_power_series_bounds.auxiliary_height_coefficient (matrix_quadratic_forms.aux_total_bound_g_M_R g M (4 * (g + 1).factorial)) + 1) ≤ E 6 R :=
    (Nat.le_add_right _ _).trans (and_le_E6 h hR hg hM hc).1
  have h3 := le_R_implies_le_E 6 hg
  have h4 := le_R_implies_le_E 6 hM
  refine approximate_function (k := 6) hR ?_
  rw [tower_height, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.rational_num_bound

open approximation_growth_bounds approximation_growth_bounds.G in
theorem height_bound_with_explicit_constant (h0 : quotient_ker_one_minus_sigma_mod_range) {R g M : ℕ} (hR : growth_param_conditions R) (hg : g ≤ R) (hM : 0 < M) (hR' : M ≤ R) (hd : N_factorial_bound iterated_growth_bounds.size g ∣ M) :
    height_bound_property_number_field_height_bounds_2 g M (E 7 R) :=
  (height_bound_to_embedding_bound h0 hM (single_zero_zmod_telemetry_and_teichmuller_units_3 (growth_condition_implies_height_bound_number_field_height_bounds_2 iterated_growth_bounds.size_satisfies_determinant_height_bound) hM.ne' hd)).mono (card_times_constant_le_explicit_bound bounded_by_iterate_99_nested_size hR hg hR' (constant_99_pow4_le_E1 hR))

end number_field_height_bounds
