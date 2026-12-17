module

public import Proofs.weight_function_core_map
public import Proofs.entropy_distance_bounds
public import Proofs.perm_group_action_commutes
public import Proofs.backward_recurrence
public import Proofs.cone_construction_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem is_unit_of {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (binomial_lower_triangular_matrix r s) := by
  have hU : (binomial_lower_triangular_matrix r s).IsUpperTriangular := by
    intro i l hli
    simp only [binomial_lower_triangular_matrix]
    rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hli), Nat.cast_zero, zero_mul]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU]
  simp [binomial_lower_triangular_matrix]

theorem elementary_map_preserves_property {m : ℕ} [NeZero m] (s : ZMod m) {Z : product_finite_type → Fin (r + 1) → ZMod m} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    uniform_random_variable fun o => binomial_power_matrix s (Z o) := by
  have hs : Function.Surjective (binomial_lower_triangular_matrix r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 (is_unit_of r s)
  exact one_point_weighted_sum_probabilistic_independence_bounds.comp (surjective_add_hom_is_measurable (Matrix.mulVecLin (binomial_lower_triangular_matrix r s)).toAddMonoidHom hs)


theorem nonzero_embedded_is_nonzero {m : ℕ} [NeZero m] {E : product_finite_type → Φ × Fin (r + 1) → ZMod m} (hE : uniform_random_variable E) (φ : Φ) :
    uniform_random_variable fun o (l : Fin (r + 1)) => E o (φ, l) := by
  let f : (Φ × Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (φ, l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun p => if p.1 = φ then z p.2 else 0, by
    funext l; simp [f]⟩
  exact hE.comp (surjective_add_hom_is_measurable f hf)

theorem reversed_slice_preserves_nonvanishing {m : ℕ} [NeZero m] {E : product_finite_type → Φ × Fin (r + 1) → ZMod m} (hE : uniform_random_variable E) (φ : Φ) :
    uniform_random_variable fun o (l : Fin (r + 1)) => E o (φ, Fin.rev l) := by
  let f : (Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (Fin.rev l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun l => z (Fin.rev l), by funext l; simp [f]⟩
  exact (nonzero_embedded_is_nonzero hE φ).comp (surjective_add_hom_is_measurable f hf)

theorem core_eval_with_scalar_shift (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : mono_data r)
    (Z : product_finite_type → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (u : ℤ) :
    (w.core P).core_morphism_map (cone_family_by_option_int (w.sys P h) n b Z (some u)) =
      w.cone_module_from_family P n b (fun i o => binomial_power_matrix (u : ZMod ((P : ℕ) ^ n)) (Z o) i) := by
  simp only [cone_family_by_option_int, cone_with_integer_shift, Cone.cone_module_from_family, main_construction_data_additive_combinatorics_sieve.cone_module_from_family, main_construction_data_additive_combinatorics_sieve.parallel_set, h, ↓reduceDIte]
  exact additive_combinatorics_sieve.core_linear_map (w.core P) _ _

theorem core_eval_no_shift_reversed (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : mono_data r)
    (Z : product_finite_type → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    (w.core P).core_morphism_map (cone_family_by_option_int (w.sys P h) n b Z none) = w.cone_module_from_family P n (b ∘ Fin.rev) (fun i o => Z o i) := by
  simp only [cone_family_by_option_int, cone_reversed_coefficients, Cone.cone_module_from_family, main_construction_data_additive_combinatorics_sieve.cone_module_from_family, main_construction_data_additive_combinatorics_sieve.parallel_set, h, ↓reduceDIte]
  exact additive_combinatorics_sieve.core_linear_map (w.core P) _ _

theorem core_map_lipschitz_bound (P : Nat.Primes) (n : ℕ) (v : option_int_type) (a : Φ → mono_data r)
    (ha : ∀ φ i, decreasing_truncated_sequence_prop n (a φ i)) {ϱ : ℝ} (h_kernel_cond : ∀ φ i m μ, (a φ i m μ : ℝ) ≤ ϱ)
    (E E' : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') {t : ℝ} (height_of_finite_family_nonneg : 0 ≤ t)
    (height_eq_one_when_in_ring : (r + 1) * t ≤ 1) (ht : ∀ α, probability_x (fun o => E o α ≠ E' o α) ≤ t) :
    dist ((w.core P).core_morphism_map (conditional_system_evaluation (w := w) P n a E v)) ((w.core P).core_morphism_map (conditional_system_evaluation (w := w) P n a E' v)) ≤
      Fintype.card Φ * (4 * ϱ * (r + 1) * sqrt_three_tau_power_plus_tau_h ((r + 1) * t) (n * Real.log P)) := by
  have hκ : ∀ s h, 0 ≤ sqrt_three_tau_power_plus_tau_h s h := fun _ _ => Real.sqrt_nonneg _
  have h_theta_restrict : ∀ φ : Φ, 0 ≤ 4 * ϱ * (r + 1) * sqrt_three_tau_power_plus_tau_h ((r + 1) * t) (n * Real.log P) := fun φ => by
    have : (0 : ℝ) ≤ ϱ := le_trans (by positivity) (h_kernel_cond φ 0 0 0)
    have := hκ ((r + 1) * t) (n * Real.log P)
    positivity
  rw [show (Fintype.card Φ : ℝ) * (4 * ϱ * (r + 1) * sqrt_three_tau_power_plus_tau_h ((r + 1) * t) (n * Real.log P)) =
      ∑ _φ : Φ, 4 * ϱ * (r + 1) * sqrt_three_tau_power_plus_tau_h ((r + 1) * t) (n * Real.log P) by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
  by_cases h : 7 ≤ (P : ℕ)
  swap
  · simp only [conditional_system_evaluation, h, ↓reduceDIte, dist_self]
    exact Finset.sum_nonneg fun φ _ => h_theta_restrict φ
  simp only [conditional_system_evaluation, h, ↓reduceDIte, additive_combinatorics_sieve.core_linear_map (w.core P)]
  refine (dist_weighted_avg_le_sum_dist _ _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
  have hpr : ∀ l : Fin (r + 1), probability_x (fun o => E o (φ, l) ≠ E' o (φ, l)) ≤ t := fun l => ht (φ, l)
  have cubic_diophantine_bound_for_helper_fn : ∀ (G : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (i : Fin (r + 1)),
      probability_x (fun o => G (fun l => E o (φ, l)) i ≠ G (fun l => E' o (φ, l)) i) ≤ (r + 1) * t := by
    intro G i
    refine le_trans (modular_update_probability.entropy_monotone_in_event (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E o (φ, l) ≠ E' o (φ, l)) fun o ho => ?_) ((outer_measure_subadditivity_finite_independence_outer_measure _ _).trans ?_)
    · by_contra kernel_nonzero_2
      exact ho (congrArg (fun z => G z i) (funext fun l => by
        by_contra hl
        exact kernel_nonzero_2 ⟨l, Finset.mem_univ l, hl⟩))
    · calc ∑ l ∈ (Finset.univ : Finset (Fin (r + 1))), probability_x (fun o => E o (φ, l) ≠ E' o (φ, l))
          ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (r + 1))), t := Finset.sum_le_sum fun l _ => hpr l
        _ = (r + 1) * t := by simp
  have t_ne_zero : 0 ≤ (r + 1) * t := by positivity
  cases v with
  | none =>
    rw [core_eval_no_shift_reversed P h, core_eval_no_shift_reversed P h]
    have := w.distance_bound_via_agreement P (a := a φ ∘ Fin.rev) (fun i => ha φ _) (ϱ := ϱ) (fun i m μ => h_kernel_cond φ _ m μ)
      (E := fun i o => E o (φ, i)) (E' := fun i o => E' o (φ, i)) (nonzero_embedded_is_nonzero hE φ) (nonzero_embedded_is_nonzero h_k_exists_2 φ) t_ne_zero height_eq_one_when_in_ring
      (fun i => cubic_diophantine_bound_for_helper_fn (fun z => z) i)
    simpa using this
  | some u =>
    rw [core_eval_with_scalar_shift P h, core_eval_with_scalar_shift P h]
    have := w.distance_bound_via_agreement P (a := a φ) (fun i => ha φ i) (ϱ := ϱ) (fun i m μ => h_kernel_cond φ i m μ)
      (E := fun i o => binomial_power_matrix (u : ZMod ((P : ℕ) ^ n)) (fun l => E o (φ, l)) i)
      (E' := fun i o => binomial_power_matrix (u : ZMod ((P : ℕ) ^ n)) (fun l => E' o (φ, l)) i)
      (elementary_map_preserves_property _ (nonzero_embedded_is_nonzero hE φ)) (elementary_map_preserves_property _ (nonzero_embedded_is_nonzero h_k_exists_2 φ)) t_ne_zero height_eq_one_when_in_ring
      (fun i => cubic_diophantine_bound_for_helper_fn (fun z => binomial_power_matrix (u : ZMod ((P : ℕ) ^ n)) z) i)
    simpa using this


theorem constant_bounded_by_power {T x c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) (hc : c ≤ 10 ^ 5) :
    c ≤ T ^ x := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le analytic_approx hx
  linarith

theorem scaled_power_inequality_core_map_bounds {T u v c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (huv : 1 / 1000 ≤ v - u) (hc : c ≤ 10 ^ 5) :
    c * T ^ u ≤ T ^ v := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := constant_bounded_by_power hT huv hc
  have h2 : T ^ v = T ^ (v - u) * T ^ u := by rw [← Real.rpow_add valuation_subring_integral]; ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg valuation_subring_integral.le _)

theorem sum_s_w_bounded {T a τ e s W : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (hs : s ≤ 2 * a * (a * (τ / T)))
    (hW : W ≤ a * T ^ (-10 : ℝ)) : s + W ≤ 3 * (T ^ 4)⁻¹ := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h4 : (T ^ 4)⁻¹ = T ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg valuation_subring_integral.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4]
  have hτ' : τ ≤ T ^ (-(84 : ℝ)) := by
    have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
      rw [div_le_iff₀ valuation_subring_integral, ← Real.rpow_add_one valuation_subring_integral.ne']
      convert he using 2
      norm_num
    have h2 := pow_le_pow_left₀ (div_nonneg he0.le valuation_subring_integral.le) h1 4
    rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul valuation_subring_integral.le,
      show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
    linarith
  have hs' : s ≤ 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by
    have e1 : 2 * a * (a * (τ / T)) = 2 * (a * a) * τ / T := by ring
    rw [e1] at hs
    have e2 : a * a = T ^ (2 / 1000 : ℝ) := by rw [ha, ← Real.rpow_add valuation_subring_integral]; norm_num
    rw [e2] at hs
    have eval_rename_sum_inr_eq_aeval_map : T ^ (2 / 1000 + (-(84 : ℝ)) - 1) = T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      rw [Real.rpow_sub valuation_subring_integral, Real.rpow_add valuation_subring_integral, Real.rpow_one]
    have : 2 * T ^ (2 / 1000 : ℝ) * τ / T ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      gcongr
    calc s ≤ 2 * T ^ (2 / 1000 : ℝ) * τ / T := hs
      _ ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := this
      _ = 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by rw [eval_rename_sum_inr_eq_aeval_map]; ring
  have hW' : W ≤ T ^ (1 / 1000 + (-(10 : ℝ))) := by
    rw [Real.rpow_add valuation_subring_integral, ← ha]; exact hW
  have choice_2_aI1_n1_le_k0_2T := scaled_power_inequality_core_map_bounds (c := 2) hT (u := 2 / 1000 + (-(84 : ℝ)) - 1) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have choice_a_n1_bound := scaled_power_inequality_core_map_bounds (c := 1) hT (u := 1 / 1000 + (-(10 : ℝ))) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have := Real.rpow_nonneg valuation_subring_integral.le (-(4 : ℝ))
  linarith

theorem le_inv_T_pow4 {T τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ T ^ (-(84 : ℝ)) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
    rw [div_le_iff₀ valuation_subring_integral, ← Real.rpow_add_one valuation_subring_integral.ne']
    convert he using 2
    norm_num
  have h2 := pow_le_pow_left₀ (div_nonneg he0.le valuation_subring_integral.le) h1 4
  rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul valuation_subring_integral.le,
    show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
  linarith

theorem double_scaled_tau_bounded {T a τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (g_nonzero_tau : 0 < τ) :
    2 * a * (2 * a * (τ / T)) ≤ T ^ (-(84 : ℝ)) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := le_inv_T_pow4 hT he he0 hτ
  have e1 : 2 * a * (2 * a * (τ / T)) = (4 * T ^ (2 / 1000 - 1 : ℝ)) * τ := by
    rw [ha, Real.rpow_sub valuation_subring_integral, Real.rpow_one, show (2 / 1000 : ℝ) = 1 / 1000 + 1 / 1000 by norm_num,
      Real.rpow_add valuation_subring_integral]
    field_simp
    ring
  have b := scaled_power_inequality_core_map_bounds (c := 4) hT (u := 2 / 1000 - 1) (v := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at b
  rw [e1]
  calc 4 * T ^ (2 / 1000 - 1 : ℝ) * τ ≤ 1 * T ^ (-(84 : ℝ)) := mul_le_mul b h1 g_nonzero_tau.le (by norm_num)
    _ = T ^ (-(84 : ℝ)) := one_mul _

theorem scalar_mul_preserves_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hd m μ) bot_le
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem sum_neg_half_power_bound {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have bounded_height_and_index_main_implication : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [bounded_height_and_index_main_implication]
  have choice_2_aI1_n1_le_k0_2T := scaled_power_inequality_core_map_bounds (c := 8) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

theorem opaque_function_bounded {T a t h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ)) (height_of_finite_family_nonneg : 0 ≤ t)
    (ht : t ≤ T ^ (-(84 : ℝ))) (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h) (hh : h ≤ a) : sqrt_three_tau_power_plus_tau_h t h ≤ 2 * T ^ (-(21 : ℝ)) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  unfold sqrt_three_tau_power_plus_tau_h
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * T ^ (-(21 : ℝ))) ^ 2 = 4 * T ^ (-(42 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  rw [hsq]
  have h1 : t ^ ((3 : ℝ) / 4) ≤ T ^ (-(63 : ℝ)) := by
    have := Real.rpow_le_rpow height_of_finite_family_nonneg ht (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul valuation_subring_integral.le] at this
    norm_num at this ⊢
    exact this
  have h2 : t * h ≤ T ^ (-(84 : ℝ)) * a := mul_le_mul ht hh height_bound_with_discriminant_height_and_lattice_definitions (Real.rpow_nonneg valuation_subring_integral.le _)
  have h3 : T ^ (-(84 : ℝ)) * a = T ^ (-(84 : ℝ) + 1 / 1000) := by rw [ha, ← Real.rpow_add valuation_subring_integral]
  have choice_2_aI1_n1_le_k0_2T := scaled_power_inequality_core_map_bounds (c := 3) hT (u := -(63 : ℝ)) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  have choice_a_n1_bound := scaled_power_inequality_core_map_bounds (c := 1) hT (u := -(84 : ℝ) + 1 / 1000) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  rw [h3] at h2
  have := Real.rpow_nonneg valuation_subring_integral.le (-(42 : ℝ))
  linarith

theorem sum_three_terms_bounded {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have bounded_height_and_index_main_implication : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [bounded_height_and_index_main_implication]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add valuation_subring_integral, Real.rpow_sub valuation_subring_integral, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le, mul_assoc, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have choice_2_aI1_n1_le_k0_2T := scaled_power_inequality_core_map_bounds (c := 12) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have choice_a_n1_bound := scaled_power_inequality_core_map_bounds (c := 36) hT (u := 2 / 1000 - 1) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have card_le_two_pow_T := scaled_power_inequality_core_map_bounds (c := 192) hT (u := 3 / 1000 - 21) (v := -(1 / 243)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

end spectral_character_approximation.Pair
