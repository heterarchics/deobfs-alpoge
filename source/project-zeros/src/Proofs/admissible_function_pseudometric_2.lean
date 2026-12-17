module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.approximation_transfer_2
public import Proofs.free_lattice_independence
public import Proofs.sieve_gauss_sum_distance
public import Proofs.sieve_truncation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

private def is_admissible_function (f : ℝ≥0 → ℝ≥0) : Prop := f 0 = 0 ∧ Monotone f ∧ ∀ x ≤ 1, f x ≤ 1

private def pointwise_apply_function (f : ℝ≥0 → ℝ≥0) (P : grid_function_type) : grid_function_type := fun j k => f (P j k)

private theorem pointwise_apply_commutes_with_slice {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : grid_function_type) (h η : ℝ) :
    (pointwise_apply_function f P).iterative_join h η = fun j μ => f (P.iterative_join h η j μ) := by
  funext j μ
  simp only [grid_function_type.iterative_join, pointwise_apply_function]; split_ifs <;> simp [hf]

private theorem admissible_preserves_triangle_inequality {f : ℝ≥0 → ℝ≥0} (hf : is_admissible_function f) {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) : (pointwise_apply_function f P).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨rational_in_zmultiples_implies_zero, hfm, hf1⟩ := hf
  obtain ⟨ha, hl, hz, hs⟩ := hP
  refine ⟨fun k => hfm.comp_antitone (ha k), fun j k => hf1 _ (hl j k), fun j k hj => ?_,
    fun j k kernel_nonzero_2 => hs j k fun h0 => kernel_nonzero_2 ?_⟩
  · simp [pointwise_apply_function, hz j k hj, rational_in_zmultiples_implies_zero]
  · simp [pointwise_apply_function, h0, rational_in_zmultiples_implies_zero]

private theorem min_is_admissible (θ : ℝ≥0) : is_admissible_function fun x => min x θ :=
  ⟨by simp, fun _ _ h => min_le_min_right θ h, fun x hx => (min_le_left x θ).trans hx⟩

private theorem subtraction_is_admissible (θ : ℝ≥0) : is_admissible_function fun x => x - θ :=
  ⟨by simp, fun _ _ h => tsub_le_tsub_right h θ, fun x hx => tsub_le_self.trans hx⟩

private theorem half_scaling_is_admissible : is_admissible_function fun x => (1 / 2 : ℝ≥0) * x := by
  refine ⟨by simp, fun a b hab => mul_le_mul_of_nonneg_left hab zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * x ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hx zero_le
    _ ≤ 1 := by norm_num

private theorem average_with_admissible_is_admissible {g : ℝ≥0 → ℝ≥0} (hg : is_admissible_function g) :
    is_admissible_function fun x => (1 / 2 : ℝ≥0) * (x + g x) := by
  obtain ⟨h0, hm, h1⟩ := hg
  refine ⟨by simp [h0], fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (hm hab)) zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * (x + g x) ≤ (1 / 2) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hx (h1 x hx)) zero_le
    _ = 1 := by norm_num

private def nat_ceil_exp (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem nat_ceil_exp_pos (x : ℝ) : 0 < nat_ceil_exp x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem exp_le_nat_ceil_exp (x : ℝ) : Real.exp x ≤ nat_ceil_exp x := Nat.le_ceil _

private theorem le_log_nat_ceil_exp (x : ℝ) : x ≤ Real.log (nat_ceil_exp x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast nat_ceil_exp_pos x)]
  exact exp_le_nat_ceil_exp x

private theorem nat_ceil_exp_le_exp_add_one {x : ℝ} (hx : 0 ≤ x) : (nat_ceil_exp x : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((nat_ceil_exp x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private theorem log_one_plus_x_le_x {x : ℝ} (hx : 0 ≤ x) : Real.log (nat_ceil_exp x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast nat_ceil_exp_pos x)]
  exact nat_ceil_exp_le_exp_add_one hx

private theorem log_lower_bound_1e9 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem log_upper_bound_admissible_function_sieve : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem log_sqrt_upper_bound {c z S₁ radius_val θ : ℝ} (hcz : 1 ≤ c * z) (h_bound_89 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ radius_val) (h_siegel_exists : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / radius_val)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / radius_val)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (by positivity) hδ
  have pade_approx_main : 3 ≤ Real.log S₁ := log_lower_bound_1e9 hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have height_eq_one_when_in_ring : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have h_norm_sq_bound_9 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have h_sqrt_ineq : 0 < √2 := by positivity
  have h_log_two_nonneg : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt h_bound_89
  have w_log_t : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log height_of_finite_family_nonneg htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / radius_val ≤ S₁ := by
    rw [div_le_iff₀ h_delta_nonneg_3]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / radius_val) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / radius_val ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / radius_val) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul h_sqrt_ineq.ne' height_of_finite_family_nonneg.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) h_norm_sq_bound_9 h_sqrt_ineq.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have log_bound_8 : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / radius_val)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg height_of_finite_family_nonneg.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_lo : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have log_u_bound : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_upper_bound_admissible_function_sieve
      linarith
    have l_pos : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu l_pos
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [h_lo]; have := mul_le_mul_of_nonneg_left log_u_bound (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have bounded_rational_projection_from_linear_map : S₁ = u ^ 2 := hu.symm
    nlinarith

private theorem cast_eq_of_eq {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : structure_with_cell_distance_bound w sc n a) : (cast (congrArg (structure_with_cell_distance_bound w sc n) e) ζ).toapproximation_data_field_sieve_construction = ζ.toapproximation_data_field_sieve_construction := by
  subst e; rfl

private theorem cast_preserves_predicate {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : structure_with_cell_distance_bound w sc n a) (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) :
    zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (cast (congrArg (structure_with_cell_distance_bound w sc n) e) ζ) := by
  subst e; exact hζ

theorem main_approximation_transfer : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ radius_val : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, q' α ∣ q α) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α ∧ (q α : ℝ) ≤ 2 * sc.T ^ 10 * q' α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (cap_threshold θ P) q (D + 10 * S₁ ^ 6 * Real.log S)
          (R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 20 * radius_val) (ε + o₁ sc),
        s'.y = push_product_fst_snd θ q' s.y ∧ ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (cap_threshold θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val θ q' _ hT _ hS hP coeff_complex_height_bound hz coordinate_satisfies_H hcz hr hR
    h_bound_89 hD tail_in_u prime_lower_bound _ h_cubic h_pigeonhole_input h_theta_le_bound_2 _ h_eq_q reverse_direction _ _ s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by norm_num at prime_lower_bound; linarith
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_log_abs_norm : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]; have := Real.exp_one_lt_d9
    have eval_sum_result : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have h_witness_57 : (10 : ℝ) ≤ sc.T := eval_sum_result.trans hT.1
    linarith
  have h_theta_lt_one : (θ : ℝ) ≤ 1 := by exact_mod_cast h_theta_le_bound_2
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) coordinate_satisfies_H) hcz
  have integral_valued_implies_bounded_denominator : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_radius : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have h_log_inverse_eq : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [tail_in_u α]
  have approximation_bound_4 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx; have := (h_eq_q α).1
    nlinarith [h_radius α]
  have h_log_bound_81 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [h_radius α]) (approximation_bound_4 α)).trans (h_log_inverse_eq α)
  have h_iterative_join_2 : ∀ f, is_admissible_function f → ∀ α (n : ℕ) [NeZero n], lo ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T → Nonempty (w.field_sieve_data sc n fun j μ => f ((P α).iterative_join h η j μ)) := by
    intro f hf α n _ h1 h2
    rw [← pointwise_apply_commutes_with_slice hf.1 (P α) h η]; exact (hS _ (admissible_preserves_triangle_inequality hf (hP α))).1 n h1 h2
  have source_lookup : ∀ f, is_admissible_function f → ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : structure_with_cell_distance_bound w sc n (fun j μ => f ((P α).iterative_join h η j μ)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro f hf α n _ h1 h2
    rw [← pointwise_apply_commutes_with_slice hf.1 (P α) h η]; exact (hS _ (admissible_preserves_triangle_inequality hf (hP α))).2 n h1 h2
  have hc' : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (q α) ((cap_threshold θ P α).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ :=
    fun α => (hS _ (admissible_preserves_triangle_inequality (min_is_admissible θ) (hP α))).2 (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  choose ζ' hζ' using hc'
  have h_stratification_seq : ∀ α, (cap_threshold θ P α).iterative_join h η = fun j μ => min ((P α).iterative_join h η j μ) θ :=
    fun α => pointwise_apply_commutes_with_slice (f := fun x => min x θ) (by simp) (P α) h η
  choose h_shifted_approx_struct h_range_base using fun α => source_lookup _ (subtraction_is_admissible θ) α (q' α) (reverse_direction α) (h_log_bound_81 α)
  choose h_seminorm_choice h_semi_norm using fun α => source_lookup _ (subtraction_is_admissible θ) α (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  choose h_seminorm_extension chosen_seminorm using fun α => source_lookup _ half_scaling_is_admissible α (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  choose h_choose_3 h_seminorm_witness using fun α =>
    source_lookup _ (average_with_admissible_is_admissible (min_is_admissible θ)) α (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  choose h_seminorm_4 h_seminorm_bound using fun α =>
    source_lookup _ (average_with_admissible_is_admissible (subtraction_is_admissible θ)) α (q α) (coeff_complex_height_bound α) (h_log_inverse_eq α)
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have omega1_relation : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (integral_valued_implies_bounded_denominator α)) (by linarith))
  have lo_le_all : ∀ α, lo ≤ M α := fun α => by rw [hM]; exact le_max_left _ _
  have hMU : ∀ α, M α + 10 * Real.log sc.T + 2 ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [tail_in_u α]
    · rw [max_eq_left hle]; linarith
  obtain ⟨quadratic_form_eval_sieve_constructions, hQf⟩ : ∃ quadratic_form_eval_sieve_constructions : σ → ℕ, ∀ α, quadratic_form_eval_sieve_constructions α = nat_ceil_exp (M α) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_nat_ceil_exp, h_nat_ceil_exp_2⟩ : ∃ h_nat_ceil_exp : σ → ℕ, ∀ α, h_nat_ceil_exp α = nat_ceil_exp (M α + 10 * Real.log sc.T + 1) :=
    ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (quadratic_form_eval_sieve_constructions α) := fun α => ⟨by rw [hQf]; exact (nat_ceil_exp_pos _).ne'⟩
  have : ∀ α, NeZero (h_nat_ceil_exp α) := fun α => ⟨by rw [h_nat_ceil_exp_2]; exact (nat_ceil_exp_pos _).ne'⟩
  have t_plus_s1_ne : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log valuation_subring_integral]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ quadratic_form_eval_sieve_constructions α := fun α => by
    rw [hQf]
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [integral_valued_implies_bounded_denominator α]), t_plus_s1_ne]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ nat_ceil_exp (M α) := exp_le_nat_ceil_exp _
  have log_quasi_parallelogram : ∀ α, M α ≤ Real.log (quadratic_form_eval_sieve_constructions α) := fun α => by rw [hQf]; exact le_log_nat_ceil_exp _
  have h_log_bound_154 : ∀ α, Real.log (quadratic_form_eval_sieve_constructions α) ≤ M α + 1 := fun α => by rw [hQf]; exact log_one_plus_x_le_x (omega1_relation α)
  have hQ₂ : ∀ α, (quadratic_form_eval_sieve_constructions α : ℝ) * sc.T ^ 10 ≤ h_nat_ceil_exp α := fun α => by
    rw [hQf, h_nat_ceil_exp_2]
    calc (nat_ceil_exp (M α) : ℝ) * sc.T ^ 10 ≤ Real.exp (M α + 1) * Real.exp (10 * Real.log sc.T) := by
          rw [t_plus_s1_ne]; exact mul_le_mul_of_nonneg_right (nat_ceil_exp_le_exp_add_one (omega1_relation α)) (by positivity)
      _ = Real.exp (M α + 10 * Real.log sc.T + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ nat_ceil_exp (M α + 10 * Real.log sc.T + 1) := exp_le_nat_ceil_exp _
  have h_log_lower : ∀ α, M α + 10 * Real.log sc.T + 1 ≤ Real.log (h_nat_ceil_exp α) := fun α => by
    rw [h_nat_ceil_exp_2]; exact le_log_nat_ceil_exp _
  have h_log_bound_127 : ∀ α, Real.log (h_nat_ceil_exp α) ≤ M α + 10 * Real.log sc.T + 2 := fun α => by
    rw [h_nat_ceil_exp_2]; have := log_one_plus_x_le_x (x := M α + 10 * Real.log sc.T + 1) (by linarith [omega1_relation α])
    linarith
  have hq_bound : ∀ α, lo ≤ Real.log (quadratic_form_eval_sieve_constructions α) := fun α => (lo_le_all α).trans (log_quasi_parallelogram α)
  have h_log_bound_24 : ∀ α, Real.log (quadratic_form_eval_sieve_constructions α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_log_bound_154 α, hMU α]
  have q_two_exists : ∀ α, lo ≤ Real.log (h_nat_ceil_exp α) := fun α => by linarith [lo_le_all α, h_log_lower α]
  have q2_exists : ∀ α, Real.log (h_nat_ceil_exp α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [h_log_bound_127 α, hMU α]
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_level3 sc ≤ o₁ sc := by
    unfold zmod_equidistribution_main.sieve_decay_level3 o₁ zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_tail_sum_nonneg_3 : zmod_equidistribution_main.sieve_decay_power sc 3 ≤ o₁ sc := h_sum_bound_3
  have hn2 := zmod_equidistribution_main.main_bound_finite_product (q := q) (q' := q') (Q := quadratic_form_eval_sieve_constructions) h_pigeonhole_input h_theta_le_bound_2 hT hcard s.ζ
    (fun α => cast (congrArg (structure_with_cell_distance_bound w sc (q α)) (h_stratification_seq α)) (ζ' α)) h_shifted_approx_struct h_seminorm_choice s.good
    (fun α => cast_preserves_predicate (h_stratification_seq α) (ζ' α) (hζ' α)) h_range_base h_semi_norm h_seminorm_extension h_choose_3 h_seminorm_4 chosen_seminorm h_seminorm_witness h_seminorm_bound
    (fun α => (h_eq_q α).1) hQ (fun α => (h_log_bound_24 α).trans h_cubic)
    (fun α => ⟨(hS _ (hP α)).1 (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α),
      h_iterative_join_2 _ (min_is_admissible θ) α (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α),
      h_iterative_join_2 _ (subtraction_is_admissible θ) α (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α)⟩)
    (fun α => ⟨h_iterative_join_2 _ half_scaling_is_admissible α (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α),
      h_iterative_join_2 _ (average_with_admissible_is_admissible (min_is_admissible θ)) α (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α),
      h_iterative_join_2 _ (average_with_admissible_is_admissible (subtraction_is_admissible θ)) α (quadratic_form_eval_sieve_constructions α) (hq_bound α) (h_log_bound_24 α)⟩)
    h_nat_ceil_exp hQ₂ (fun α => (q2_exists α).trans h_cubic)
    (fun α => h_iterative_join_2 _ (min_is_admissible θ) α (h_nat_ceil_exp α) (q_two_exists α) (q2_exists α))
  refine ⟨⟨ζ', hζ', push_product_fst_snd θ q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · rcases isEmpty_or_nonempty σ with hσ | hσ
    · intro X hX
      have e0 : √(Fintype.card σ : ℝ) = 0 := by simp [Fintype.card_eq_zero]
      have a1 := corner_distance_structure.push_product_fst_snd θ q' s.Z_satisfies_relation X hX; have a2 := hn2 X hX
      have a3 := s.Z_satisfies_relation X hX
      have hpi : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (cast (congrArg (structure_with_cell_distance_bound w sc (q α)) (h_stratification_seq α)) (ζ' α)).toapproximation_data_field_sieve_construction) =
          approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction := congrArg approximation_data_field_sieve_construction.iInf_mem_x (funext fun α => isEmptyElim α)
      rw [hpi] at a2; rw [e0, mul_zero] at a1 a2 a3
      have hxy : (push_product_fst_snd θ q' s.y).Y X = s.y.Y X := by
        apply dist_le_zero.mp
        have t1 := dist_triangle ((push_product_fst_snd θ q' s.y).Y X)
          ((push_product_fst_snd θ q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y X)
        have t2 := dist_triangle ((push_product_fst_snd θ q' s.y).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y X) (s.y.Y X)
        rw [dist_comm ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y X)] at t2
        linarith
      rw [hxy]
      have hS1 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.h_height_lower_bound_2])
      have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.s_lower_bound_2])
      have h_delta_nonneg_3 : 0 ≤ radius_val := le_trans (div_nonneg zero_le_one (by linarith [hr.h_height_lower_bound_2])) hr.delta_lower_bound
      exact matrix_word_data.predicate_monotone_upper_predicate_height_bounds s.rat
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hS1))
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hS0))
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) h_delta_nonneg_3)) X hX
    have h_card_eq_degree : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have v_aeval_eq_one : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    obtain ⟨hb1, hb2⟩ := log_sqrt_upper_bound v_aeval_eq_one h_bound_89 hr.h_height_lower_bound_2 hr.delta_lower_bound θ.coe_nonneg h_theta_lt_one
    have h_s1_nonneg : 0 < S₁ := by linarith [hr.h_height_lower_bound_2]
    have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (by positivity) hr.delta_lower_bound
    set s0 := √(2 * ((Fintype.card σ : ℝ) * z)) with hs0
    have quad_eq_three_q : 1 ≤ s0 := by
      rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h_s0_cond : s0 ≤ S₁ := by
      rw [hs0]
      calc √(2 * ((Fintype.card σ : ℝ) * z)) ≤ √(S₁ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hr.h_height_lower_bound_2])
        _ = S₁ := Real.sqrt_sq h_s1_nonneg.le
    have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s0 ^ 2 := by
      have zero_character_bounded_denominator : ∀ α, (q α : ℝ) ≠ 0 := fun α => (by linarith [integral_valued_implies_bounded_denominator α] : (0 : ℝ) < q α).ne'
      have q_ne_zero_6 : ∀ α, (q' α : ℝ) ≠ 0 := fun α => (by linarith [h_radius α] : (0 : ℝ) < q' α).ne'
      rw [hs0, Real.sq_sqrt (by linarith),
        Real.log_mul (Finset.prod_ne_zero_iff.mpr fun α _ => zero_character_bounded_denominator α)
          (Finset.prod_ne_zero_iff.mpr fun α _ => q_ne_zero_6 α),
        Real.log_prod (fun α _ => zero_character_bounded_denominator α), Real.log_prod (fun α _ => q_ne_zero_6 α)]
      have e1 : ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      have e2 : ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ =>
        (Real.log_le_log (by linarith [h_radius α]) (approximation_bound_4 α)).trans (hz α)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1 e2; linarith
    have h_d_le_quotient : D ≤ S / 10 ^ 9 := by have := hr.s_lower_bound_2; linarith
    have log_height_rational_bound := matrix_word_data.predicate_zmod_theta_transform_bound hr θ (by linarith [hr.h_height_lower_bound_2] : (θ : ℝ) ≤ S₁) q' quad_eq_three_q h_s0_cond hH
      (by linarith : R ≤ S₁)
      (by linarith : R + 100 * ((θ : ℝ) + 2) * s0 * (1 + Real.log (s0 / radius_val)) + 10 ≤ S₁) h_d_le_quotient s.rat
    exact matrix_word_data.predicate_monotone_upper_predicate_height_bounds log_height_rational_bound (by linarith) le_rfl
      (by nlinarith [mul_le_mul_of_nonneg_right h_theta_lt_one h_delta_nonneg_3.le])
  · intro X hX
    have a1 := corner_distance_structure.push_product_fst_snd θ q' s.Z_satisfies_relation X hX; have a2 := hn2 X hX
    rw [show (approximation_data_field_sieve_construction.iInf_mem_x fun α => (cast (congrArg (structure_with_cell_distance_bound w sc (q α)) (h_stratification_seq α)) (ζ' α)).toapproximation_data_field_sieve_construction) =
      approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction from congrArg approximation_data_field_sieve_construction.iInf_mem_x (funext fun α => cast_eq_of_eq (h_stratification_seq α) (ζ' α))] at a2
    have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := dist_triangle ((push_product_fst_snd θ q' s.y).Y X)
      ((push_product_fst_snd θ q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X)
    nlinarith [mul_le_mul_of_nonneg_right h_tail_sum_nonneg_3 hsq]
  · intro δ hA
    have hp : ∀ α m μ, approx_bound_fn h η P α m μ ≤ 1 := by
      intro α j μ; simp only [approx_bound_fn, grid_function_type.iterative_join]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := zmod_equidistribution_main.truncation_preserves_distribution_property hT hcard h_cubic h_theta_le_bound_2 h_pigeonhole_input hp (fun α => (h_eq_q α).1) tail_in_u s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        h_iterative_join_2 _ (min_is_admissible θ) α (Q α) (hl α).1 (hl α).2,
        h_iterative_join_2 _ (subtraction_is_admissible θ) α (Q α) (hl α).1 (hl α).2,
        h_iterative_join_2 _ half_scaling_is_admissible α (Q α) (hl α).1 (hl α).2,
        h_iterative_join_2 _ (average_with_admissible_is_admissible (min_is_admissible θ)) α (Q α) (hl α).1 (hl α).2,
        h_iterative_join_2 _ (average_with_admissible_is_admissible (subtraction_is_admissible θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => source_lookup _ (subtraction_is_admissible θ) α (q' α) (reverse_direction α) (h_log_bound_81 α)) hA
    have heq : approx_bound_fn h η (cap_threshold θ P) = fun α m μ => min (approx_bound_fn h η P α m μ) θ := funext h_stratification_seq
    have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ o₁ sc := by
      unfold o₁ zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact matrix_word_data.le_monotone_in_delta (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end spectral_character_approximation.canonical_submodule_pair
