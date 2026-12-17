module
public import Proofs.interpolation_swap_structure
public import Proofs.field_sieve_constructions
public import Proofs.field_theta_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.field_basis_repr_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem basis_repr_rounding_identity {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : vec_mod_q D q) (i : D) : b.repr (lift_vec_to_O b x) i = ((x i).val : ℤ) := by
  rw [lift_vec_to_O, b.repr_sum_self]

theorem repr_scaled_element_bound (w : main_construction_data_additive_combinatorics_sieve L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
    (hu : NumberField.house (u : L) ≤ H) (x : vec_mod_q w.D q) (i : w.D) :
    (|((w.basis_poly_term 1).repr (u * lift_vec_to_O (w.basis_poly_term 1) x) i : ℝ)|) ≤ w.supported_by_K_only ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.entropy_admissible.house
  have hc0 : 0 < w.supported_by_K_only := by
    have h1 := (hHL 1 1).2
    have house_one_le_one_house_function_and_theta_polynomials : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
      simpa using NumberField.house_intCast (K := L) 1
    rw [house_one_le_one_house_function_and_theta_polynomials] at h1
    have hS : (0 : ℝ) ≤ ∑ j, (|((w.basis_poly_term 1).repr 1 j : ℝ)|) := Finset.sum_nonneg fun j _ => abs_nonneg _
    by_contra hn
    push_neg at hn
    nlinarith
  set y : 𝓞 L := lift_vec_to_O (w.basis_poly_term 1) x with hy
  have hy1 : NumberField.house ((y : 𝓞 L) : L) ≤ w.supported_by_K_only * (Fintype.card w.D * q) := by
    refine (hHL 1 y).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hle : ∀ j ∈ (Finset.univ : Finset w.D), (|((w.basis_poly_term 1).repr y j : ℝ)|) ≤ q := by
      intro j _
      rw [hy, basis_repr_rounding_identity]
      have boolean_component_weight : (x j).val ≤ q := (ZMod.val_lt (x j)).le
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast boolean_component_weight
    calc ∑ j, (|((w.basis_poly_term 1).repr y j : ℝ)|) ≤ ∑ _j : w.D, (q : ℝ) := Finset.sum_le_sum hle
      _ = Fintype.card w.D * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((u * y : 𝓞 L)) : L) = (u : L) * (y : L) := by push_cast; rfl
  have h_alg_indep_apply : 0 ≤ NumberField.house ((y : 𝓞 L) : L) := NumberField.house_nonneg _
  have hu0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
  calc (|((w.basis_poly_term 1).repr (u * y) i : ℝ)|) ≤ w.supported_by_K_only * NumberField.house (((u * y : 𝓞 L)) : L) := (hHL 1 (u * y)).1 i
    _ ≤ w.supported_by_K_only * (NumberField.house (u : L) * NumberField.house ((y : 𝓞 L) : L)) := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc0.le
    _ ≤ w.supported_by_K_only * (H * (w.supported_by_K_only * (Fintype.card w.D * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hy1 h_alg_indep_apply (hu0.trans hu)) hc0.le
    _ = w.supported_by_K_only ^ 2 * Fintype.card w.D * H * q := by ring

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
  {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (tangent_cone_condition : swap_structure I sigma_or_identity)

theorem measure_nonvanishing_bound (v : tangent_cone_condition.C) :
    probability_x (fun o => w.twisted_module_map 1 (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v) o ≠ w.twisted_module_map 1 (X x) o + tangent_cone_condition.D.ul v * w.twisted_module_map 1 (X y) o) ≤ sc.τ / 4 := by
  obtain ⟨-, -, hDX, -, -, h_d_le_pow, -, -⟩ := tangent_cone_condition.hD
  rw [← hDX, ← h_d_le_pow]
  have hc := tangent_cone_condition.D.c_ge_1000
  have hR := tangent_cone_condition.D.beta_T_bounds
  have hu := tangent_cone_condition.D.house_bound_by_infinite_places_place_valuation_product_bounds v
  set u : 𝓞 L := tangent_cone_condition.D.ul v with hu_def
  have hT := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (ne_pair_subtype x y ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := tangent_cone_condition.D.theta_automorphic_forms.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have weight_sq_le_t : w.supported_by_K_only ^ 2 ≤ sc.T := by
    rcases le_total |w.supported_by_K_only| 1 with h | h
    · have : w.supported_by_K_only ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc w.supported_by_K_only ^ 2 = |w.supported_by_K_only| ^ 2 := (sq_abs _).symm
        _ ≤ |w.supported_by_K_only| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = w.supported_by_K_only ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ sc.T := supported_by_k_3
  set q : ℕ := reindexed_Q y with hq
  set r : ℝ := w.supported_by_K_only ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, basis_repr_max_nat_abs (w.basis_poly_term 1) (u * w.twisted_module_map 1 (tangent_cone_condition.D.theta_automorphic_forms.U (.inr ())) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold basis_repr_max_nat_abs
    refine Finset.sup_le fun i _ => ?_
    have h := repr_scaled_element_bound w u hu (tangent_cone_condition.D.theta_automorphic_forms.U (.inr ()) o) i
    have h' : (((w.basis_poly_term 1).repr (u * w.twisted_module_map 1 (tangent_cone_condition.D.theta_automorphic_forms.U (.inr ())) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : uniform_random_variable (shifted_pair tangent_cone_condition.D.theta_automorphic_forms.X fun o => (tangent_cone_condition.D.theta_automorphic_forms.T₀ o, tangent_cone_condition.D.theta_automorphic_forms.T₁ o)) := tangent_cone_condition.D.theta_automorphic_forms.unit_interval_measure
  have hi : Indep tangent_cone_condition.D.theta_automorphic_forms.X fun o => u * w.twisted_module_map 1 (tangent_cone_condition.D.theta_automorphic_forms.U (.inr ())) o := by
    refine modular_update_probability.indep_of_measurable_left h.indep_2 fun o o' h_support_finite_8 => ?_
    have h1 : tangent_cone_condition.D.theta_automorphic_forms.T₁ o = tangent_cone_condition.D.theta_automorphic_forms.T₁ o' := congrArg Prod.snd h_support_finite_8
    have h2 := tangent_cone_condition.D.theta_automorphic_forms.measurable_on_inr () o o' h1
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h2]
  have log_bound_8 := lift_carry_failure_bound (w.basis_poly_term 1) h.fst_2 hi hB
  refine le_trans (le_of_eq ?_) (log_bound_8.trans ?_)
  · rfl
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.supported_by_K_only ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) analytic_approx
      _ = sc.T ^ 65 * q := by ring
  have pow_succ_rewrite : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ analytic_approx) integral_valued_implies_bounded_denominator
  have hnum : (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := by
    calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) := by
          gcongr
          linarith
      _ = 2 * sc.T ^ 66 * q := by ring
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have h_bound_122 : sc.T ^ c ≤ g.β := hR.1.2.2.2.1
  have h_tau_fixed_2 : g.β⁻¹ ≤ sc.τ := hR.1.1.2
  have beta_in_t : sc.T ^ 1000 ≤ g.β := (pow_le_pow_right₀ analytic_approx hc).trans h_bound_122
  have z_sub_x_ne_zero : 8 * sc.T ^ 66 ≤ g.β ^ 2 := by
    have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans beta_in_t
    have h_eight_le_t_pow_934 : (8 : ℝ) ≤ sc.T ^ 934 := by
      calc (8 : ℝ) ≤ sc.T := by linarith
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 934 := pow_le_pow_right₀ analytic_approx (by norm_num)
    calc 8 * sc.T ^ 66 ≤ sc.T ^ 934 * sc.T ^ 66 := by gcongr
      _ = sc.T ^ 1000 := by ring
      _ ≤ g.β := beta_in_t
      _ = g.β * 1 := (mul_one _).symm
      _ ≤ g.β * g.β := by gcongr
      _ = g.β ^ 2 := (_root_.sq _).symm
  have hΓ : g.β ^ 3 ≤ (K.Γ : ℝ) := by
    have h_is_open_t : 1 ≤ r_val := by linarith [K.h_lower_bound_25]
    calc g.β ^ 3 = (g.β * 1) ^ 3 := by ring
      _ ≤ (g.β * r_val) ^ 3 := by gcongr
      _ ≤ K.Γ := K.cubic_bound_8
  have h_ratio_in_oval : (q : ℝ) * K.Γ ≤ reindexed_Q x := I.ratio
  have hQx : (0 : ℝ) < reindexed_Q x := by
    have : 0 < reindexed_Q x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * sc.T ^ 66 * q := hnum
    _ ≤ q * g.β ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left z_sub_x_ne_zero zero_character_bounded_denominator
        linarith
    _ = g.β⁻¹ / 4 * (q * g.β ^ 3) := by
        field_simp
    _ ≤ sc.τ / 4 * (q * K.Γ) := by
        have g_nonzero_tau : 0 ≤ sc.τ / 4 := by linarith [sc.tau_positive_2]
        exact mul_le_mul (div_le_div_of_nonneg_right h_tau_fixed_2 (by norm_num)) (mul_le_mul_of_nonneg_left hΓ zero_character_bounded_denominator)
          (by positivity) g_nonzero_tau
    _ ≤ sc.τ / 4 * reindexed_Q x := by
        have g_nonzero_tau : 0 ≤ sc.τ / 4 := by linarith [sc.tau_positive_2]
        exact mul_le_mul_of_nonneg_left h_ratio_in_oval g_nonzero_tau

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.field_basis_repr_bounds
