module
public import Proofs.field_sieve_approximation_2
public import Proofs.field_ext_decoding_bound
public import Proofs.truncated_sequence_regularity
public import Proofs.projection_module_properties
public import Proofs.valuation_represents_properties
public import Proofs.component_swap_doubling
public import Proofs.weight_function_transfer

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem amplification_step (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G Θ B e : ℝ} {n h q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {β : L ≃ₐ[ℚ] L}
    (hreg : w.ultrafilter_growth_data ω S G) (hh : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (log_sum_height_bound : Θ ≤ S)
    (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h)) (h_good_regime : w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Fin (2 ^ h) => q)
    (h_param_constraints_6 : w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => q₁) {a : Nat.Primes → ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, decreasing_truncated_sequence_prop n (a P)) (a_bounded_by_theta : ∀ P ∈ ω.S, ∀ m μ, (a P m μ : ℝ) ≤ Θ)
    (hB : B + h * S ^ 46 ≤ G) (he : (2 : ℝ) ^ h * (e + 3 * h / S) ≤ 1)
    (has_fderiv_series : w.compatibility_condition_extension_data_boundedness ω S n (fun P (_ : Unit) => a P) β (fun _ => q₁) B e) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun P (α : Fin (2 ^ h)) m μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - α))) β
      (fun _ => q) ((2 : ℝ) ^ h / Θ * (B + h * S ^ 46)) ((2 : ℝ) ^ h / Θ * (e + 3 * h / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have hω : w.monotone_predicate_le ω := hreg.2.1
  have h_iter_le : 2 * (2 : ℝ) ^ h ≤ S := by
    set u := S ^ ((1 : ℝ) / 4) with hu
    have hu0 : 0 ≤ u := Real.rpow_nonneg hS0.le _
    have eta_in_interval : u ^ 4 = S := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
      norm_num
    have hu2 : 2 ≤ u := by
      by_contra hc'
      have hc : u < 2 := lt_of_not_ge hc'
      have := pow_lt_pow_left₀ hc hu0 (by norm_num : (4 : ℕ) ≠ 0)
      norm_num at this
      linarith
    have hu3 : (8 : ℝ) ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hu2 3
      norm_num at this
      linarith
    have : 2 * u ≤ u ^ 4 := by nlinarith
    linarith
  have h_self_pow : (0 : ℝ) ≤ S ^ 30 := by positivity
  have he1 : e + 3 * h / S ≤ 1 := by
    rcases le_or_gt (e + 3 * h / S) 0 with hx | hx
    · linarith
    · have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
      nlinarith
  have card_bound_7 : (3 * h : ℝ) * S ^ 30 ≤ h * S ^ 46 := by
    have cubic_power_bound : 3 * S ^ 30 ≤ S ^ 46 := by
      have pow_k_eq_16 : S ≤ S ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
      have : S ^ 46 = S ^ 30 * S ^ 16 := by ring
      rw [this]
      nlinarith
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    nlinarith
  set c0 : ℕ := ⌈S ^ 20⌉₊ with hc0
  have h_s_pow_le_c0 : S ^ 20 ≤ c0 := Nat.le_ceil _
  have h_c0_pos : 0 < c0 := Nat.ceil_pos.2 (by positivity)
  have pos_power_term : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h_q_ne_bot : ∀ k, NeZero (q * c0 ^ k) := fun k => ⟨(Nat.mul_pos pos_power_term (pow_pos h_c0_pos k)).ne'⟩
  have param_size_degree_bound : w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => q := fun _ => h_good_regime ⟨0, by positivity⟩
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_param_constraints_4 : ∀ k ≤ 2 * h, w.parameter_size_constraints_complexity_degree_bounds ω S n fun _ : Unit => q * c0 ^ k := fun k hk _ => by
    have hlo : q ≤ q * c0 ^ k := Nat.le_mul_of_pos_right _ (pow_pos h_c0_pos k)
    have hhi : q * c0 ^ k ≤ q₁ := hq₁ ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_c0_pos hk)
    refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast pos_power_term.trans_le hlo)
      (by exact_mod_cast hhi)) moller_character_formula).trans (h_param_constraints_6 ()).1, fun P hP => ((param_size_degree_bound ()).2 P hP).trans ?_⟩
    exact_mod_cast hlo
  have power_growth_bound : ∀ k, ((q * c0 ^ k : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (k + 1) : ℕ) : ℝ) := fun k => by
    push_cast
    have : (0 : ℝ) ≤ q * c0 ^ k := by positivity
    calc (q : ℝ) * c0 ^ k * S ^ 20 ≤ q * c0 ^ k * c0 := mul_le_mul_of_nonneg_left h_s_pow_le_c0 this
      _ = q * c0 ^ (k + 1) := by ring
  have h_log_inverse_eq : Real.log q ≤ S := by
    have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
    have h0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast pos_power_term)
    nlinarith [(param_size_degree_bound ()).1]
  have h_remaining_assumption : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by
    have h1 := (param_size_degree_bound ()).2 P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have : ((P : ℕ) : ℝ) ^ n ≤ q := by nlinarith
    calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log hP0 this
      _ ≤ S := h_log_inverse_eq
  have derivative_support_uniqueness : ∀ r, r ≤ h → w.compatibility_condition_extension_data_boundedness ω S n (fun P (j : Fin (2 ^ r)) m μ => min_remainder (Θ.toNNReal / 2 ^ r) j (a P m μ))
      β (fun _ => q * c0 ^ (2 * (h - r))) (B + 3 * r * S ^ 30) (e + 3 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have e0 : Unit ≃ Fin (2 ^ 0) := ⟨fun _ => ⟨0, by norm_num⟩, fun _ => (), fun _ => rfl, fun k =>
        Fin.ext (by have := k.2; simp only [pow_zero, Nat.lt_one_iff] at this; simp [this])⟩
      have h_smooth_nonneg : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P (_ : Unit) => a P :=
        ⟨fun P hP => ⟨fun _ => ha P hP, fun _ m μ => (a_bounded_by_theta P hP m μ).trans log_sum_height_bound⟩, by simp; linarith, h_remaining_assumption⟩
      have h0 := sieve_transfer_properties.type_equiv_reindexing e0 (q := fun _ => q * c0 ^ (2 * (h - 0))) (p := fun _ => q₁)
        (fun _ => by simp [hq₁]) h_smooth_nonneg (a' := fun P (j : Fin (2 ^ 0)) m μ => min_remainder (Θ.toNNReal / 2 ^ 0) j (a P m μ))
        (fun P hP _ => by
          funext m μ
          have hx : a P m μ ≤ Θ.toNNReal := by
            rw [Real.le_toNNReal_iff_coe_le h_cast_nonneg_4]
            exact a_bounded_by_theta P hP m μ
          have hj : ((e0 () : Fin (2 ^ 0)) : ℕ) = 0 := by
            have := (e0 ()).2
            simp only [pow_zero, Nat.lt_one_iff] at this
            exact this
          simp only [hj, min_remainder, pow_zero, div_one, Nat.cast_zero, zero_mul, tsub_zero]
          exact (min_eq_right hx).symm) has_fderiv_series
      exact h0.mono (by simp) (by simp)
    | succ r ih =>
      intro hr1
      have ih' := ih (by omega)
      have height_of_pair_u_one : Θ.toNNReal / 2 ^ r = 2 * (Θ.toNNReal / 2 ^ (r + 1)) := by
        apply NNReal.eq
        push_cast
        ring
      rw [height_of_pair_u_one] at ih'
      have h_val_times_pow : (r : ℝ) + 1 ≤ h := by exact_mod_cast hr1
      have ht : 2 * ((Θ.toNNReal / 2 ^ (r + 1) : ℝ≥0) : ℝ) ≤ S := by
        have h1 : 2 * ((Θ.toNNReal / 2 ^ (r + 1) : ℝ≥0) : ℝ) = Θ / 2 ^ r := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ h_cast_nonneg_4]
          push_cast
          ring
        rw [h1]
        exact (div_le_self h_cast_nonneg_4 (one_le_pow₀ (by norm_num))).trans log_sum_height_bound
      have hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr1
        linarith
      have e1 : 2 * (h - r) = (2 * (h - r) - 1) + 1 := by omega
      have e2 : 2 * (h - r) - 1 = 2 * (h - (r + 1)) + 1 := by omega
      have height_zero_one_bound_2 : ((q * c0 ^ (2 * (h - r) - 1) : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (2 * (h - r)) : ℕ) : ℝ) := by
        have := power_growth_bound (2 * (h - r) - 1)
        rwa [← e1] at this
      have h12 : ((q * c0 ^ (2 * (h - (r + 1))) : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (2 * (h - r) - 1) : ℕ) : ℝ) := by
        have := power_growth_bound (2 * (h - (r + 1)))
        rwa [← e2] at this
      have hB' : B + 3 * r * S ^ 30 + 2 * S ^ 30 ≤ G := by
        nlinarith [mul_le_mul_of_nonneg_right h_val_times_pow h_self_pow]
      have coroot_commutes_with_other_e : e + 3 * r / S + 2 / S ≤ 1 := by
        have h1 : (3 * (r : ℝ) + 2) / S ≤ 3 * h / S := by
          gcongr
          linarith
        have h2 : e + 3 * r / S + 2 / S = e + (3 * r + 2) / S := by ring
        linarith
      have h_approx_bound_21 := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.doubling_step hreg ha h_remaining_assumption ht hr (Q₀ := q * c0 ^ (2 * (h - r)))
        (Q₁ := q * c0 ^ (2 * (h - r) - 1)) (Q₂ := q * c0 ^ (2 * (h - (r + 1)))) (h_param_constraints_4 _ (by omega))
        (h_param_constraints_4 _ (by omega)) (h_param_constraints_4 _ (by omega)) height_zero_one_bound_2 h12 hB' coroot_commutes_with_other_e ih'
      refine h_approx_bound_21.mono ?_ ?_
      · push_cast
        linarith
      · push_cast
        have : 3 * ((r : ℝ) + 1) / S = 3 * r / S + 3 / S := by ring
        linarith
  have hH : w.compatibility_condition_extension_data_boundedness ω S n (fun P (j : Fin (2 ^ h)) m μ => min_remainder (Θ.toNNReal / 2 ^ h) j (a P m μ)) β (fun _ => q)
      (B + 3 * h * S ^ 30) (e + 3 * h / S) := (derivative_support_uniqueness h le_rfl).replace_q (by funext; simp)
  have busemann_bundle_factor : 0 < Θ := by linarith
  set c : ℝ≥0 := ((2 : ℝ) ^ h / Θ).toNNReal with h_c_def_4
  have hc : (c : ℝ) = 2 ^ h / Θ := Real.coe_toNNReal _ (by positivity)
  have hcle : (c : ℝ) ≤ 2 ^ h := by
    rw [hc]
    exact div_le_self (by positivity) hΘ
  have h_approx_set : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P (j : Fin (2 ^ h)) m μ => min_remainder (Θ.toNNReal / 2 ^ h) j (a P m μ) := by
    refine ⟨fun P hP => ⟨fun j => (ha P hP).min_remainder _ _, fun j m μ => ?_⟩, ?_, h_remaining_assumption⟩
    · have h1 : ((min_remainder (Θ.toNNReal / 2 ^ h) j (a P m μ) : ℝ≥0) : ℝ) ≤ ((Θ.toNNReal / 2 ^ h : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 (f_bounded_by_threshold _ _ _)
      have h2 : ((Θ.toNNReal / 2 ^ h : ℝ≥0) : ℝ) ≤ Θ := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ h_cast_nonneg_4]
        push_cast
        exact div_le_self h_cast_nonneg_4 (one_le_pow₀ (by norm_num))
      linarith
    · simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h_height_bound_26 : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (c • fun P (j : Fin (2 ^ h)) m μ => min_remainder (Θ.toNNReal / 2 ^ h) j (a P m μ)) := by
    refine ⟨fun P hP => ⟨fun j => ((ha P hP).min_remainder _ _).small_scalar_mul c, fun j m μ => ?_⟩, h_approx_set.2.1, h_remaining_assumption⟩
    show ((c * min_remainder (Θ.toNNReal / 2 ^ h) j (a P m μ) : ℝ≥0) : ℝ) ≤ S
    rw [h_c_def_4, f_explicit_formula busemann_bundle_factor]
    have : ((min 1 (Real.toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - (j : ℕ))) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast min_le_left _ _
    linarith
  have hce : (c : ℝ) * (e + 3 * h / S) ≤ 1 := by
    rw [hc]
    rcases le_or_gt (e + 3 * h / S) 0 with hx | hx
    · have : (0 : ℝ) ≤ 2 ^ h / Θ := by positivity
      nlinarith
    · have : (2 : ℝ) ^ h / Θ ≤ 2 ^ h := div_le_self (by positivity) hΘ
      nlinarith
  have hfin : w.compatibility_condition_extension_data_boundedness ω S n (c • fun P (j : Fin (2 ^ h)) m μ => min_remainder (Θ.toNNReal / 2 ^ h) j (a P m μ)) β
      (fun _ => q) (c * (B + 3 * h * S ^ 30)) (c * (e + 3 * h / S) + 1 / S) := by
    intro X hX
    exact (hH X hX).smul hreg (field_ext_transfer_bound w (by linarith) hω h_approx_set h_good_regime hX) (by linarith)
      (field_ext_transfer_bound w (by linarith) hω h_height_bound_26 h_good_regime hX) (by linarith) he1 hce
  refine (hfin.replace_coefficient_function fun P _ => ?_).mono ?_ ?_
  · funext j m μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact f_explicit_formula busemann_bundle_factor h j (a P m μ)
  · rw [hc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hc]

end additive_combinatorics_sieve.Field.field_galois_approximation
