module

public import Proofs.sieve_weight_construction
public import Proofs.field_sieve_approximation_5
public import Proofs.scalar_mul_doubling_step
public import Proofs.uniform_distribution_scaling

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem uniform_distribution_property.transfer_bound_to_refined_family {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G Θ B e : ℝ} {n g : ℕ} (hreg : w.ultrafilter_growth_data ω S G)
    (hg : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (log_sum_height_bound : Θ ≤ S) {σ : Type} [Fintype σ]
    (h_succ_embedding : (2 : ℝ) ^ (g + 1) * Fintype.card (σ × (L ≃ₐ[ℚ] L)) ≤ S)
    {q q₁ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] (hq₁ : ∀ α, q₁ α = q α * ⌈S ^ 20⌉₊ ^ (2 * g))
    (h_good_regime : w.parameter_size_constraints_complexity_degree_bounds ω S n fun i : σ × Fin (2 ^ g) => q i.1) (h_param_constraints_13 : w.parameter_size_constraints_complexity_degree_bounds ω S n q₁)
    (h_det_norm_lower_bound : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a)
    (a_bounded_by_theta : ∀ P ∈ ω.S, ∀ i m μ, (a P i m μ : ℝ) ≤ Θ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_c0_le_one_2 : c₀ ≤ 1)
    (hB : B + g * S ^ 46 ≤ G) (he : (2 : ℝ) ^ g * (e + 3 * g / S) ≤ 1)
    (h : uniform_distribution_property w ω S n (fun P i => c₀ • a P i) q₁ B e) :
    uniform_distribution_property w ω S n (fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
        c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - i.1.2)))
      (fun i => q i.1) ((2 : ℝ) ^ g / Θ * (B + g * S ^ 46)) ((2 : ℝ) ^ g / Θ * (e + 3 * g / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have busemann_bundle_factor : (0 : ℝ) < Θ := by linarith
  have h_self_pow : (0 : ℝ) ≤ S ^ 30 := by positivity
  have c_nonneg_x : (0 : ℝ) ≤ c₀ := c₀.2
  have h_c0_le_one : (c₀ : ℝ) ≤ 1 := h_c0_le_one_2
  set degree_param : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with h_conj_apply
  have h_nonneg_19 : 0 ≤ degree_param := Nat.cast_nonneg _
  have h_card_fin_le_pow : ∀ r : ℕ, (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * degree_param := fun r => by
    rw [h_conj_apply]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_bound_instance : (2 : ℝ) ^ g ≤ S := by
    refine hg.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
    rwa [Real.rpow_one] at this
  have he1 : e + 3 * g / S ≤ 1 := by
    rcases le_or_gt (e + 3 * g / S) 0 with hx | hx
    · linarith
    · have : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      nlinarith
  have h3g : (3 * g : ℝ) * S ^ 30 ≤ g * S ^ 46 := by
    have cubic_power_bound : 3 * S ^ 30 ≤ S ^ 46 := by
      have pow_k_eq_16 : S ≤ S ^ 16 := le_self_pow₀ hS1 (by norm_num)
      have : S ^ 46 = S ^ 30 * S ^ 16 := by ring
      rw [this]
      nlinarith
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c0, hc0⟩ : ∃ c : ℕ, c = ⌈S ^ 20⌉₊ := ⟨_, rfl⟩
  have h_s_pow_le_c0 : S ^ 20 ≤ c0 := hc0 ▸ Nat.le_ceil _
  have h_c0_pos : 0 < c0 := hc0 ▸ Nat.ceil_pos.2 (by positivity)
  have pos_power_term : ∀ α, 0 < q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_q_ne_bot : ∀ k α, NeZero (q α * c0 ^ k) := fun k α => ⟨(Nat.mul_pos (pos_power_term α) (pow_pos h_c0_pos k)).ne'⟩
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_complexity_degree_bounds : ∀ k ≤ 2 * g, w.parameter_size_constraints_complexity_degree_bounds ω S n fun α => q α * c0 ^ k := fun k hk α => by
    have hlo : q α ≤ q α * c0 ^ k := Nat.le_mul_of_pos_right _ (pow_pos h_c0_pos k)
    have hhi : q α * c0 ^ k ≤ q₁ α := by
      rw [hq₁ α, ← hc0]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_c0_pos hk)
    refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (pos_power_term α).trans_le hlo)
      (by exact_mod_cast hhi)) moller_character_formula).trans (h_param_constraints_13 α).1, fun P hP => ((h_good_regime (α, ⟨0, by positivity⟩)).2 P hP).trans ?_⟩
    exact_mod_cast hlo
  have q_c0_pow_growth : ∀ k α, ((q α * c0 ^ k : ℕ) : ℝ) * S ^ 20 ≤ ((q α * c0 ^ (k + 1) : ℕ) : ℝ) := fun k α => by
    push_cast
    have : (0 : ℝ) ≤ q α * c0 ^ k := by positivity
    calc (q α : ℝ) * c0 ^ k * S ^ 20 ≤ q α * c0 ^ k * c0 := mul_le_mul_of_nonneg_left h_s_pow_le_c0 this
      _ = q α * c0 ^ (k + 1) := by ring
  have h_card_bound_41 : ∀ k α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ ((q α * c0 ^ k : ℕ) : ℝ) :=
    fun k α P hP => (h_det_norm_lower_bound α P hP).trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (pow_pos h_c0_pos k))
  set A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun P i => c₀ • a P i with ha_def_2
  set T : ℝ≥0 := c₀ * Θ.toNNReal with hT
  have exp_lower_bound : (T : ℝ) ≤ Θ := by
    rw [hT, NNReal.coe_mul, Real.coe_toNNReal _ h_cast_nonneg_4]
    nlinarith
  have hA : bounded_coefficient_condition_additive_combinatorics_sieve ω S n A := by
    refine ⟨fun P hP => ⟨fun i => ((ha.1 P hP).1 i).small_scalar_mul c₀, fun i m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 := (ha.1 P hP).2 i m μ
    have h0 : (0 : ℝ) ≤ a P i m μ := (a P i m μ).2
    show ((c₀ * a P i m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have h_transpose_eq : ∀ P ∈ ω.S, ∀ i m μ, A P i m μ ≤ T := fun P hP i m μ => by
    have : a P i m μ ≤ Θ.toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le h_cast_nonneg_4]
      exact a_bounded_by_theta P hP i m μ
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have derivation_coefficient_uniqueness : ∀ r, r ≤ g → uniform_distribution_property w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      min_remainder (T / 2 ^ r) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => q i.1 * c0 ^ (2 * (g - r)))
      (B + 3 * r * S ^ 30) (e + 3 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      let e0 : σ ≃ σ × Fin (2 ^ 0) := ⟨fun α => (α, ⟨0, by norm_num⟩), Prod.fst, fun _ => rfl, fun x =>
        Prod.ext rfl (Fin.ext (by have := x.2.2; simp only [pow_zero, Nat.lt_one_iff] at this; simp))⟩
      have h0 : uniform_distribution_property w ω S n A (fun α => q (e0 α).1 * c0 ^ (2 * (g - 0))) B e :=
        uniform_distribution_predicate.congruence_of_exponent_function h fun α => by simp [e0, hq₁, hc0]
      have h1 := uniform_distribution_predicate.reindex_exponent_function_via_equiv hA e0 (q' := fun i => q i.1 * c0 ^ (2 * (g - 0))) h0
      refine uniform_distribution_predicate.monotonicity_of_bounds_in_predicate (uniform_distribution_predicate.congruence_of_weight_function h1 fun P hP => ?_) (by simp) (by simp)
      funext ⟨⟨α, k⟩, τ⟩ m μ
      have hk : (k : ℕ) = 0 := by
        have := k.2
        simp only [pow_zero, Nat.lt_one_iff] at this
        exact this
      show A P (α, τ) m μ = min_remainder (T / 2 ^ 0) (k : ℕ) (A P (α, τ) m μ)
      simp only [min_remainder, hk, pow_zero, div_one, Nat.cast_zero, zero_mul, tsub_zero]
      exact (min_eq_right (h_transpose_eq P hP _ m μ)).symm
    | succ r ih =>
      intro hr1
      have height_of_pair_u_one : T / 2 ^ r = 2 * (T / 2 ^ (r + 1)) := by
        apply NNReal.eq
        push_cast
        ring
      have ih' := uniform_distribution_predicate.congruence_of_weight_function (ih (by omega)) (b := fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
        min_remainder (2 * (T / 2 ^ (r + 1))) i.1.2 (A P (i.1.1, i.2) m μ)) fun P _ => by rw [height_of_pair_u_one]
      have h_val_times_pow : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr1
      have hs : 2 * ((T / 2 ^ (r + 1) : ℝ≥0) : ℝ) ≤ S := by
        have h1 : 2 * ((T / 2 ^ (r + 1) : ℝ≥0) : ℝ) = T / 2 ^ r := by
          push_cast
          ring
        rw [h1]
        have : (T : ℝ) / 2 ^ r ≤ T := div_le_self T.2 (one_le_pow₀ (by norm_num))
        linarith
      have hcard : (2 : ℝ) ^ (r + 2) * degree_param ≤ S := by
        have := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show r + 2 ≤ g + 1 by omega)) h_nonneg_19
        linarith
      have e1 : 2 * (g - r) = (2 * (g - r) - 1) + 1 := by omega
      have e2 : 2 * (g - r) - 1 = 2 * (g - (r + 1)) + 1 := by omega
      have hB' : B + 3 * r * S ^ 30 + S ^ 30 ≤ G := by
        have : (3 * r + 1 : ℝ) * S ^ 30 ≤ 3 * g * S ^ 30 := by
          apply mul_le_mul_of_nonneg_right _ h_self_pow
          linarith
        nlinarith
      have coroot_commutes_with_other_e : e + 3 * r / S + 1 / S ≤ 1 := by
        have h1 : (3 * (r : ℝ) + 1) / S ≤ 3 * g / S := by
          gcongr
          linarith
        have h2 : e + 3 * r / S + 1 / S = e + (3 * r + 1) / S := by ring
        linarith
      have h_approx_bound_23 := uniform_distribution_predicate.inductive_step_doubling hreg hA hs hcard (Q₀ := fun α => q α * c0 ^ (2 * (g - r)))
        (Q₁ := fun α => q α * c0 ^ (2 * (g - r) - 1)) (Q₂ := fun α => q α * c0 ^ (2 * (g - (r + 1))))
        (h_complexity_degree_bounds _ (by omega)) (h_complexity_degree_bounds _ (by omega)) (h_complexity_degree_bounds _ (by omega))
        (fun α => by have := q_c0_pow_growth (2 * (g - r) - 1) α; rwa [← e1] at this)
        (fun α => by have := q_c0_pow_growth (2 * (g - (r + 1))) α; rwa [← e2] at this) (h_card_bound_41 _) hB' coroot_commutes_with_other_e ih'
      refine uniform_distribution_predicate.monotonicity_of_bounds_in_predicate h_approx_bound_23 ?_ ?_
      · push_cast
        linarith
      · push_cast
        have : 3 * ((r : ℝ) + 1) / S = 3 * r / S + 3 / S := by ring
        linarith
  have hH : uniform_distribution_property w ω S n (fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      min_remainder (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => q i.1) (B + 3 * g * S ^ 30) (e + 3 * g / S) :=
    uniform_distribution_predicate.congruence_of_exponent_function (derivation_coefficient_uniqueness g le_rfl) fun i => by simp
  set cc : ℝ≥0 := ((2 : ℝ) ^ g / Θ).toNNReal with h_cc_def
  have hcc : (cc : ℝ) = 2 ^ g / Θ := Real.coe_toNNReal _ (by positivity)
  have h_place_bound_3 : (cc : ℝ) ≤ 2 ^ g := by
    rw [hcc]
    exact div_le_self (by positivity) hΘ
  have fiber_product_construction : ∀ (j : ℕ) (x : ℝ≥0), cc * min_remainder (T / 2 ^ g) j (c₀ * x) =
      c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * x / Θ - j)) := fun j x => by
    rw [hT, mul_div_assoc, uniform_distribution_predicate.scalar_mul_commutes_uniform_distribution_predicate, mul_left_comm, h_cc_def, f_explicit_formula busemann_bundle_factor g j x]
  have h_linear_combination : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      min_remainder (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).min_remainder _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have h1 := NNReal.coe_le_coe.2 (f_bounded_by_threshold (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ))
      have h2 : ((T / 2 ^ g : ℝ≥0) : ℝ) ≤ T := by
        push_cast
        exact div_le_self T.2 (one_le_pow₀ (by norm_num))
      linarith
    · rw [h_card_fin_le_pow]
      have h2 : (2 : ℝ) ^ (g + 1) * degree_param = 2 * (2 ^ g * degree_param) := by ring
      have h0 : (0 : ℝ) ≤ 2 ^ g * degree_param := by positivity
      linarith
  have h_height_bound_13 : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (cc • fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      min_remainder (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ)) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).min_remainder _ _ |>.small_scalar_mul cc, fun i m μ => ?_⟩,
      h_linear_combination.2.1, hA.2.2⟩
    show ((cc * min_remainder (T / 2 ^ g) i.1.2 (c₀ * a P (i.1.1, i.2) m μ) : ℝ≥0) : ℝ) ≤ S
    rw [fiber_product_construction]
    have h1 : ((min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - (i.1.2 : ℕ))) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast min_le_left _ _
    have h0 : (0 : ℝ) ≤ ((min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - (i.1.2 : ℕ))) : ℝ≥0) : ℝ) :=
      NNReal.coe_nonneg _
    rw [NNReal.coe_mul]
    linarith [mul_le_of_le_one_left h0 h_c0_le_one]
  have hce : (cc : ℝ) * (e + 3 * g / S) ≤ 1 := by
    rw [hcc]
    rcases le_or_gt (e + 3 * g / S) 0 with hx | hx
    · have : (0 : ℝ) ≤ 2 ^ g / Θ := by positivity
      nlinarith
    · have : (2 : ℝ) ^ g / Θ ≤ 2 ^ g := div_le_self (by positivity) hΘ
      nlinarith
  have hfin := uniform_distribution_predicate.scaling_uniform_distribution_predicate hreg h_linear_combination (by linarith) h_height_bound_13 (q := fun i : σ × Fin (2 ^ g) => q i.1) h_good_regime
    (fun i => h_det_norm_lower_bound i.1) (by linarith) he1 hce hH
  refine uniform_distribution_predicate.monotonicity_of_bounds_in_predicate (uniform_distribution_predicate.congruence_of_weight_function hfin fun P _ => ?_) ?_ ?_
  · funext i m μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact fiber_product_construction _ _
  · rw [hcc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hcc]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
