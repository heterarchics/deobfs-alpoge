import Proofs.irreducibility_framework
import Proofs.height_reduction_main

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems
open MvPolynomial NumberField Module
open derivation_frame_existence (bounded_growth_embeddings size_bound_class)
open derivation_frame_existence.approximation_valuation_bounds (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds valuation_mul_eq_one_iff_polynomial_growth_valuation)

namespace valuation_existence_and_monotonicity
variable {K : Type} [Field K] {H H' : ℝ} {x : K}

theorem mono (h : size_bound_class H x) (l : H ≤ H') : size_bound_class H' x := ⟨h.1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩, fun ι => (h.2 ι).trans l⟩

theorem ex [NumberField K] (x : K) : ∃ m : ℕ, size_bound_class m x := by
  obtain ⟨y, residual_vector, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  obtain ⟨B, hB⟩ := (Set.finite_range fun ι : K →+* ℂ => ‖ι x‖).bddAbove
  refine ⟨y.natAbs + ⌈B⌉₊, ⟨y.natAbs, Int.natAbs_pos.2 residual_vector, Nat.cast_le.2 (Nat.le_add_right _ _), ?_⟩,
    fun ι => (hB ⟨ι, rfl⟩).trans ((Nat.le_ceil B).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with e | e <;> rw [e] at hy
  · rwa [Int.cast_natCast] at hy
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul] at hy
    exact neg_neg ((y.natAbs : K) * x) ▸ hy.neg

theorem all [NumberField K] {σ : Type} (F : MvPolynomial σ K) : ∃ m : ℕ, ∀ α, size_bound_class (m + 1 : ℕ) (F.coeff α) := by
  choose f hf using ex (K := K)
  refine ⟨F.support.sup (fun α => f (F.coeff α)) + f 0, fun α => mono (hf _) (Nat.cast_le.2 ?_)⟩
  by_cases h : α ∈ F.support
  · have := Finset.le_sup (f := fun α => f (F.coeff α)) h
    omega
  · rw [notMem_support_iff.1 h]
    omega

end valuation_existence_and_monotonicity

theorem integer_height_bound_from_three_hypotheses : auxiliary_data_spectral_sl2_analytic → main_height_reduction_statement → galois_character_descend → ∀ a b, 0 < a → 0 < b → filtered_submodule_main_theorem a b := by
  intro o ge re a b ha hb s N n d r
  have lower_half_digit := o.matrix_substitution_polynomial
  obtain ⟨q, q0, hq⟩ := o.stable_form_bound_2 s N d
  obtain ⟨c₁, h1⟩ := re s N n d a b r ha hb
  choose cf h1 using h1
  obtain ⟨c₂, h2⟩ := ge s N n d a b r (fun c => 2 * cf c + 1) ha hb
  obtain ⟨c₆, reduction_coordinate_height_dichotomy⟩ := o.growth_implies_bound.2 s N d
  obtain ⟨cm, hm⟩ : ∃ cm, ∀ c ≤ c₂, cf c ≤ cm :=
    ⟨(Finset.range (c₂ + 1)).sup cf, fun c h => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  have indexed_family_pullback_along_sigma : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds fun X => ((c₂ + 1 : ℕ) : ℝ) * ((q : ℝ) * (((c₁ + 1 : ℕ) : ℝ) * X ^ c₁) * X) ^ c₂ :=
    (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const _).mul ((((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const q).mul ((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const _).mul (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.identity_is_polynomial_growth.pow c₁))).mul polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.identity_is_polynomial_growth).pow c₂)
  obtain ⟨c, hc⟩ := (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₆).mul (((((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const cm).mul ((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.identity_is_polynomial_growth.mul indexed_family_pullback_along_sigma).pow cm)).add (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const 1)).pow 2).pow c₆)
  refine ⟨c, ?_⟩
  intro K _ _ hr M F hM hF hG
  replace h1 := fun c₀ => h1 c₀ K hr M F
  replace h2 := h2 K hr
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  generalize |(discr K : ℝ)| = Δ at h1 h2 a2 ⊢
  have hX : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le a1 a2
  have a3 : (1 : ℝ) ≤ (c₁ + 1 : ℕ) * Δ ^ c₁ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast c₁.succ_pos) (one_le_pow₀ a2)
  obtain ⟨m, ⟨g, t, t0, t1, image_preserves_family, sz⟩, extended_model⟩ := WellFounded.has_min wellFounded_lt {m : ℕ | ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
      (t : ℝ) ≤ (c₁ + 1 : ℕ) * Δ ^ c₁ ∧ denominator_clearing_matrix_property (M * t) 1 g ∧ ∀ α, size_bound_class (m + 1 : ℕ) ((matrix_substitution_polynomial g.val F).coeff α)} (by
    obtain ⟨m, h⟩ := valuation_existence_and_monotonicity.all (matrix_substitution_polynomial (1 : GL (Fin N) K).val F)
    refine ⟨m, 1, 1, one_pos, by rwa [Nat.cast_one], fun O _ i j => ?_, h⟩
    rw [inv_one, and_self, Nat.cast_one, one_mul, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem])
  have hF' : good_polynomial_structure_ideal_saturation_main_theorems n d a b (matrix_substitution_polynomial g.val F) := (((o.h_invariance_props s N n d a b K F).1 hF).1 g).1
  obtain ⟨c₀, integral_operator_analytic, h2⟩ := h2 (q * (M * t)) _ (Nat.mul_pos q0 (Nat.mul_pos hM t0)) hF' fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_mul_eq_one_iff_polynomial_growth_valuation O _ _ (natCast_mem O q) (natCast_mem O _) hO
    have i := image_preserves_family O v2
    rw [Nat.cast_mul] at v2
    have f := ((o.stable_form_prop s N n d a b K O F hF.additive_map_vanishes_on_closure).2.2 (hG O (valuation_mul_eq_one_iff_polynomial_growth_valuation O _ _ (natCast_mem O M) (natCast_mem O t) v2).1)).2.1 1 g
      (map_one _) fun k l => by simpa only [Nat.cast_one, one_mul] using i k l
    rw [C_1, one_mul] at f
    exact hq n a b K O _ ha v1 hF' f
  obtain ⟨H, H1, d_n_times_sum_squared_plus_one⟩ : ∃ H : ℝ, 1 ≤ H ∧ H ^ (2 * cf c₀ + 1) = (m + 1 : ℕ) :=
    ⟨_, Real.one_le_rpow (by exact_mod_cast m.succ_pos) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  obtain ⟨L, _, _, _, g₁, hL, hS⟩ := h2 H H1 fun α => d_n_times_sum_squared_plus_one ▸ sz α
  have H0 : 0 ≤ H := by linarith
  have norm_quotient_bound : 0 ≤ Δ := by linarith
  have box_power : ((q * (M * t) : ℕ) : ℝ) * Δ ≤ q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ) := by
    have : (t : ℝ) ≤ (c₁ + 1 : ℕ) * (M * Δ) ^ c₁ := t1.trans (by gcongr; exact le_mul_of_one_le_left norm_quotient_bound a1)
    calc ((q * (M * t) : ℕ) : ℝ) * Δ = q * t * (M * Δ) := by push_cast; ring
      _ ≤ _ := by gcongr
  have box_scalar_multiple : (1 : ℝ) ≤ ((q * (M * t) : ℕ) : ℝ) * Δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos q0 (Nat.mul_pos hM t0)) a2
  replace hc := (hc _ hX).2
  beta_reduce at hc
  have eigenvalue_condition_pullback : (1 : ℝ) ≤ (c₂ + 1 : ℕ) * (q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ)) ^ c₂ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast c₂.succ_pos) (one_le_pow₀ (box_scalar_multiple.trans box_power))
  have homogeneous_valuation_norm_bounds : (c₂ : ℝ) * (((q * (M * t) : ℕ) : ℝ) * Δ) ^ c₂ ≤ (c₂ + 1 : ℕ) * (q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ)) ^ c₂ :=
    mul_le_mul (Nat.cast_le.2 c₂.le_succ) (pow_le_pow_left₀ (by linarith) box_power _) (by positivity) (by positivity)
  generalize ((c₂ + 1 : ℕ) : ℝ) * (q * ((c₁ + 1 : ℕ) * (M * Δ) ^ c₁) * (M * Δ)) ^ c₂ = Y at hc eigenvalue_condition_pullback homogeneous_valuation_norm_bounds
  obtain ⟨g', t', u0, u1, h_integrable_sq, sz'⟩ := h1 c₀ (Y * H) hM (one_le_mul_of_one_le_of_one_le eigenvalue_condition_pullback H1) hF hG
    ⟨L, inferInstance, inferInstance, inferInstance, Matrix.GeneralLinearGroup.map (algebraMap K L) g * g₁, hL, fun α => by
      have := hS α
      rw [((lower_half_digit s N K F).2.2.2.2.2.1 L _).1, (lower_half_digit s N L _).2.1] at this
      exact valuation_existence_and_monotonicity.mono this (mul_le_mul_of_nonneg_right homogeneous_valuation_norm_bounds H0)⟩
  have h_le_self_pow : 1 ≤ M * Δ * Y := one_le_mul_of_one_le_of_one_le hX eigenvalue_condition_pullback
  have tau_le_W : (cf c₀ : ℝ) * (M * Δ * (Y * H)) ^ cf c₀ ≤ cm * (M * Δ * Y) ^ cm * H ^ cf c₀ := by
    rw [← mul_assoc, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 (hm _ integral_operator_analytic)) (pow_le_pow_right₀ h_le_self_pow (hm _ integral_operator_analytic)) (by positivity) (by positivity)) (by positivity)
  have edge_valuation_dichotomy : (0 : ℝ) ≤ cm * (M * Δ * Y) ^ cm := by positivity
  generalize (cm : ℝ) * (M * Δ * Y) ^ cm = Z at hc tau_le_W edge_valuation_dichotomy
  have primrec_snd_unpair : 1 ≤ H ^ cf c₀ := one_le_pow₀ H1
  have le : (m : ℝ) ≤ Z * H ^ cf c₀ := (Nat.le_floor_iff (by positivity)).1 (not_lt.1 (extended_model _ ⟨g', t', u0,
    u1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c₁.le_succ) (by positivity)), h_integrable_sq, fun α =>
      valuation_existence_and_monotonicity.mono (sz' α) (tau_le_W.trans (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))⟩))
  have fin : ((m + 1 : ℕ) : ℝ) ≤ (Z + (1 : ℕ)) ^ 2 := by
    rw [pow_succ, mul_comm 2, pow_mul, Nat.cast_succ] at d_n_times_sum_squared_plus_one
    rw [Nat.cast_succ, Nat.cast_one]
    generalize H ^ cf c₀ = u at d_n_times_sum_squared_plus_one primrec_snd_unpair le
    have e1 : u * H ≤ Z + 1 := le_of_mul_le_mul_left (a := u) (by nlinarith) (by linarith)
    have e2 : u ≤ Z + 1 := (le_mul_of_one_le_right (by linarith) H1).trans e1
    have := mul_le_mul e2 e1 (by positivity) (by linarith)
    nlinarith
  obtain ⟨w, kronecker_delta_index, -, hT⟩ := (reduction_coordinate_height_dichotomy K (matrix_substitution_polynomial g.val F) _ hF'.additive_map_vanishes_on_closure (le_trans (by exact_mod_cast m.succ_pos) fin)).2 hF.pos fun α => valuation_existence_and_monotonicity.mono (sz α) fin
  have period_matrix_col0 : (w : K) ≠ 0 := Nat.cast_ne_zero.2 kronecker_delta_index.ne'
  rw [← ((lower_half_digit s N K _).2.2.2.1 d hF.additive_map_vanishes_on_closure).2.1] at hT
  exact ⟨⟨(w : K) • g.val, (w : K)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ period_matrix_col0, one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ period_matrix_col0, one_smul, Units.inv_mul]⟩, fun α => height_bounds_reduction.mono (hT α) hc⟩

end ideal_saturation_main_theorems
