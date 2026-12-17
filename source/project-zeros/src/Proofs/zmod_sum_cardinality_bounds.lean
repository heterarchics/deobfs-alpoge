module

public import Proofs.lwe_rounding_error
public import Proofs.empty_placeholder
public import Proofs.shear_matrix_equidistribution
public import Proofs.l2_tower_comparison_bound
public import Proofs.equidistribution_height_bound
public import Proofs.zmod_equidistribution
public import Proofs.independence_measure_action
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data


private theorem zmod_sum_cardinality_bound (q p : ℕ) [NeZero q] [NeZero p] :
    (Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val).card ≤ p * p := by
  classical
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun x : ZMod q × ZMod p => q ≤ x.1.val + x.2.val)
    (t := Finset.range p ×ˢ Finset.range p)
    (fun x : ZMod q × ZMod p => (x.2.val, x.1.val + x.2.val - q)) (by
      intro x hx
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have h1 := ZMod.val_lt x.1
      have h2 := ZMod.val_lt x.2
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega) (by
      intro x hx y hy hxy
      have hx' : q ≤ x.1.val + x.2.val := (Finset.mem_filter.1 hx).2
      have hy' : q ≤ y.1.val + y.2.val := (Finset.mem_filter.1 hy).2
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h3 : x.1.val = y.1.val := by omega
      exact Prod.ext (ZMod.val_injective _ h3) (ZMod.val_injective _ h1))
  simpa [Finset.card_product] using h

private theorem indexed_zmod_sum_cardinality_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] (α : σ) :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) ≤
      (p α : ℝ) / q α *
        (Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) : ℝ) := by
  classical
  let f : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) →+ ZMod (q α) × ZMod (p α) :=
    ((Pi.evalAddMonoidHom (fun β => ZMod (q β)) α).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))).prod
      ((Pi.evalAddMonoidHom (fun β => ZMod (p β)) α).comp
        ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
  have hf : ∀ t, f t = (t.2.1 α, t.2.2 α) := fun t => rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(0, Pi.single α x, Pi.single α y), by simp [hf]⟩
  set k := (Finset.univ.filter fun t => f t = 0).card with hk
  have last_component_7 : ∀ h, (Finset.univ.filter fun t => f t = h).card = k := fun h =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj h) (hsurj 0)
  have hG : Fintype.card ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))) =
      q α * p α * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [last_component_7, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, smul_eq_mul]
  have hS : (Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val).card =
      (Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f)
      (t := Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val) (by
        intro t ht
        simpa [hf] using ht)]
    rw [Finset.sum_const_nat]
    intro h hh
    rw [← last_component_7 h, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      have := (Finset.mem_filter.1 hh).2
      rw [hf] at h'
      subst h'
      exact this
  have hB := zmod_sum_cardinality_bound (q α) (p α)
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [hS, hG]
  push_cast
  have hB' : ((Finset.univ.filter fun x : ZMod (q α) × ZMod (p α) => q α ≤ x.1.val + x.2.val).card : ℝ)
      ≤ p α * p α := by exact_mod_cast hB
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc _ ≤ (p α * p α : ℝ) * k := mul_le_mul_of_nonneg_right hB' transition_matrix_existence
    _ = _ := by field_simp

private theorem associativity_failure_cardinality_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Q q p : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (p α)] :
    ((Finset.univ.filter fun t : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α)) =>
        zmod_shift_add (zmod_shift_add t.1 t.2.2) t.2.1 ≠ zmod_shift_add t.1 (zmod_shift_add t.2.1 t.2.2)).card : ℝ) ≤
      (∑ α, (p α : ℝ) / q α) * (Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
        Fintype.card (∀ α, ZMod (p α))) := by
  classical
  set G := (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) × (∀ α, ZMod (p α))
  have hsub : (Finset.univ.filter fun t : G =>
        zmod_shift_add (zmod_shift_add t.1 t.2.2) t.2.1 ≠ zmod_shift_add t.1 (zmod_shift_add t.2.1 t.2.2)) ⊆
      Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
        q α ≤ (t.2.1 α).val + (t.2.2 α).val := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_biUnion]
    by_contra hno
    push Not at hno
    apply ht.2
    funext α
    have hlt : (t.2.1 α).val + (t.2.2 α).val < q α := by
      have := hno α (Finset.mem_univ _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
      exact this
    have hc : (t.2.2 α).val < q α := by omega
    simp only [zmod_shift_add]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have hcard : Fintype.card G = Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α)) *
      Fintype.card (∀ α, ZMod (p α)) := by
    simp only [G, Fintype.card_prod, mul_assoc]
  calc ((Finset.univ.filter fun t : G =>
        zmod_shift_add (zmod_shift_add t.1 t.2.2) t.2.1 ≠ zmod_shift_add t.1 (zmod_shift_add t.2.1 t.2.2)).card : ℝ)
      ≤ ((Finset.univ.biUnion fun α => Finset.univ.filter fun t : G =>
          q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((Finset.univ.filter fun t : G => q α ≤ (t.2.1 α).val + (t.2.2 α).val).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ α, (p α : ℝ) / q α * (Fintype.card G : ℝ) :=
        Finset.sum_le_sum fun α _ => indexed_zmod_sum_cardinality_bound α
    _ = _ := by
        rw [← Finset.sum_mul, hcard]
        push_cast
        ring


variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem six_times_lower_bound_le_width (hT : sieve_condition sc) : 6 * sieve_decay_power sc 1 ≤ sieve_decay_level3 sc := by
  have cumulative_implication : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) cumulative_implication
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) cumulative_implication
  have e1 : sieve_decay_power sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold sieve_decay_power; norm_num
  have eval_rename_sum_inr_eq_aeval_map : sieve_decay_level3 sc = sc.T ^ (8 / 27 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
    unfold sieve_decay_level3 sieve_decay_power
    rw [← Real.rpow_add valuation_subring_integral]
    norm_num
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ sc.T ^ (8 / 27 : ℝ) := by
    have house_pow_le_pow_house : (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) = sc.T ^ (32 / 27 : ℝ) := by
      rw [← Real.rpow_mul_natCast valuation_subring_integral.le]
      norm_num
    have independent_on_Z : (6 : ℝ) ^ (4 : ℕ) ≤ (sc.T ^ (8 / 27 : ℝ)) ^ (4 : ℕ) := by
      rw [house_pow_le_pow_house]
      calc (6 : ℝ) ^ (4 : ℕ) ≤ sc.T := le_trans (by norm_num) cumulative_implication
        _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (32 / 27 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 independent_on_Z
  rw [e1, eval_rename_sum_inr_eq_aeval_map]
  exact mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by positivity)

private theorem eight_times_bound (hT : sieve_condition sc) {M τ S : ℝ} (hM : M = 0 ∨ 1 ≤ M) (g_nonzero_tau : 0 ≤ τ)
    (hτ : τ ≤ M * (sc.T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    8 * sqrt_three_tau_power_plus_tau_h τ S ≤ sieve_decay_power sc 1 * √M := by
  have cumulative_implication : (10 : ℝ) ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) cumulative_implication
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) cumulative_implication
  have he0 : 0 ≤ sieve_decay_power sc 1 := by unfold sieve_decay_power; positivity
  have omega1_relation : 0 ≤ M := by rcases hM with h | h <;> linarith
  have hinner : 64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ sieve_decay_power sc 1 ^ 2 * M := by
    rcases hM with h0 | h1
    · have : τ = 0 := le_antisymm (by rw [h0] at hτ; simpa using hτ) g_nonzero_tau
      rw [this, h0, Real.zero_rpow (by norm_num)]
      simp
    · have hinv : (sc.T ^ 10)⁻¹ = sc.T ^ (-10 : ℝ) := by
        rw [Real.rpow_neg valuation_subring_integral.le]
        norm_cast
      have h_tau_bound_5 : τ ^ ((3 : ℝ) / 4) ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ ^ ((3 : ℝ) / 4) ≤ (M * sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow g_nonzero_tau (by rw [← hinv]; exact hτ) (by norm_num)
          _ = M ^ ((3 : ℝ) / 4) * (sc.T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) :=
              Real.mul_rpow omega1_relation (by positivity)
          _ = M ^ ((3 : ℝ) / 4) * sc.T ^ (-15 / 2 : ℝ) := by
              rw [← Real.rpow_mul valuation_subring_integral.le]
              norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc M ^ ((3 : ℝ) / 4) ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
                _ = M := Real.rpow_one M
      have htS : τ * S ≤ M * sc.T ^ (-15 / 2 : ℝ) := by
        calc τ * S ≤ (M * sc.T ^ (-10 : ℝ)) * sc.T :=
              mul_le_mul (by rw [← hinv]; exact hτ) hS hS0 (by positivity)
          _ = M * sc.T ^ (-9 : ℝ) := by
              rw [mul_assoc]
              congr 1
              calc sc.T ^ (-10 : ℝ) * sc.T = sc.T ^ (-10 : ℝ) * sc.T ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = sc.T ^ (-9 : ℝ) := by rw [← Real.rpow_add valuation_subring_integral]; norm_num
          _ ≤ M * sc.T ^ (-15 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)) omega1_relation
      have e2_intertwining : sieve_decay_power sc 1 ^ 2 = sc.T ^ (41 / 6 : ℝ) * sc.T ^ (-15 / 2 : ℝ) := by
        unfold sieve_decay_power
        rw [← Real.rpow_mul_natCast valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]
        norm_num
      have h_det_norm_lower_bound : (256 : ℝ) ≤ sc.T ^ (41 / 6 : ℝ) := by
        calc (256 : ℝ) ≤ sc.T := le_trans (by norm_num) cumulative_implication
          _ = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (41 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      have hp : 0 ≤ sc.T ^ (-15 / 2 : ℝ) := by positivity
      rw [e2_intertwining]
      have hMp : 0 ≤ M * sc.T ^ (-15 / 2 : ℝ) := mul_nonneg omega1_relation hp
      nlinarith [mul_le_mul_of_nonneg_right h_det_norm_lower_bound hMp]
  unfold sqrt_three_tau_power_plus_tau_h
  have h_size_bound : (8 : ℝ) = √64 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h_size_bound, ← Real.sqrt_mul (by norm_num)]
  calc √(64 * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) ≤ √(sieve_decay_power sc 1 ^ 2 * M) := Real.sqrt_le_sqrt hinner
    _ = sieve_decay_power sc 1 * √M := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he0]

theorem parameter_reduction_with_error (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} (hp : ∀ α m μ, p' α m μ ≤ p α m μ)
    (hU : U ≤ sc.T ^ (1 / 1000 : ℝ)) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)) ∧ Nonempty (w.field_sieve_data sc (Q α) (p' α)))
    (h : lwe_rounding_error_bound sc p y lo U δ) : lwe_rounding_error_bound sc p' y lo (U - 5 * Real.log sc.T) (2 * δ + sieve_decay_level3 sc) := by

  classical
  intro Q _ hQq h_one_le_gr J'
  set T := sc.T with ht_def
  have cumulative_implication : (10 : ℝ) ^ 4 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by norm_num) cumulative_implication
  have analytic_approx : 1 ≤ T := le_trans (by norm_num) cumulative_implication
  have h_log_abs_norm : 0 ≤ Real.log T := Real.log_nonneg analytic_approx
  have h_log_two_nonneg : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h_finrank_bound_4 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one T
  have q_pos_3 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm1 : ∀ α, 1 ≤ (Q α : ℝ) * T ^ 4 := fun α =>
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      (one_le_pow₀ analytic_approx)
  let Q₀ : σ → ℕ := fun α => ⌈(Q α : ℝ) * T ^ 4⌉₊
  have h_ceil_bound_14 : ∀ α, (Q α : ℝ) * T ^ 4 ≤ Q₀ α := fun α => Nat.le_ceil _
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨by
    have : (0 : ℝ) < Q₀ α := lt_of_lt_of_le (by linarith [hm1 α]) (h_ceil_bound_14 α)
    exact_mod_cast this.ne'⟩
  have h_mono_bound : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (q_pos_3 α).le (one_le_pow₀ analytic_approx)) (h_ceil_bound_14 α)
  have log_le_u : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    have bound_monotone_exponent : (Q₀ α : ℝ) ≤ 2 * ((Q α : ℝ) * T ^ 4) := by
      have := (Nat.ceil_lt_add_one (by linarith [hm1 α] : (0 : ℝ) ≤ (Q α : ℝ) * T ^ 4)).le
      linarith [hm1 α]
    calc Real.log (Q₀ α) ≤ Real.log (2 * ((Q α : ℝ) * T ^ 4)) :=
          Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) bound_monotone_exponent
      _ = Real.log 2 + (Real.log (Q α) + 4 * Real.log T) := by
          rw [Real.log_mul (by norm_num) (mul_pos (q_pos_3 α) (pow_pos valuation_subring_integral 4)).ne',
            Real.log_mul (q_pos_3 α).ne' (pow_pos valuation_subring_integral 4).ne',
            Real.log_pow]
          push_cast
          ring
      _ ≤ U := by linarith [(h_one_le_gr α).2]
  have log_lower_bound_3 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_one_le_gr α).1.trans (Real.log_le_log (q_pos_3 α) (h_mono_bound α))
  have h_q_times_pow_le : ∀ α, (q α : ℝ) * T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (h_mono_bound α)
  have h_log_bound : ∀ α, Real.log (Q₀ α) ≤ T ^ (1 / 1000 : ℝ) := fun α => (log_le_u α).trans hU
  have h_pow_le_5 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [(h_one_le_gr α).2]
  have J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (p' α) := fun α =>
    Classical.choice (hex Q₀ h_q_times_pow_le (fun α => ⟨log_lower_bound_3 α, log_le_u α⟩) α).2
  have is_isomorphism_data : ∀ α, w.field_sieve_data sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQq (fun α => ⟨(h_one_le_gr α).1, h_pow_le_5 α⟩) α).1
  have h₂ := h Q hQq (fun α => ⟨(h_one_le_gr α).1, h_pow_le_5 α⟩) is_isomorphism_data
  have h₁ : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (is_isomorphism_data α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (Real.sqrt (∑ _α : σ, sieve_decay_power sc 1 ^ 2)) :=
    spectral_character_approximation.matrix_word_data.le_pi_root_sum_square fun α => l2_comparison_between_families (hp α) (J₀ α) (is_isomorphism_data α) (h_ceil_bound_14 α) hT (h_log_bound α)
  set M : ℝ := (Fintype.card σ : ℝ) with matrix_def_proof
  set S : ℝ := ∑ α, Real.log (Q₀ α) with h_s_def_2
  set τ : ℝ := ∑ α, (q α : ℝ) / Q α with tau_def_proof
  have omega1_relation : 0 ≤ M := Nat.cast_nonneg _
  have h_le_submodule : M ≤ T := hσ.trans h_finrank_bound_4
  have h_mem_3 : ∀ α, (q α : ℝ) / Q α ≤ (T ^ 10)⁻¹ := fun α => by
    rw [div_le_iff₀ (q_pos_3 α), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQq α
  have g_nonzero_tau : 0 ≤ τ := Finset.sum_nonneg fun α _ => by positivity
  have h_extra_25 : τ ≤ M * (T ^ 10)⁻¹ := by
    calc τ ≤ ∑ _α : σ, (T ^ 10)⁻¹ := Finset.sum_le_sum fun α _ => h_mem_3 α
      _ = M * (T ^ 10)⁻¹ := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : τ ≤ 1 := by
    refine h_extra_25.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc M ≤ T := h_le_submodule
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
  have hST : S ≤ T := by
    calc S ≤ ∑ _α : σ, T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_bound α
      _ = M * T ^ (1 / 1000 : ℝ) := by simp [M, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add valuation_subring_integral]; norm_num
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one T
  have infimum_related_value := product_equidistribution_bound hT hσ h_log_bound J₀ (S := S) le_rfl
  have h_factorization_6 := associativity_failure_cardinality_bound (Q := Q₀) (q := Q) (p := q)
  have hc := spectral_character_approximation.matrix_word_data.le_composition_bound (act := zmod_shift_add) (box_pair_partial_map := zmod_shift_add) (zmod_shift_add_2 := zmod_shift_add) h₁ h₂
    (fun d => (Equiv.addRight (fun α => (((d α).val : ℕ) : ZMod (Q₀ α)))).bijective) g_nonzero_tau hτ1
    (by
      convert h_factorization_6 using 3
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) infimum_related_value
  have hq4 : ∀ α, (q α : ℝ) * T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (by positivity)) (hQq α)
  have h_power_ineq_6 : M = 0 ∨ 1 ≤ M := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · left; simp [M, h0]
    · right
      show (1 : ℝ) ≤ (Fintype.card σ : ℝ)
      exact_mod_cast h0
  have hk := eight_times_bound hT h_power_ineq_6 g_nonzero_tau h_extra_25 hS0 hST
  have he0 : 0 ≤ sieve_decay_power sc 1 := by unfold sieve_decay_power; positivity
  have hsq : Real.sqrt (∑ _α : σ, sieve_decay_power sc 1 ^ 2) = sieve_decay_power sc 1 * √M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul omega1_relation, Real.sqrt_sq he0,
      mul_comm]
  have h₀ : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y
      ((2 * δ + 4 * sieve_decay_power sc 1) * √M) := by
    refine spectral_character_approximation.matrix_word_data.le_monotone_in_delta hc ?_
    rw [hsq]
    nlinarith [hk]
  have hd := spectral_character_approximation.zmod_equidistribution_main.action_transfer_le_property hT hσ y h_log_bound J₀ h₀ hq4 h_ceil_bound_14 J'
  refine spectral_character_approximation.matrix_word_data.le_monotone_in_delta hd ?_
  have reduction_coordinate_height_dichotomy := six_times_lower_bound_le_width hT
  have b_mem_m : 0 ≤ √M := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy b_mem_m]

end spectral_character_approximation.zmod_equidistribution_main
