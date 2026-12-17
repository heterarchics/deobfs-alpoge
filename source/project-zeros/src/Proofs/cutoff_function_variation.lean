module

public import Proofs.weighted_grid_sum_defs

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds.weighted_sum_exponential_bounds

open MeasureTheory

namespace cutoff_function_variation

theorem variation_bound_by_difference_of_bounded_monotone {f M₁ M₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hf : ∀ u, f u = M₁ u - M₂ u)
    (h₁ : Monotone M₁) (h₂ : Monotone M₂) (h_mul_le_max : ∀ u, 0 ≤ M₁ u) (h_upper_bound_13 : ∀ u, M₁ u ≤ B₁)
    (h_mul_le_max_2 : ∀ u, 0 ≤ M₂ u) (h_entropy_subadd : ∀ u, M₂ u ≤ B₂) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal (B₁ + B₂) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  have h_tau_eq : ∀ i, 0 ≤ (M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    linarith
  have log_height_bound : ∀ i, edist (f (u (i + 1))) (f (u i)) ≤
      ENNReal.ofReal ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i))) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    rw [edist_dist, Real.dist_eq, hf, hf]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    constructor <;> linarith
  have e1 := Finset.sum_range_sub (fun i => M₁ (u i)) n
  have e2 := Finset.sum_range_sub (fun i => M₂ (u i)) n
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i))) :=
        Finset.sum_le_sum fun i _ => log_height_bound i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
          ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => h_tau_eq i).symm
    _ ≤ ENNReal.ofReal (B₁ + B₂) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_add_distrib, e1, e2]
        linarith [h_mul_le_max (u 0), h_upper_bound_13 (u n), h_mul_le_max_2 (u 0), h_entropy_subadd (u n)]

noncomputable def nat_cast_shift (T u : ℝ) : ℝ := if T ≤ u then 1 else 0

noncomputable def ramp_sum_definition (η T u : ℝ) : ℝ :=
  if u < T then 0 else if u < T + η then 1 - Real.exp (-((u - T) / 2)) else 1 - Real.exp (-(η / 2))

theorem step_function_monotone_cutoff_function_variation (T : ℝ) : Monotone (nat_cast_shift T) := by
  intro x y hxy
  unfold nat_cast_shift
  split_ifs <;> first | (exfalso; linarith) | norm_num

theorem nonneg_cutoff_function_variation_2 (T u : ℝ) : 0 ≤ nat_cast_shift T u := by
  unfold nat_cast_shift
  split_ifs <;> norm_num

theorem le_one_cutoff_function_variation (T u : ℝ) : nat_cast_shift T u ≤ 1 := by
  unfold nat_cast_shift
  split_ifs <;> norm_num

theorem monotone_cutoff_function_variation {η : ℝ} (hη : 0 ≤ η) (T : ℝ) : Monotone (ramp_sum_definition η T) := by
  intro x y hxy
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold ramp_sum_definition
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((y - T) / 2) ≤ 0 by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((x - T) / 2) by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -((y - T) / 2) ≤ -((x - T) / 2) by linarith); linarith)

theorem nonneg_cutoff_function_variation_3 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : 0 ≤ ramp_sum_definition η T u := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold ramp_sum_definition
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((u - T) / 2) ≤ 0 by linarith); linarith)

theorem four_quantities_bounded_by_4M {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : ramp_sum_definition η T u ≤ 1 - Real.exp (-(η / 2)) := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold ramp_sum_definition
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((u - T) / 2) by linarith); linarith)

theorem eq_comb_weighted_eval {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) :
    Real.exp (-((u - T) / 2)) * (if T ≤ u ∧ u < T + η then 1 else 0) =
      nat_cast_shift T u - ramp_sum_definition η T u - Real.exp (-(η / 2)) * nat_cast_shift (T + η) u := by
  unfold nat_cast_shift ramp_sum_definition
  by_cases h1 : u < T
  · rw [if_neg (fun h => absurd h.1 (not_le.mpr h1)), if_neg (not_le.mpr h1), if_pos h1,
      if_neg (show ¬ T + η ≤ u by intro h; linarith)]
    ring
  · by_cases h2 : u < T + η
    · rw [if_pos ⟨not_lt.mp h1, h2⟩, if_pos (not_lt.mp h1), if_neg h1, if_pos h2,
        if_neg (not_le.mpr h2)]
      ring
    · rw [if_neg (fun h => h2 h.2), if_pos (not_lt.mp h1), if_neg h1, if_neg h2,
        if_pos (not_lt.mp h2)]
      ring

theorem telescoping_sum_Ico {g : ℕ → ℝ} {m n : ℕ} (h : m ≤ n) :
    ∑ s ∈ Finset.Ico m n, (g s - g (s + 1)) = g m - g n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    ring

theorem finite_sum_expansion {η : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} {N : ℕ} (hN : ∀ k, N ≤ k → ψ k = 0)
    (s : ℕ) (u : ℝ) :
    stepped_function_value η ψ s u = ∑ k ∈ Finset.range N, ψ k *
      (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η then 1 else 0) := by
  unfold stepped_function_value
  by_cases hs : (s : ℝ) * η ≤ u
  · rw [if_pos hs]
    have hx : 0 ≤ (u - s * η) / η := div_nonneg (by linarith) hη.le
    have hiff : ∀ k : ℕ, (((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η) ↔
        k = ⌊(u - s * η) / η⌋₊ := by
      intro k
      rw [eq_comm, Nat.floor_eq_iff hx, le_div_iff₀ hη, div_lt_iff₀ hη]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hN _ (not_lt.mp hk)
  · rw [if_neg hs]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    · ring
    rintro ⟨h1, -⟩
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact hs (le_trans (by nlinarith) h1)

theorem as_Ico {η β a Δ : ℝ} (hη : 0 < η) (h_vanishing : η ≤ β) (h_beta_le_delta : 4 * β ≤ Δ)
    (ha : 0 ≤ a) :
    finset_grid_indices η β a Δ = Finset.Ico ⌈a / η⌉₊ (⌊(a + Δ - β - η) / η⌋₊ + 1) := by
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  ext s
  simp only [finset_grid_indices, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hη).mpr h1),
      Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hη).mpr (by linarith)))⟩
  · rintro ⟨h1, h2⟩
    have h_coeff_eq_5 : a ≤ (s : ℝ) * η := (div_le_iff₀ hη).mp (Nat.ceil_le.mp h1)
    have h2' : (s : ℝ) ≤ (a + Δ - β - η) / η := (Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp h2)
    rw [le_div_iff₀ hη] at h2'
    have h3 : (s : ℝ) ≤ (a + Δ) / η := by
      rw [le_div_iff₀ hη]
      linarith
    exact ⟨Nat.lt_succ_of_le (Nat.cast_le.mp (h3.trans (Nat.le_ceil _))), h_coeff_eq_5, by linarith⟩

end cutoff_function_variation

open cutoff_function_variation in
theorem eVariation_bound {η β a Δ : ℝ} (hη : 0 < η) (h_vanishing : η ≤ β) (h_beta_le_delta : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (psi_zero_eq : ∀ k, 0 ≤ ψ k)
    (h_vanish_3 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    eVariationOn (weighted_exp_sum_over_grid η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * partial_sum_up_to_beta η β ψ) := by
  set N := ⌊β / η⌋₊ + 1 with card_def_x
  have hN : ∀ k, N ≤ k → ψ k = 0 := by
    intro k hk
    apply h_vanish_3
    have h1 : β / η < (N : ℝ) := by
      rw [card_def_x, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have h2 : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    rw [div_lt_iff₀ hη] at h1
    nlinarith
  set s0 := ⌈a / η⌉₊ with hs0
  set s2 := ⌊(a + Δ - β - η) / η⌋₊ + 1 with pfaffian_as_determinant_of_submatrix
  set S := finset_grid_indices η β a Δ with h_s_def_2
  have hS : S = Finset.Ico s0 s2 := as_Ico hη h_vanishing h_beta_le_delta ha
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  have e0_e2_identity : s0 ≤ s2 := by
    refine (Nat.ceil_le_floor_add_one _).trans (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have card_cone_eta_le_s : (S.card : ℝ) * η ≤ Δ := by
    rw [hS, Nat.card_Ico, Nat.cast_sub e0_e2_identity]
    have e1 : (⌊(a + Δ - β - η) / η⌋₊ : ℝ) * η ≤ a + Δ - β - η := by
      have := Nat.floor_le hx
      rwa [le_div_iff₀ hη] at this
    have e2 : a ≤ (s0 : ℝ) * η := by
      have := Nat.le_ceil (a / η)
      rwa [div_le_iff₀ hη] at this
    rw [pfaffian_as_determinant_of_submatrix, Nat.cast_add, Nat.cast_one]
    nlinarith
  set q := Real.exp (-(η / 2)) with hq_def
  have integral_valued_implies_bounded_denominator : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have norm_inv_two_rat_le_one : 1 - q ≤ η / 2 := by linarith [Real.add_one_le_exp (-(η / 2))]
  have q_in_set : (1 - q) * S.card ≤ 1 := by
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = ψ k * Real.exp (-((k : ℝ) * η / 2)) := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ k, 0 ≤ c k := fun k => by rw [hc]; exact mul_nonneg (psi_zero_eq k) (Real.exp_pos _).le
  have h_witt_coeff : ∀ k, c k ≤ ψ k := fun k => by
    rw [hc]
    have : Real.exp (-((k : ℝ) * η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith)
    nlinarith [psi_zero_eq k]
  obtain ⟨M₁, hM₁⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (nat_cast_shift (((s0 : ℝ) + k) * η) u + (1 - q) * ∑ s ∈ S, nat_cast_shift (((s : ℝ) + k) * η + η) u) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (nat_cast_shift (((s2 : ℝ) + k) * η) u + ∑ s ∈ S, ramp_sum_definition η (((s : ℝ) + k) * η) u) :=
    ⟨_, fun _ => rfl⟩
  have fiber_product_construction : ∀ u, weighted_exp_sum_over_grid η β a Δ ψ u = M₁ u - M₂ u := by
    intro u
    have h1 : weighted_exp_sum_over_grid η β a Δ ψ u = ∑ k ∈ Finset.range N, c k * ∑ s ∈ S,
        (nat_cast_shift (((s : ℝ) + k) * η) u - ramp_sum_definition η (((s : ℝ) + k) * η) u -
          q * nat_cast_shift (((s : ℝ) + k) * η + η) u) := by
      rw [weighted_exp_sum_over_grid, Finset.mul_sum]
      simp_rw [finite_sum_expansion hη hN, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hq_def, ← eq_comb_weighted_eval hη.le, hc]
      have e : Real.exp (-(u / 2)) * Real.exp ((s : ℝ) * η / 2) =
          Real.exp (-((k : ℝ) * η / 2)) * Real.exp (-((u - ((s : ℝ) + k) * η) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      linear_combination (ψ k * (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η
        then (1 : ℝ) else 0)) * e
    rw [h1, hM₁, hM₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub]
    congr 1
    have ht := telescoping_sum_Ico (g := fun s : ℕ => nat_cast_shift (((s : ℝ) + k) * η) u) e0_e2_identity
    simp only [Nat.cast_add, Nat.cast_one] at ht
    have h_telescope_result : ∑ s ∈ S, (nat_cast_shift (((s : ℝ) + k) * η) u - nat_cast_shift (((s : ℝ) + k) * η + η) u) =
        nat_cast_shift (((s0 : ℝ) + k) * η) u - nat_cast_shift (((s2 : ℝ) + k) * η) u := by
      rw [← ht, hS]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show ((s : ℝ) + k) * η + η = ((s : ℝ) + 1 + k) * η by ring]
    have e : ∀ s : ℕ, nat_cast_shift (((s : ℝ) + k) * η) u - ramp_sum_definition η (((s : ℝ) + k) * η) u -
        q * nat_cast_shift (((s : ℝ) + k) * η + η) u =
        (nat_cast_shift (((s : ℝ) + k) * η) u - nat_cast_shift (((s : ℝ) + k) * η + η) u) +
          (1 - q) * nat_cast_shift (((s : ℝ) + k) * η + η) u - ramp_sum_definition η (((s : ℝ) + k) * η) u :=
      fun s => by ring
    rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      h_telescope_result, ← Finset.mul_sum]
    ring
  have h_inner_prod_bound : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, nat_cast_shift (((s : ℝ) + k) * η + η) u ≤ S.card := fun u k =>
    (Finset.sum_le_sum fun s _ => le_one_cutoff_function_variation _ u).trans (by simp)
  have h_smoothed_sum_bound : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, ramp_sum_definition η (((s : ℝ) + k) * η) u ≤ (1 - q) * S.card :=
    fun u k => (Finset.sum_le_sum fun s _ => four_quantities_bounded_by_4M hη.le _ u).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hB : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) +
      ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤ 4 * partial_sum_up_to_beta η β ψ := by
    have hle : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤
        ∑ k ∈ Finset.range N, ψ k * 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul (h_witt_coeff k) (by linarith) (by nlinarith [integral_valued_implies_bounded_denominator,
        (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]) (psi_zero_eq k)
    rw [← Finset.sum_mul (Finset.range N) ψ 2] at hle
    rw [partial_sum_up_to_beta, ← card_def_x]
    linarith
  refine (variation_bound_by_difference_of_bounded_monotone fiber_product_construction ?_ ?_ ?_ ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal hB)
  · intro x y hxy
    rw [hM₁, hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (step_function_monotone_cutoff_function_variation _ hxy) (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ => step_function_monotone_cutoff_function_variation _ hxy) (by linarith))) (hc0 k)
  · intro x y hxy
    rw [hM₂, hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (step_function_monotone_cutoff_function_variation _ hxy) (Finset.sum_le_sum fun s _ => monotone_cutoff_function_variation hη.le _ hxy)) (hc0 k)
  · intro u
    rw [hM₁]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (nonneg_cutoff_function_variation_2 _ _)
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun s _ => nonneg_cutoff_function_variation_2 _ _)))
  · intro u
    rw [hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (add_le_add (le_one_cutoff_function_variation _ _)
      (mul_le_mul_of_nonneg_left (h_inner_prod_bound u k) (by linarith))) (hc0 k)
  · intro u
    rw [hM₂]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (nonneg_cutoff_function_variation_2 _ _)
      (Finset.sum_nonneg fun s _ => nonneg_cutoff_function_variation_3 hη.le _ _))
  · intro u
    rw [hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (le_one_cutoff_function_variation _ _) (h_smoothed_sum_bound u k)) (hc0 k)

end spectral_character_approximation.bump_function_integral_bounds.weighted_sum_exponential_bounds
