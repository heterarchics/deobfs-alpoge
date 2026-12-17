module
public import Proofs.lattice_sieve_indicator
public import Proofs.lattice_sieve_main
public import Proofs.l2_tower_comparison_bound
import Proofs.free_lattice_independence
import Proofs.independence_measure_action
import Proofs.weighted_sum_step_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter


private theorem zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift {n : ℕ} [NeZero n] (a : ZMod n) (v : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card ≤ v := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · exact fun c hc => by simpa using hc
    · exact fun b hb => by simpa using hb
    · exact fun c _ => by simp
    · exact fun b _ => by simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card
      ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ v := by
        rw [Nat.card_Ico]
        omega

private theorem zmod_equiv_cocycle_bound {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (boolean_component_weight : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · exact fun x hx => by simpa using hx
    · exact fun x hx => by simpa using hx
    · exact fun x _ => by simp
    · exact fun x _ => by simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, boolean_component_weight]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem shift_bijective {κ m N N₁ : ℕ} {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} (D : is_norm_on_R2 κ m → ZMod N₁) :
    Function.Bijective fun x : lifted_state 𝓔 N => shift_modular (N₁ := N₁) x D :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight fun α => (((D α).val : ℕ) : ZMod N))).bijective

private theorem nested_encoding_composition {κ m N Q N₁ : ℕ} [NeZero Q] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    (x : lifted_state 𝓔 N) (d : is_norm_on_R2 κ m → ZMod Q) (d₁ : is_norm_on_R2 κ m → ZMod N₁)
    (h : ∀ α, (d α).val + (d₁ α).val < Q) :
    shift_modular (N₁ := Q) (shift_modular (N₁ := N₁) x d₁) d =
      shift_modular (N₁ := Q) x (fun α => zmod_equidistribution_main.zmod_add_from_other_mod Q N₁ (d α) (d₁ α)) := by
  refine Prod.ext rfl (funext fun α => ?_)
  have hα := h α
  have boolean_component_weight : (d α + (((d₁ α).val : ℕ) : ZMod Q)).val = (d α).val + (d₁ α).val := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hα),
      Nat.mod_eq_of_lt hα]
  simp only [shift_modular, zmod_shift_add, zmod_equidistribution_main.zmod_add_from_other_mod]
  rw [boolean_component_weight]
  push_cast
  ring

open Classical in
private theorem collision_count_bound {κ m N Q N₁ : ℕ} [NeZero N] [NeZero Q] [NeZero N₁] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ))
    {τ : ℝ} (hτ : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q) :
    ((Finset.univ.filter fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁) =>
        shift_modular (N₁ := Q) (shift_modular (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          shift_modular (N₁ := Q) p.1 (fun α => zmod_equidistribution_main.zmod_add_from_other_mod Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      τ * (Fintype.card (lifted_state 𝓔 N) * Fintype.card (is_norm_on_R2 κ m → ZMod Q) *
        Fintype.card (is_norm_on_R2 κ m → ZMod N₁)) := by
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  let S : is_norm_on_R2 κ m → Finset (lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => Q ≤ (p.2.1 β).val + (p.2.2 β).val
  have hS : ∀ β, Q * (S β).card ≤
      N₁ * Fintype.card (lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁)) :=
    fun β => zmod_equiv_cocycle_bound
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.addRight (Pi.single β c : is_norm_on_R2 κ m → ZMod Q)) (Equiv.refl _)))
      (fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁) => p.2.1 β)
      (fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁) => (p.2.2 β).val) N₁
      (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have card_seminorm_structure : Fintype.card (is_norm_on_R2 κ m) = κ * (m + 1) := by
    simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (lifted_state 𝓔 N) : ℝ) * Fintype.card (is_norm_on_R2 κ m → ZMod Q) *
      Fintype.card (is_norm_on_R2 κ m → ZMod N₁) =
      (Fintype.card (lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁)) : ℝ) := by
    push_cast [Fintype.card_prod]
    ring
  rw [hP]
  have hsum : Q * ∑ β, (S β).card ≤
      κ * (m + 1) * N₁ * Fintype.card (lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, Q * (S β).card
        ≤ ∑ _β : is_norm_on_R2 κ m, N₁ * Fintype.card (lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, card_seminorm_structure, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁) =>
        shift_modular (N₁ := Q) (shift_modular (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          shift_modular (N₁ := Q) p.1 (fun α => zmod_equidistribution_main.zmod_add_from_other_mod Q N₁ (p.2.1 α) (p.2.2 α))).card ≤
      ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra kernel_nonzero_2
    simp only [not_exists, not_le] at kernel_nonzero_2
    exact hp (nested_encoding_composition p.1 p.2.1 p.2.2 kernel_nonzero_2)
  have log_bound_8 : (Q : ℝ) * ((Finset.univ.filter
        fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁) =>
          shift_modular (N₁ := Q) (shift_modular (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
            shift_modular (N₁ := Q) p.1 (fun α => zmod_equidistribution_main.zmod_add_from_other_mod Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      ((κ * (m + 1) * N₁ : ℕ) : ℝ) *
        Fintype.card (lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left Q hcard).trans hsum
  have aeval_residual_eq := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod Q) × (is_norm_on_R2 κ m → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ hQ
  calc _ ≤ _ := log_bound_8
    _ ≤ _ := aeval_residual_eq
    _ = _ := by ring

private theorem indicator_sum_at_member (g : Parameters) (s : Finset ℕ) (c : ℕ → ℝ≥0) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.pairing_map i) :
    ∑ i' ∈ s, c i' * (g.pairing_map i').indicator 1 μ = if i ∈ s then c i else 0 := by
  have log_height_bound : ∀ i', c i' * (g.pairing_map i').indicator 1 μ = if i = i' then c i' else 0 := by
    intro i'
    by_cases h : i = i'
    · subst h
      simp [hμ]
    · have hn : μ ∉ g.pairing_map i' := fun h' => Set.disjoint_left.mp (g.disjoint_intervals h) hμ h'
      simp [h, hn]
  rw [Finset.sum_congr rfl (fun i' _ => log_height_bound i'), Finset.sum_ite_eq]

private theorem indicator_sum_vanishes_lattice_sieve_indicator_bounds (g : Parameters) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i ∈ s, μ ∉ g.pairing_map i) : ∑ i' ∈ s, c i' * (g.pairing_map i').indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [hμ i hi]

private theorem nonzero_indicator_sum_membership (g : Parameters) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (h : ∑ i' ∈ s, c i' * (g.pairing_map i').indicator 1 μ ≠ 0) : ∃ i ∈ s, μ ∈ g.pairing_map i := by
  by_contra kernel_nonzero_2
  push Not at kernel_nonzero_2
  exact h (indicator_sum_vanishes_lattice_sieve_indicator_bounds g s c kernel_nonzero_2)

private theorem expansion_as_indicator_sum (g : Parameters) {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 κ m) (j : ℕ) (μ : ℝ) :
    weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α j μ = ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound),
      (fun i => if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) i *
        (g.pairing_map i).indicator 1 μ := rfl

private theorem indicator_coefficient_bounded_by_one {κ m : ℕ} (i₀ i : ℕ) (α : is_norm_on_R2 κ m) (j : ℕ) :
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
  split_ifs
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · have h5 : (0 : ℝ≥0) < 5 * m := by positivity
      rw [div_le_one h5]
      have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
      exact this.trans (le_mul_of_one_le_left zero_le (by norm_num))
  · exact le_rfl
  · exact zero_le

private theorem construction_alpha_properties {g : Parameters} {i₀ kl uniform_zero_bound κ m : ℕ} (hK : i₀ + uniform_zero_bound ≤ g.K) (α : is_norm_on_R2 κ m) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop m (weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α) ∧ g.consistent_weighting (weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α) ∧ (∀ j μ, weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α j μ ≤ 1) ∧
      (∀ j μ, weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), μ ∈ g.pairing_map i) := by
  have hle : ∀ j μ, weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α j μ ≤ 1 := by
    intro j μ
    rw [expansion_as_indicator_sum]
    by_cases h : ∃ i, μ ∈ g.pairing_map i
    · obtain ⟨i, hi⟩ := h
      rw [indicator_sum_at_member g _ _ hi]
      by_cases hs : i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound)
      · simp only [hs, ↓reduceIte]
        exact indicator_coefficient_bounded_by_one i₀ i α j
      · simp only [hs, ↓reduceIte]
        exact zero_le
    · push Not at h
      rw [indicator_sum_vanishes_lattice_sieve_indicator_bounds g _ _ fun i _ => h i]
      exact zero_le
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    hle, fun j μ h => ?_⟩
  · unfold weighted_sum_indicator_sieve_approximation_main_theorems
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  · rw [expansion_as_indicator_sum, expansion_as_indicator_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_left ?_ _
    dsimp only
    split_ifs <;> first | (gcongr; omega) | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [expansion_as_indicator_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : m - (α.2 : ℕ) - j = 0 := by omega
    simp only [h0, Nat.cast_zero, zero_div]
    split_ifs <;> first | omega | simp
  · rw [expansion_as_indicator_sum, expansion_as_indicator_sum, indicator_sum_at_member g _ _ hμ, indicator_sum_at_member g _ _ hμ']
  · rw [expansion_as_indicator_sum]
    refine indicator_sum_vanishes_lattice_sieve_indicator_bounds g _ _ fun i hi => hμ i ?_
    rw [Finset.mem_Ico] at hi
    omega
  · rw [expansion_as_indicator_sum] at h
    exact nonzero_indicator_sum_membership g _ _ h

private theorem construction_row_properties {g : Parameters} {i₀ kl uniform_zero_bound m : ℕ} (hK : i₀ + uniform_zero_bound ≤ g.K) (row : ℕ) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop m (iterative_threshold_construction g i₀ kl uniform_zero_bound m m row) ∧ g.consistent_weighting (iterative_threshold_construction g i₀ kl uniform_zero_bound m m row) ∧
      (∀ j μ, iterative_threshold_construction g i₀ kl uniform_zero_bound m m row j μ ≤ 1) ∧
      (∀ j μ, iterative_threshold_construction g i₀ kl uniform_zero_bound m m row j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), μ ∈ g.pairing_map i) := by
  obtain ⟨h1, h2, h3⟩ := properties_lattice_sieve_indicator_bounds (kl := kl) (m := m) hK (n := m) le_rfl m row
  obtain ⟨-, -, height_zero_one_bound_2⟩ := indicator_properties_lattice_sieve_indicator_bounds (kl := kl) hK (n := m) (k := m) (row := row) le_rfl
  refine ⟨h1, h2, fun j μ => (h3 j μ).trans ?_, fun j μ h => ?_⟩
  · rcases height_zero_one_bound_2 j μ with h | h <;> rw [h]
    exact zero_le
  · have hs : indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ ≠ 0 := by
      intro h0
      exact h (le_antisymm ((h3 j μ).trans h0.le) zero_le)
    unfold indicator_sum_over_window at hs
    obtain ⟨i, hi, kernel_nonzero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply kernel_nonzero_2
    split_ifs <;> simp [hμ]

private theorem existence_intermediate_log_bounded_naturals {T : ℝ} (hT : 100 ≤ T)
    (sieve_card_bound : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {Q : ℕ} (h_log_height_nonneg_2 : 0 < Q)
    (hQ : Real.log Q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q' Q₂ : ℕ, 0 < Q' ∧ 0 < Q₂ ∧ (Q : ℝ) * T ^ 10 ≤ Q' ∧ (Q' : ℝ) * T ^ 10 ≤ Q₂ ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q' ∧ Real.log Q' ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
  set E := Real.exp (T ^ (1 / 2000 : ℝ)) with h_e_def_3
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have fourier_parity : 1 ≤ E := Real.one_le_exp (by positivity)
  have h_e_eq_zero : 0 < E := Real.exp_pos _
  have h_log_abs_norm : 0 ≤ Real.log T := Real.log_nonneg analytic_approx
  have sym_alg_map_eq : (Q : ℝ) ≤ E := by
    rw [← Real.exp_log (Nat.cast_pos.mpr h_log_height_nonneg_2)]
    exact Real.exp_le_exp.mpr hQ
  have t_plus_s1_ne : (100 : ℝ) ≤ T ^ 10 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h_t_le_sq : T ^ 20 = T ^ 10 * T ^ 10 := by ring
  have h_one_le_t_sq : T ^ 21 = T ^ 20 * T := by ring
  have hA : 0 ≤ E * T ^ 10 := by positivity
  have hB1 : 1 ≤ E * T ^ 21 := one_le_mul_of_one_le_of_one_le fourier_parity (one_le_pow₀ analytic_approx)
  set Q' := ⌈E * T ^ 10⌉₊ with h_q'_def
  set Q₂ := ⌊E * T ^ 21⌋₊ with q_two_def
  have e_t_pow_le_ceil : E * T ^ 10 ≤ Q' := Nat.le_ceil _
  have h_ceil_lt_2 : (Q' : ℝ) < E * T ^ 10 + 1 := Nat.ceil_lt_add_one hA
  have q_two_exists : E * T ^ 21 - 1 < Q₂ := Nat.sub_one_lt_floor _
  have q2_exists : (Q₂ : ℝ) ≤ E * T ^ 21 := Nat.floor_le (by linarith)
  have h_q_pos_2 : (0 : ℝ) < Q' := lt_of_lt_of_le (by positivity) e_t_pow_le_ceil
  have reduce_polynomial_identity_to_S : (Q' : ℝ) * T ^ 10 ≤ Q₂ := by
    have h1 : (Q' : ℝ) * T ^ 10 ≤ (E * T ^ 10 + 1) * T ^ 10 :=
      mul_le_mul_of_nonneg_right h_ceil_lt_2.le (by positivity)
    have h2 : T ^ 10 + 1 ≤ T ^ 20 := by nlinarith
    have h3 : T ^ 20 ≤ E * T ^ 20 * (T - 1) := by
      have : 1 ≤ E * (T - 1) := by nlinarith
      nlinarith [pow_pos valuation_subring_integral 20]
    have h4 : (E * T ^ 10 + 1) * T ^ 10 ≤ E * T ^ 21 - 1 := by
      rw [h_one_le_t_sq]
      nlinarith
    linarith
  have quadratic_form_bound_2 : (0 : ℝ) < Q₂ := by
    have : (0 : ℝ) < (Q' : ℝ) * T ^ 10 := by positivity
    linarith
  have q_prime_le_q_two : (Q' : ℝ) ≤ Q₂ := by
    have : (Q' : ℝ) ≤ (Q' : ℝ) * T ^ 10 := le_mul_of_one_le_right h_q_pos_2.le (by linarith)
    linarith
  have log_e_eq_bx : Real.log E = T ^ (1 / 2000 : ℝ) := Real.log_exp _
  have hlo : T ^ (1 / 2000 : ℝ) ≤ Real.log Q' := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2000 : ℝ) + 10 * Real.log T := by linarith
      _ = Real.log (E * T ^ 10) := by
        rw [Real.log_mul h_e_eq_zero.ne' (by positivity), log_e_eq_bx, Real.log_pow]
        push_cast
        ring
      _ ≤ Real.log Q' := Real.log_le_log (by positivity) e_t_pow_le_ceil
  have hhi : Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
    calc Real.log Q₂ ≤ Real.log (E * T ^ 21) := Real.log_le_log quadratic_form_bound_2 q2_exists
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul h_e_eq_zero.ne' (by positivity), log_e_eq_bx, Real.log_pow]
        push_cast
        ring
      _ ≤ _ := sieve_card_bound
  have hmono : Real.log Q' ≤ Real.log Q₂ := Real.log_le_log h_q_pos_2 q_prime_le_q_two
  exact ⟨Q', Q₂, by exact_mod_cast h_q_pos_2, by exact_mod_cast quadratic_form_bound_2,
    (mul_le_mul_of_nonneg_right sym_alg_map_eq (by positivity)).trans e_t_pow_le_ceil, reduce_polynomial_identity_to_S, hlo, hmono.trans hhi, hlo.trans hmono, hhi⟩

theorem main_approximation_bound_lattice_sieve_indicator_bounds : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {κ m N Q N₁ i₀ kl uniform_zero_bound : ℕ} [NeZero N]
    [NeZero Q] [NeZero N₁] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {ξ : approximation_data_field_sieve_construction w (lifted_state 𝓔 N)} {δ S Λ e τ : ℝ},
    zmod_equidistribution_main.sieve_condition sc → m ≤ sc.n → i₀ + uniform_zero_bound ≤ g.K →
    sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    zeta_root_condition w sc g i₀ kl uniform_zero_bound m Q →
    (N₁ : ℝ) * sc.T ^ c ≤ Q → Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (ζ₁ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc Q (iterative_threshold_construction g i₀ kl uniform_zero_bound m m α.2))
      (ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α)),
    (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₁ α)) → (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
    Le (shift_modular (𝓔 := 𝓔) (N₁ := Q)) ξ (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₁ α).toapproximation_data_field_sieve_construction)) δ →
    matrix_word_data.valuation_ordering_property ξ S Λ e → 0 ≤ τ → τ ≤ 1 → ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q →
    Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) ξ (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
      (2 * δ + 2 * (5 * m * (zmod_equidistribution_main.sieve_decay_power sc 2 * √((κ * (m + 1) : ℕ) : ℝ))) + e + Λ * sqrt_three_tau_power_plus_tau_h τ S) := by
  obtain ⟨c₀, hc₀⟩ := zmod_equidistribution_main.tower_comparison_bound
  refine ⟨c₀, ?_⟩
  intro w sc g κ m N Q N₁ i₀ kl uniform_zero_bound _ _ _ 𝓔 ξ δ S Λ e τ h_omega_tends_zero _ hK sieve_card_bound hsup h_val_integrality h_log_eq ζ₁ ζ hζ₁ hζ h₁ hM
    h_tau0_nonneg hτ₁ hτ
  obtain ⟨Q', Q₂, h_q_prime_pos_2, h_q2_pos, hQQ', q_prime_le_q_two, h_log_ratio, log_ratio_bound_snd, h_inv_sq_pos, h_last_2⟩ :=
    existence_intermediate_log_bounded_naturals sc.sc_T_lower_bound sieve_card_bound (NeZero.pos Q) h_log_eq
  have : NeZero Q' := ⟨h_q_prime_pos_2.ne'⟩
  have : NeZero Q₂ := ⟨h_q2_pos.ne'⟩
  have hper : ∀ α : is_norm_on_R2 κ m, Le (zmod_equidistribution_main.zmod_add_from_other_mod Q N₁) (ζ₁ α).toapproximation_data_field_sieve_construction (ζ α).toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 2) := by
    intro α
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication, ha4⟩ := construction_row_properties (kl := kl) (m := m) hK α.2
    obtain ⟨hb1, hb2, h_growth_bound_13, h_vanishing_lift⟩ := construction_alpha_properties (kl := kl) hK α
    have h_pair_9 := hsup _ imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer analytic_equiv_property_implication ha4
    have h_exists_bound_2 := hsup _ hb1 hb2 h_growth_bound_13 h_vanishing_lift
    exact hc₀ (bound_by_lattice_sieve_indicator_bounds α) (h_pair_9.1 Q' h_log_ratio log_ratio_bound_snd).some (h_exists_bound_2.1 Q' h_log_ratio log_ratio_bound_snd).some
      (h_pair_9.1 Q₂ h_inv_sq_pos h_last_2).some (hζ₁ α) (hζ α) h_val_integrality hQQ' q_prime_le_q_two h_last_2 log_ratio_bound_snd h_omega_tends_zero
  have hpi : Le (fun (a : is_norm_on_R2 κ m → ZMod Q) (d : is_norm_on_R2 κ m → ZMod N₁) α => zmod_equidistribution_main.zmod_add_from_other_mod Q N₁ (a α) (d α))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₁ α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
      (Real.sqrt (∑ _α : is_norm_on_R2 κ m, zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2)) :=
    matrix_word_data.le_pi_root_sum_square (act := fun _ => zmod_equidistribution_main.zmod_add_from_other_mod Q N₁) hper
  have hch : Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) ξ
      (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
      (2 * δ + 2 * (((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : is_norm_on_R2 κ m, zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2)) + e +
        Λ * sqrt_three_tau_power_plus_tau_h τ S) :=
    matrix_word_data.le_composition_bound (act := fun x d => shift_modular (N₁ := Q) x d)
      (box_pair_partial_map := fun (a : is_norm_on_R2 κ m → ZMod Q) (d : is_norm_on_R2 κ m → ZMod N₁) α => zmod_equidistribution_main.zmod_add_from_other_mod Q N₁ (a α) (d α))
      (zmod_shift_add_2 := fun x d => shift_modular (N₁ := N₁) x d) h₁ (matrix_word_data.smul_le_mono hpi (5 * m : ℝ≥0)) (fun D => shift_bijective (N := N) (𝓔 := 𝓔) D)
      h_tau0_nonneg hτ₁ (by convert collision_count_bound (N := N) 𝓔 hτ) hM
  have card_seminorm_structure : Fintype.card (is_norm_on_R2 κ m) = κ * (m + 1) := by
    simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  have h_sum_bound_3 : ((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : is_norm_on_R2 κ m, zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2) =
      5 * m * (zmod_equidistribution_main.sieve_decay_power sc 2 * √((κ * (m + 1) : ℕ) : ℝ)) := by
    have h0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _
    rw [Finset.sum_const, Finset.card_univ, card_seminorm_structure, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h0]
    push_cast
    ring
  rw [h_sum_bound_3] at hch
  exact hch

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds
