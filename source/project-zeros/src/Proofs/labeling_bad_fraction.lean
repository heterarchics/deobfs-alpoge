module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field

theorem labeling_existence_with_bad_fraction {Y Λ : Type} [Fintype Y] [DecidableEq Λ] [Nonempty Λ] (lam : Y → Λ) (good : Λ → Prop)
    [DecidablePred good] {s : ℕ} (hs : 1 ≤ s) {omega_scaled β : ℝ} (hsa : (s : ℝ) ≤ omega_scaled)
    (last_component_7 : ∀ l, good l → s ≤ (Finset.univ.filter fun y => lam y = l).card ∧
      (((Finset.univ.filter fun y => lam y = l).card : ℕ) : ℝ) ≤ omega_scaled)
    (ht_result : (((Finset.univ.filter fun y => ¬ good (lam y)).card : ℕ) : ℝ) ≤ β * Fintype.card Y) :
    ∃ (h : Y → ℕ) (i : Λ → ℕ) (j : ℕ → Λ),
      (∃ e : Y ≃ Fin (Fintype.card Y), ∀ y, h y = (e y : ℕ) / s) ∧
      (((Finset.univ.filter fun y => ¬ (good (lam y) ∧ j (h y) = lam y ∧ i (lam y) = h y)).card : ℕ) : ℝ) ≤
        (β + (1 - s / omega_scaled)) * Fintype.card Y := by
  classical
  have hT : ∀ l, ∃ t : Finset Y, (∀ y ∈ t, good l ∧ lam y = l) ∧ (good l → t.card = s) := by
    intro l
    by_cases hl : good l
    · obtain ⟨t, ht⟩ := Finset.powersetCard_nonempty.mpr (last_component_7 l hl).1
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t, fun y hy => ⟨hl, ?_⟩, fun _ => ht.2⟩
      exact (Finset.mem_filter.1 (ht.1 hy)).2
    · exact ⟨∅, by simp, fun h => absurd h hl⟩
  choose T sub_mem_span hTcard using hT
  obtain ⟨gaussian_summability_and_fourier_approximation, h_q_2⟩ : ∃ gaussian_summability_and_fourier_approximation : Finset Λ, ∀ l, l ∈ gaussian_summability_and_fourier_approximation ↔ good l ∧ ∃ y, lam y = l :=
    ⟨(Finset.univ.image lam).filter good, fun l => by simp [and_comm]⟩
  obtain ⟨k, ⟨gb_result⟩⟩ : ∃ k, Nonempty (gaussian_summability_and_fourier_approximation ≃ Fin k) := ⟨_, ⟨gaussian_summability_and_fourier_approximation.equivFin⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Y → Prop, ∀ y, p y ↔ y ∈ T (lam y) := ⟨_, fun _ => Iff.rfl⟩
  have h_good_lam : ∀ y, p y → good (lam y) := fun y hy => (sub_mem_span _ y ((hp y).1 hy)).1
  have h_left_inverse : ∀ y, p y → lam y ∈ gaussian_summability_and_fourier_approximation := fun y hy => (h_q_2 _).2 ⟨h_good_lam y hy, y, rfl⟩
  let f : {y // p y} → gaussian_summability_and_fourier_approximation := fun y => ⟨lam y.1, h_left_inverse y.1 y.2⟩
  have hfc : ∀ g : gaussian_summability_and_fourier_approximation, Fintype.card {a : {y // p y} // f a = g} = s := by
    intro g
    have hg : good g.1 := ((h_q_2 _).1 g.2).1
    rw [← hTcard g.1 hg, ← Fintype.card_coe (T g.1)]
    refine Fintype.card_congr
      { toFun := fun a => ⟨a.1.1, ?_⟩
        invFun := fun y => ⟨⟨y.1, ?_⟩, ?_⟩
        left_inv := fun a => rfl
        right_inv := fun y => rfl }
    · have h1 : a.1.1 ∈ T (lam a.1.1) := (hp _).1 a.1.2
      have h2 : lam a.1.1 = g.1 := congrArg Subtype.val a.2
      rwa [h2] at h1
    · rw [hp, (sub_mem_span _ _ y.2).2]; exact y.2
    · exact Subtype.ext (sub_mem_span _ _ y.2).2
  obtain ⟨nonvanishing_product_lambda_action_and_filtration, h_ramification_bound⟩ : ∃ nonvanishing_product_lambda_action_and_filtration : {y // p y} ≃ Fin k × Fin s, ∀ y, (nonvanishing_product_lambda_action_and_filtration y).1 = gb_result (f y) :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun g => Fintype.equivFinOfCardEq (hfc g)).trans
        ((Equiv.sigmaEquivProd gaussian_summability_and_fourier_approximation (Fin s)).trans (Equiv.prodCongr gb_result (Equiv.refl _)))),
      fun y => rfl⟩
  have next_witness : Fintype.card {y // p y} = k * s := by
    rw [Fintype.card_congr nonvanishing_product_lambda_action_and_filtration, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard : k * s + Fintype.card {y // ¬ p y} = Fintype.card Y := by
    have := Fintype.card_congr (Equiv.sumCompl p)
    rw [Fintype.card_sum, next_witness] at this
    exact this
  let e : Y ≃ Fin (Fintype.card Y) :=
    (Equiv.sumCompl p).symm.trans
      ((Equiv.sumCongr (nonvanishing_product_lambda_action_and_filtration.trans finProdFinEquiv) (Fintype.equivFin {y // ¬ p y})).trans
        (finSumFinEquiv.trans (finCongr hcard)))
  have he : ∀ y (hy : p y), (e y : ℕ) = (nonvanishing_product_lambda_action_and_filtration ⟨y, hy⟩).2 + s * (nonvanishing_product_lambda_action_and_filtration ⟨y, hy⟩).1 := by
    intro y hy
    simp [e, Equiv.sumCompl_symm_apply_of_pos hy, finSumFinEquiv_apply_left]
  have log_height_division_bound : ∀ y (hy : p y), (e y : ℕ) / s = gb_result ⟨lam y, h_left_inverse y hy⟩ := by
    intro y hy
    rw [he y hy, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (nonvanishing_product_lambda_action_and_filtration ⟨y, hy⟩).2.2, zero_add,
      h_ramification_bound]
  refine ⟨fun y => (e y : ℕ) / s,
    fun l => if hl : l ∈ gaussian_summability_and_fourier_approximation then ((gb_result ⟨l, hl⟩ : Fin k) : ℕ) else 0,
    fun n => if hn : n < k then ((gb_result.symm ⟨n, hn⟩ : gaussian_summability_and_fourier_approximation) : Λ) else Classical.arbitrary Λ,
    ⟨e, fun y => rfl⟩, ?_⟩
  have hsub : (Finset.univ.filter fun y => ¬ (good (lam y) ∧
      (fun n => if hn : n < k then ((gb_result.symm ⟨n, hn⟩ : gaussian_summability_and_fourier_approximation) : Λ) else Classical.arbitrary Λ)
        ((fun y => (e y : ℕ) / s) y) = lam y ∧
      (fun l => if hl : l ∈ gaussian_summability_and_fourier_approximation then ((gb_result ⟨l, hl⟩ : Fin k) : ℕ) else 0) (lam y) =
        (fun y => (e y : ℕ) / s) y)) ⊆ Finset.univ.filter fun y => ¬ p y := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, fun hpy => hy.2 ⟨h_good_lam y hpy, ?_, ?_⟩⟩
    · simp only [log_height_division_bound y hpy, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply]
    · simp only [log_height_division_bound y hpy, dif_pos (h_left_inverse y hpy)]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) ?_
  rw [← Fintype.card_subtype]
  have cone_satisfaction : ((Finset.univ.filter fun y => good (lam y)).card : ℝ) ≤ k * omega_scaled := by
    have h1 : (Finset.univ.filter fun y => good (lam y)).card =
        ∑ l ∈ gaussian_summability_and_fourier_approximation, ((Finset.univ.filter fun y => good (lam y)).filter fun y => lam y = l).card := by
      refine Finset.card_eq_sum_card_fiberwise fun y hy => (h_q_2 _).2 ⟨(Finset.mem_filter.1 hy).2, y, rfl⟩
    have h2 : ∀ l ∈ gaussian_summability_and_fourier_approximation, (((Finset.univ.filter fun y => good (lam y)).filter fun y => lam y = l).card : ℝ)
        ≤ omega_scaled := by
      intro l hl
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (last_component_7 l ((h_q_2 l).1 hl).1).2
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, hy.2⟩
    rw [h1, Nat.cast_sum]
    have hk : gaussian_summability_and_fourier_approximation.card = k := by simpa using Fintype.card_congr gb_result
    calc ∑ l ∈ gaussian_summability_and_fourier_approximation, (((Finset.univ.filter fun y => good (lam y)).filter fun y => lam y = l).card : ℝ)
        ≤ ∑ _l ∈ gaussian_summability_and_fourier_approximation, omega_scaled := Finset.sum_le_sum h2
      _ = k * omega_scaled := by rw [Finset.sum_const, nsmul_eq_mul, hk]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y => good (lam y))
  rw [Finset.card_univ] at hsplit
  have hN : ((k * s : ℕ) : ℝ) + (Fintype.card {y // ¬ p y} : ℝ) = Fintype.card Y := by
    exact_mod_cast hcard
  have h_param_bound_8 : ((Finset.univ.filter fun y => good (lam y)).card : ℝ) +
      ((Finset.univ.filter fun y => ¬ good (lam y)).card : ℝ) = Fintype.card Y := by
    exact_mod_cast hsplit
  have ha : 0 < omega_scaled := lt_of_lt_of_le (by exact_mod_cast hs) hsa
  have zero_character_bounded_denominator : 0 ≤ (s : ℝ) / omega_scaled := div_nonneg (Nat.cast_nonneg _) ha.le
  have integral_valued_implies_bounded_denominator : (s : ℝ) / omega_scaled ≤ 1 := (div_le_one ha).2 hsa
  have hqa : (s : ℝ) / omega_scaled * omega_scaled = s := div_mul_cancel₀ _ ha.ne'
  have hB0 : (0 : ℝ) ≤ ((Finset.univ.filter fun y => ¬ good (lam y)).card : ℝ) := Nat.cast_nonneg _
  push_cast at hN
  nlinarith [mul_le_mul_of_nonneg_left cone_satisfaction zero_character_bounded_denominator, mul_le_of_le_one_left hB0 integral_valued_implies_bounded_denominator]

end additive_combinatorics_sieve.Field
