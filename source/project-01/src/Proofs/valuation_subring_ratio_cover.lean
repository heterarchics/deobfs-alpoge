import Mathlib

set_option autoImplicit false
namespace derivation_frame_existence.valuation_subring_ratio_cover

variable {K : Type} [Field K] {N s : ℕ}

def lift_coefficient_tuple (e : ℕ) (x : Fin N → K) (u : Fin s → K) : Set (Set K) :=
  (fun r : Fin N × Fin s => insert (x r.1 ^ e / u r.2) (Set.range fun i => x i / x r.1)) '' {r | x r.1 ≠ 0 ∧ u r.2 ≠ 0}

theorem ratio_set_finite (e : ℕ) (x : Fin N → K) (u : Fin s → K) : (lift_coefficient_tuple e x u).Finite := (Set.toFinite _).image _

theorem valuation_subring_division_criterion_valuation_subring_ratio_cover (O : ValuationSubring K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : 1 ≤ O.valuation (a / b) ↔ b / a ∈ O := by
  rw [← O.valuation_le_one_iff, ← inv_div a b, map_inv₀,
    inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (div_ne_zero ha hb)))]

theorem valuation_subring_membership_criterion_valuation_subring_ratio_cover (e : ℕ) (x : Fin N → K) (u : Fin s → K) (hx : x ≠ 0) (O : ValuationSubring K) :
    (∃ T ∈ lift_coefficient_tuple e x u, T ⊆ O) ↔ ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (u l / x b ^ e) := by
  constructor
  · rintro ⟨_, ⟨⟨b, l⟩, ⟨hb, hl⟩, rfl⟩, hT⟩ b' hb' -
    refine ⟨l, (valuation_subring_division_criterion_valuation_subring_ratio_cover O hl (pow_ne_zero e hb')).2 ?_⟩
    have h1 : x b ^ e / u l ∈ O := hT (Set.mem_insert _ _)
    have h2 : x b' / x b ∈ O := hT (Set.mem_insert_of_mem _ ⟨b', rfl⟩)
    have h3 : x b' ^ e / u l = (x b' / x b) ^ e * (x b ^ e / u l) := by
      rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero e hb)]
    rw [h3]
    exact mul_mem (pow_mem h2 e) h1
  · intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have : Nonempty (Fin N) := ⟨j⟩
    obtain ⟨b, hb⟩ := Finite.exists_max fun i => O.valuation (x i)
    have ratio_le_sum_cross : 0 < O.valuation (x b) := (zero_lt_iff.2 ((_root_.map_ne_zero _).2 hj)).trans_le (hb j)
    have h0 : x b ≠ 0 := (_root_.map_ne_zero _).1 ratio_le_sum_cross.ne'
    have h1 : ∀ i, x i / x b ∈ O := fun i => by
      rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ratio_le_sum_cross]
      exact hb i
    obtain ⟨l, hl⟩ := h b h0 h1
    have hu : u l ≠ 0 := by
      intro hu
      rw [hu, zero_div, map_zero] at hl
      exact not_lt.2 hl zero_lt_one
    refine ⟨_, ⟨(b, l), ⟨h0, hu⟩, rfl⟩, Set.insert_subset ((valuation_subring_division_criterion_valuation_subring_ratio_cover O hu (pow_ne_zero e h0)).1 hl) ?_⟩
    rintro _ ⟨i, rfl⟩
    exact h1 i

theorem empty_adjoin_is_algebraic {k L : Type} [Field k] [Field L] [Algebra k L] (t : Fin 0 → L) (y : L)
    (h : IsAlgebraic (IntermediateField.adjoin k (Set.range t)) y) : IsAlgebraic k y := by
  have : Algebra.IsAlgebraic k (IntermediateField.adjoin k (Set.range t)) :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨a, -⟩; exact a.elim0)
  exact h.restrictScalars k

end derivation_frame_existence.valuation_subring_ratio_cover
