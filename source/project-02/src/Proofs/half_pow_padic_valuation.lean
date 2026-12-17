import Proofs.nonarch_valuation_classes

noncomputable section

open scoped NNReal

namespace bounded_height_framework.scheme_height_bounds.binary_tree

namespace half_pow_nnat_and_p_adic_valuation

def half_pow_nnat (n : ℕ∞) : ℝ≥0 := if n = ⊤ then 0 else 2⁻¹ ^ n.toNat

lemma half_pow_nnat_add (m n : ℕ∞) : half_pow_nnat (m + n) = half_pow_nnat m * half_pow_nnat n := by
  induction m using ENat.recTopCoe with
  | top => simp [half_pow_nnat]
  | coe m =>
    induction n using ENat.recTopCoe with
    | top => simp [half_pow_nnat]
    | coe n =>
      simp only [half_pow_nnat, ← Nat.cast_add, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast,
        pow_add]

lemma half_pow_nnat_antitone : Antitone half_pow_nnat := by
  intro m n h
  induction n using ENat.recTopCoe with
  | top => simp [half_pow_nnat]
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [half_pow_nnat, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by exact_mod_cast h)

lemma half_pow_nnat_le_one (n : ℕ∞) : half_pow_nnat n ≤ 1 := by
  simpa [half_pow_nnat] using half_pow_nnat_antitone (zero_le : (0 : ℕ∞) ≤ n)

lemma half_pow_nnat_pos_of_ne_top {n : ℕ∞} (hn : n ≠ ⊤) : 0 < half_pow_nnat n := by
  simp [half_pow_nnat, hn]

lemma half_pow_nnat_strict_anti {m n : ℕ∞} (h : m < n) (hn : n ≠ ⊤) : half_pow_nnat n < half_pow_nnat m := by
  induction n using ENat.recTopCoe with
  | top => exact absurd rfl hn
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [half_pow_nnat, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by exact_mod_cast h)

def p_adic_valuation_nnreal {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) : Valuation R ℝ≥0 where
  toFun a := half_pow_nnat (emultiplicity p a)
  map_zero' := by simp [half_pow_nnat, emultiplicity_zero_right]
  map_one' := by simp [half_pow_nnat, emultiplicity_of_one_right hp.not_isUnit]
  map_mul' a b := by simp only [emultiplicity_mul hp, half_pow_nnat_add]
  map_add_le_max' a b := by
    refine (half_pow_nnat_antitone min_le_emultiplicity_add).trans ?_
    rcases le_total (emultiplicity p a) (emultiplicity p b) with h | h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_max_right _ _

lemma p_adic_valuation_apply {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) (a : R) :
    p_adic_valuation_nnreal hp a = half_pow_nnat (emultiplicity p a) := rfl

end half_pow_nnat_and_p_adic_valuation

open half_pow_nnat_and_p_adic_valuation in
theorem fraction_ring_valuation_separation_valuation_norm_height_bounds_3 : statement_i_alias := by
  intro R M _ _ _ _ _ _ c hc
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨p, hp, hlt⟩ : ∃ p : R, Prime p ∧ emultiplicity p a < emultiplicity p b := by
    by_contra! h
    obtain ⟨d, rfl⟩ := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le corollary_Q).2 h
    refine hc ⟨d, ?_⟩
    rw [map_mul, mul_div_cancel_left₀]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hfin : ∀ s : R, s ≠ 0 → emultiplicity p s ≠ ⊤ := fun s hs =>
    (emultiplicity_lt_top.2 (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hs)).ne
  have hS : nonZeroDivisors R ≤ (p_adic_valuation_nnreal hp).supp.primeCompl := by
    intro s hs
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, p_adic_valuation_apply]
    exact (half_pow_nnat_pos_of_ne_top (hfin s (nonZeroDivisors.ne_zero hs))).ne'
  refine ⟨(p_adic_valuation_nnreal hp).extendToLocalization hS M, fun x => ?_, ?_⟩
  · rw [Valuation.extendToLocalization_apply_map_apply, p_adic_valuation_apply]
    exact half_pow_nnat_le_one _
  · rw [map_div₀, Valuation.extendToLocalization_apply_map_apply,
      Valuation.extendToLocalization_apply_map_apply, p_adic_valuation_apply, p_adic_valuation_apply,
      one_lt_div (half_pow_nnat_pos_of_ne_top (hfin b corollary_Q))]
    exact half_pow_nnat_strict_anti hlt (hfin b corollary_Q)

end bounded_height_framework.scheme_height_bounds.binary_tree
