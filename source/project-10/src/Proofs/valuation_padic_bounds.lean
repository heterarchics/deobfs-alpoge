module
public import Proofs.local_embedding_valuation_approx

@[expose] public section

namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

section
variable {L : Type} [Field L] [NumberField L]

theorem valuation_of_coprime_nat_local_embedding_approximation {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {n : ℕ}
    (hn : ¬ q ∣ n) : w.valuation L (n : L) = 1 := by
  obtain ⟨a, b, hab⟩ : IsCoprime (q : ℤ) (n : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hw.1.coprime_iff_not_dvd.mpr hn)
  have hnot : (n : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (a : 𝓞 L) * (q : 𝓞 L) + (b : 𝓞 L) * (n : 𝓞 L) = 1 := by
      have := congrArg (Int.cast : ℤ → 𝓞 L) hab
      push_cast at this
      exact this
    rw [← h1]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw.2) (w.asIdeal.mul_mem_left _ hmem)
  have hle : w.valuation L (algebraMap (𝓞 L) L (n : 𝓞 L)) ≤ 1 := w.valuation_le_one _
  have hlt : ¬ w.valuation L (algebraMap (𝓞 L) L (n : 𝓞 L)) < 1 :=
    fun h => hnot ((w.valuation_lt_one_iff_mem _).mp h)
  rw [map_natCast] at hle hlt
  exact le_antisymm hle (not_lt.mp hlt)

theorem valuation_of_nat_via_padicValNat {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {n : ℕ} (hn : n ≠ 0) :
    w.valuation L (n : L) = w.valuation L (q : L) ^ padicValNat q n := by
  have element_decomposition : q ^ padicValNat q n * (n / q ^ padicValNat q n) = n := by
    rw [← Nat.factorization_def n hw.1]
    exact Nat.ordProj_mul_ordCompl_eq_self n q
  have hcop : Nat.Coprime q (n / q ^ padicValNat q n) := by
    rw [← Nat.factorization_def n hw.1]
    exact Nat.coprime_ordCompl hw.1 hn
  have hm := valuation_of_coprime_nat_local_embedding_approximation (L := L) hw (hw.1.coprime_iff_not_dvd.mp hcop)
  conv_lhs => rw [← element_decomposition]
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hm, mul_one]

theorem valuation_of_int_via_padicValInt {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {z : ℤ} (hz : z ≠ 0) :
    w.valuation L (z : L) = w.valuation L (q : L) ^ padicValInt q z := by
  have habs : w.valuation L (z : L) = w.valuation L (z.natAbs : L) := by
    rcases Int.natAbs_eq z with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp [Valuation.map_neg]
  rw [habs, valuation_of_nat_via_padicValNat hw (Int.natAbs_ne_zero.mpr hz)]
  rfl

theorem valuation_of_rat_via_padicValRat {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {c : ℚ} (hc : c ≠ 0) :
    w.valuation L (c : L) = w.valuation L (q : L) ^ padicValRat q c := by
  have hq : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hw.1.ne_zero)
  rw [Rat.cast_def, map_div₀, valuation_of_int_via_padicValInt hw (Rat.num_ne_zero.mpr hc),
    valuation_of_nat_via_padicValNat hw c.den_pos.ne']
  show _ = _ ^ ((padicValInt q c.num : ℤ) - padicValNat q c.den)
  rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast]

theorem padicValRat_lower_bound_from_valuation {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {c : ℚ} (hc : c ≠ 0)
    {N : ℤ} (h : w.valuation L (c : L) ≤ w.valuation L (q : L) ^ N) : N ≤ padicValRat q c := by
  have h0 : 0 < w.valuation L (q : L) :=
    lt_of_le_of_ne (by simp)
      (Ne.symm ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hw.1.ne_zero)))
  have h1 : w.valuation L (q : L) < 1 := by
    have : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 :=
      (w.valuation_lt_one_iff_mem _).mpr hw.2
    rwa [map_natCast] at this
  rw [valuation_of_rat_via_padicValRat hw hc] at h
  exact (zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).mp h

theorem valuation_coeff_mul_bound (w : well_typed_assignment L) {p r : L[X]} {S T : WithZero (Multiplicative ℤ)}
    (hp : ∀ k, w.valuation L (p.coeff k) ≤ S) (hr : ∀ k, w.valuation L (r.coeff k) ≤ T) :
    ∀ k, w.valuation L ((p * r).coeff k) ≤ S * T := by
  intro k
  rw [coeff_mul]
  refine Valuation.map_sum_le _ fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hp _) (hr _)

theorem valuation_coeff_finprod_bound (w : well_typed_assignment L) {κ : Type} (s : Finset κ) (f : κ → L[X])
    {T : WithZero (Multiplicative ℤ)} (hf : ∀ j ∈ s, ∀ k, w.valuation L ((f j).coeff k) ≤ T) :
    ∀ k, w.valuation L ((∏ j ∈ s, f j).coeff k) ≤ T ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, coeff_one, Finset.card_empty, pow_zero]
    split_ifs <;> simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact valuation_coeff_mul_bound w (hf a (Finset.mem_insert_self a s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem valuation_lagrange_basis_divisor_bound (w : well_typed_assignment L) {x y : L} {M : WithZero (Multiplicative ℤ)}
    (h1 : 1 ≤ M) (hy : w.valuation L y ≤ M) (hxy : w.valuation L ((x - y)⁻¹) ≤ M) :
    ∀ k, w.valuation L ((Lagrange.basisDivisor x y).coeff k) ≤ M * M := by
  intro k
  rw [show Lagrange.basisDivisor x y = C (x - y)⁻¹ * (X - C y) from rfl, coeff_C_mul, map_mul]
  refine mul_le_mul' hxy ?_
  rw [coeff_sub]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [coeff_X]
    split_ifs <;> simp [h1]
  · rw [coeff_C]
    split_ifs <;> simp [hy]

end

theorem coeff_valuation_lower_bound_instance : coeff_valuation_lower_bound := by
  intro L _ _ ι _ Φ w q B a hw hB total_coeff_degree hint k hk
  classical
  have zero_character_bounded_denominator : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hw.1.ne_zero)
  have integral_valued_implies_bounded_denominator : w.valuation L (q : L) ≤ 1 := by
    have : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    rwa [map_natCast] at this
  have hpos : 0 < w.valuation L (q : L) ^ B :=
    lt_of_le_of_ne (by simp) (Ne.symm (pow_ne_zero _ zero_character_bounded_denominator))
  have hM1 : 1 ≤ (w.valuation L (q : L) ^ B)⁻¹ := (one_le_inv₀ hpos).mpr (pow_le_one₀ (by simp) integral_valued_implies_bounded_denominator)
  obtain ⟨hB1, etale_lifting_3⟩ := hB
  have hρ : ∀ i, w.valuation L (Φ.ρ i) ≤ (w.valuation L (q : L) ^ B)⁻¹ := by
    intro i
    have := hB1 i
    unfold valuation_le_power_local_embedding_approximation at this
    rwa [map_zpow₀, zpow_neg, zpow_natCast] at this
  have hdiff : ∀ i j, i ≠ j → w.valuation L ((Φ.ρ i - Φ.ρ j)⁻¹) ≤ (w.valuation L (q : L) ^ B)⁻¹ := by
    intro i j hij
    have := etale_lifting_3 i j hij
    rw [map_pow] at this
    rw [map_inv₀]
    exact inv_anti₀ hpos this
  have hy : ∀ i, w.valuation L (aeval (Φ.ρ i) a) ≤ 1 := by
    intro i
    have := hint i
    unfold valuation_le_power_local_embedding_approximation at this
    rwa [zpow_zero, map_one] at this
  have exp_nilpotent_intertiner : ((w.valuation L (q : L) ^ B)⁻¹ * (w.valuation L (q : L) ^ B)⁻¹) ^ Fintype.card ι =
      w.valuation L (q : L) ^ (-(2 * Fintype.card ι * B : ℤ)) := by
    rw [← zpow_natCast (w.valuation L (q : L)) B, ← zpow_neg, ← zpow_add₀ zero_character_bounded_denominator,
      ← zpow_natCast _ (Fintype.card ι), ← zpow_mul]
    congr 1
    ring
  generalize hM : (w.valuation L (q : L) ^ B)⁻¹ = M at hM1 hρ hdiff exp_nilpotent_intertiner
  have hinj : Set.InjOn Φ.ρ (Finset.univ : Finset ι) := fun x _ y _ h => Φ.inj h
  have h_deriv_degree_le : (a.map (algebraMap ℚ L)).degree < (Finset.univ : Finset ι).card := by
    rw [degree_map, Finset.card_univ]
    exact total_coeff_degree
  have heq := Lagrange.eq_interpolate hinj h_deriv_degree_le
  rw [Lagrange.interpolate_apply] at heq
  have m_le_m_sq : 1 ≤ M * M := (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hM1 hM1)
  have hbound : w.valuation L ((a.map (algebraMap ℚ L)).coeff k) ≤ (M * M) ^ Fintype.card ι := by
    rw [heq, finset_sum_coeff]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [coeff_C_mul, map_mul, ← one_mul ((M * M) ^ Fintype.card ι)]
    refine mul_le_mul' ?_ ?_
    · rw [eval_map, ← aeval_def]
      exact hy i
    · rw [show Lagrange.basis Finset.univ Φ.ρ i =
          ∏ j ∈ Finset.univ.erase i, Lagrange.basisDivisor (Φ.ρ i) (Φ.ρ j) from rfl]
      refine (valuation_coeff_finprod_bound w _ _ (fun j hj => valuation_lagrange_basis_divisor_bound w hM1
        (hρ j) (hdiff i j (Finset.ne_of_mem_erase hj).symm)) k).trans ?_
      exact pow_le_pow_right₀ m_le_m_sq ((Finset.card_erase_le).trans_eq Finset.card_univ)
  rw [coeff_map, eq_ratCast] at hbound
  exact padicValRat_lower_bound_from_valuation hw hk (hbound.trans exp_nilpotent_intertiner.le)

end bounded_height_framework.height_bound_implications.Loc
