import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.Cone

private lemma cone_bound_equivalence {Γ ι β : Type*} [LinearOrderedCommGroupWithZero Γ] [Fintype ι]
    [DecidableEq ι] [Fintype β] [Nonempty β] (f : ι → β → Γ) (hf : ∀ i, ∃ p, f i p ≠ 0) (A : Γ) :
    (∀ i, ∃ p, A ≤ f i p) ↔
      ∀ s : ι × (ι → β), ∃ t : ι → β, A * ∏ i ∈ Finset.univ.erase s.1, f i (s.2 i) ≤ ∏ i, f i (t i) := by
  choose m hm using fun i => Finset.exists_max_image Finset.univ (f i) Finset.univ_nonempty
  have hmax : ∀ i q, f i q ≤ f i (m i) := fun i q => (hm i).2 q (Finset.mem_univ q)
  have kernel_nonzero : ∀ i, f i (m i) ≠ 0 := fun i => by
    obtain ⟨p, hp⟩ := hf i
    exact (lt_of_lt_of_le (zero_lt_iff.2 hp) (hmax i p)).ne'
  constructor
  · rintro h ⟨i₀, s⟩
    refine ⟨m, ?_⟩
    obtain ⟨p, hp⟩ := h i₀
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    exact mul_le_mul' (hp.trans (hmax i₀ p)) (Finset.prod_le_prod fun i _ => hmax i (s i))
  · intro h i₀
    obtain ⟨t, ht⟩ := h (i₀, m)
    refine ⟨m i₀, ?_⟩
    have hle : ∏ i, f i (t i) ≤ ∏ i, f i (m i) := Finset.prod_le_prod fun i _ => hmax i (t i)
    rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (m i)) (Finset.mem_univ i₀)] at hle
    have H_product_rule : 0 < ∏ i ∈ Finset.univ.erase i₀, f i (m i) :=
      zero_lt_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => kernel_nonzero i)
    exact (mul_le_mul_iff_of_pos_right H_product_rule).1 (ht.trans hle)

private lemma valuation_power_equivalence {L : Type*} [Field L] (O : ValuationSubring L) {W : ℕ} {w : ℤ} (hW : 0 < W)
    (hw : 0 < w) (hz_2 : w ∣ W) (a c : L) :
    O.valuation (a ^ w) ≤ O.valuation c ↔ O.valuation (a ^ W) ≤ O.valuation (c ^ (W / w.toNat)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw.le
  have hn : 0 < n := by exact_mod_cast hw
  obtain ⟨k, rfl⟩ : n ∣ W := by exact_mod_cast hz_2
  have hk : k ≠ 0 := by rintro rfl; simp at hW
  simp only [Int.toNat_natCast, zpow_natCast, Nat.mul_div_cancel_left k hn, pow_mul, map_pow]
  exact (pow_le_pow_iff_left₀ zero_le zero_le hk).symm

private lemma aeval_t_in_adjoin_t {L : Type} [Field L] (O : ValuationSubring L) {n : ℕ} (y : Fin n → L) (hy : ∀ p, y p ∈ O)
    (P : MvPolynomial (Fin n) ℤ) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

namespace System
variable (Q : System) {L ι : Type}

private lemma system_update_factorization [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R] (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)
    (s : ι → Option (Fin Q.N) × Option (Fin Q.q)) (i₀ : ι) (c : Option (Fin Q.N) × Option (Fin Q.q)) :
    Q.bad_place_set S z (Function.update s i₀ c) = Q.valuation_log_sup S z i₀ c * ∏ i ∈ Finset.univ.erase i₀, Q.valuation_log_sup S z i (s i) := by
  rw [System.bad_place_set, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma system_term_in_valuation_ring [Field L] (O : ValuationSubring L) (S : ι → Fin Q.r) (z : ι → Fin Q.N → L) (i : ι)
    (hz : ∀ p, z i p ∈ O) (c : Option (Fin Q.N) × Option (Fin Q.q)) : Q.valuation_log_sup S z i c ∈ O := by
  obtain ⟨p, l⟩ := c
  refine mul_mem ?_ ?_
  · cases p with
    | none => exact O.one_mem
    | some p => exact hz p
  · cases l with
    | none => exact O.one_mem
    | some l => exact aeval_t_in_adjoin_t O _ hz _

end System

theorem cone_valuation_main_theorem : cone_valuation_axiom := by
  intro Q L ι _ _ _ _ S z x hQ hx h_bound_72
  have existence_special_eigenvector := hQ.point L x hx
  have hmem : ∀ i, (S i, z i) ∈ Q.triple_from_pair x := fun i => h_bound_72 ▸ ⟨i, rfl⟩
  have hdisc : ∀ i, ∃ p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds, z i p ≠ 0 := fun i => existence_special_eigenvector.2.2.1 _ (hmem i)
  obtain ⟨i₀, hi₀⟩ : ∃ i, (S i, z i) = (Q.base, x) := by
    have h := existence_special_eigenvector.1
    rwa [h_bound_72] at h
  obtain ⟨h_regulator_bound, hz₀⟩ := Prod.mk.inj hi₀
  have hW := hQ.weights
  choose p hp using hdisc
  have house_pow_le_pow_house : ∀ i, Q.cone_system_weighted_z z i (p i) ≠ 0 := fun i => by
    simp only [System.cone_system_weighted_z, (hp i).1, ↓reduceIte]
    exact pow_ne_zero _ (hp i).2
  have : Nonempty (Fin Q.N) := ⟨p i₀⟩
  refine ⟨⟨p, Finset.prod_ne_zero_iff.2 fun i _ => house_pow_le_pow_house i⟩, ⟨(i₀, p), Finset.prod_ne_zero_iff.2 fun i _ => house_pow_le_pow_house i⟩,
    ?_, fun O => ⟨?_, fun a => ?_, ?_⟩⟩
  · obtain ⟨l, hl⟩ := hx.2
    refine ⟨((i₀, l), fun _ => (none, none)), ?_⟩
    simpa [System.support_constraint, System.valuation_log_sup, h_regulator_bound, hz₀] using hl
  · rintro ⟨⟨i, l⟩, s⟩
    refine ⟨Function.update s i (none, some l), le_of_eq ?_⟩
    rw [System.system_update_factorization]
    simp [System.support_constraint, System.valuation_log_sup]
  · have hbelow : Q.equiv_structure x O a ↔ ∀ i, ∃ q, O.valuation (a ^ Q.W) ≤ O.valuation (Q.cone_system_weighted_z z i q) := by
      rw [System.equiv_structure, h_bound_72, Set.forall_mem_range]
      refine forall_congr' fun i => ⟨fun ⟨q, hq, h⟩ => ⟨q, ?_⟩, fun ⟨q, h⟩ => ?_⟩
      · simp only [System.cone_system_weighted_z, hq, ↓reduceIte]
        exact (valuation_power_equivalence O hW.1 (hW.2.2 q hq) (hW.2.1 q (hW.2.2 q hq).ne') a _).1 h
      · by_cases hq : q ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds
        · simp only [System.cone_system_weighted_z, hq, ↓reduceIte] at h
          exact ⟨q, hq, (valuation_power_equivalence O hW.1 (hW.2.2 q hq) (hW.2.1 q (hW.2.2 q hq).ne') a _).2 h⟩
        · simp only [System.cone_system_weighted_z, hq, ↓reduceIte, map_zero] at h
          have ha : a = 0 := by
            have h0 := (Valuation.zero_iff _).1 (le_antisymm h zero_le)
            exact (pow_eq_zero_iff hW.1.ne').1 h0
          refine ⟨p i, (hp i).1, ?_⟩
          rw [ha, zero_zpow _ (hW.2.2 _ (hp i).1).ne', map_zero]
          exact zero_le
    rw [hbelow, cone_bound_equivalence (fun i q => O.valuation (Q.cone_system_weighted_z z i q))
      (fun i => ⟨p i, (Valuation.ne_zero_iff _).2 (house_pow_le_pow_house i)⟩)]
    simp only [System.le_of_le_default, System.den, map_mul, map_prod]
  · have h_degree_bound_32 : ∀ i, Q.valuation_log_sup S z i (none, none) = 1 := fun i => by simp [System.valuation_log_sup]
    constructor
    · rintro ⟨w, hw, hint, l, hl⟩
      rw [h_bound_72] at hw
      obtain ⟨i, rfl⟩ := hw
      choose m hm using fun j => Finset.exists_max_image Finset.univ
        (fun c => O.valuation (Q.valuation_log_sup S z j c)) Finset.univ_nonempty
      refine ⟨((i, l), m), fun t => ?_⟩
      have hg : Q.support_constraint S z ((i, l), m) =
          aeval (z i) (Q.δ (S i) l) * ∏ j ∈ Finset.univ.erase i, Q.valuation_log_sup S z j (m j) := rfl
      rw [hg, ← Function.update_eq_self i t, System.system_update_factorization, map_mul, map_mul, hl, one_mul, map_prod, map_prod]
      calc _ ≤ 1 * ∏ j ∈ Finset.univ.erase i, O.valuation (Q.valuation_log_sup S z j (t j)) :=
            mul_le_mul' ((O.valuation_le_one_iff _).2 (Q.system_term_in_valuation_ring O S z i hint _)) le_rfl
        _ ≤ _ := by
          rw [one_mul]
          exact Finset.prod_le_prod fun j _ => (hm j).2 _ (Finset.mem_univ _)
    · rintro ⟨⟨⟨i, l⟩, s⟩, h⟩
      have hg : Q.support_constraint S z ((i, l), s) =
          aeval (z i) (Q.δ (S i) l) * ∏ j ∈ Finset.univ.erase i, Q.valuation_log_sup S z j (s j) := rfl
      have hc : ∀ c, O.valuation (Q.valuation_log_sup S z i c) *
          O.valuation (∏ j ∈ Finset.univ.erase i, Q.valuation_log_sup S z j (s j)) ≤
            O.valuation (aeval (z i) (Q.δ (S i) l)) *
              O.valuation (∏ j ∈ Finset.univ.erase i, Q.valuation_log_sup S z j (s j)) := fun c => by
        have := h (Function.update s i c)
        rwa [System.system_update_factorization, hg, map_mul, map_mul] at this
      have hR : 0 < O.valuation (∏ j ∈ Finset.univ.erase i, Q.valuation_log_sup S z j (s j)) := by
        refine zero_lt_iff.2 fun h0 => ?_
        have h1 := h fun _ => (none, none)
        rw [hg, map_mul, h0, mul_zero, System.bad_place_set, Finset.prod_eq_one fun j _ => h_degree_bound_32 j, map_one] at h1
        exact one_ne_zero (le_antisymm h1 zero_le)
      have hle : ∀ c, O.valuation (Q.valuation_log_sup S z i c) ≤ O.valuation (aeval (z i) (Q.δ (S i) l)) := fun c =>
        (mul_le_mul_iff_of_pos_right hR).1 (hc c)
      have h1 : 1 ≤ O.valuation (aeval (z i) (Q.δ (S i) l)) := by
        simpa [h_degree_bound_32] using hle (none, none)
      have hint : ∀ q, z i q ∈ O := fun q => by
        have hq := hle (some q, some l)
        simp only [System.valuation_log_sup, Option.elim, map_mul] at hq
        rw [← O.valuation_le_one_iff]
        exact (mul_le_mul_iff_of_pos_right (lt_of_lt_of_le zero_lt_one h1)).1 (by rwa [one_mul])
      refine ⟨(S i, z i), hmem i, hint, l, le_antisymm ?_ h1⟩
      exact (O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t O _ hint _)

end bounded_height_framework.height_bound_conjectures_2.Cone
