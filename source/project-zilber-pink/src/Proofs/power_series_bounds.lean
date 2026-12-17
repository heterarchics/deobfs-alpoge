import Proofs.borel_summability
import Proofs.finite_order_roots

namespace multivariable_power_series_bounds

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {F G : (σ → ℂ) → ℂ} {z : ℂ}

theorem bounded_order_power_series_expansion.mono (h : bounded_order_power_series_expansion H A F) (hAB : A ≤ B) : bounded_order_power_series_expansion H B F := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, ha, fun d => (hc d).mono (Nat.pow_le_pow_right (by omega) hAB)⟩

theorem bounded_order_power_series_expansion.congr (h : bounded_order_power_series_expansion H A F) (hFG : ∀ ξ ∈ H, F ξ = G ξ) : bounded_order_power_series_expansion H A G := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, fun ξ hξ => hFG ξ hξ ▸ ha ξ hξ, hc⟩

theorem bounded_order_power_series_expansion.const (h : IsOfFinOrder z) : bounded_order_power_series_expansion H 0 fun _ => z := by
  classical
  refine ⟨MvPowerSeries.C z, mv_power_series_has_sum_on_set.const z, fun d => ?_⟩
  rw [pow_zero, MvPowerSeries.coeff_C]
  split_ifs
  · exact is_sum_of_finite_order_roots.is_of_fin_order_one h
  · exact is_sum_of_finite_order_roots.integrable_zero_2

theorem bounded_order_power_series_expansion.bounded_mul_const (hz : IsOfFinOrder z) (h : bounded_order_power_series_expansion H A F) : bounded_order_power_series_expansion H A fun ξ => z * F ξ := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨MvPowerSeries.C z * a, (mv_power_series_has_sum_on_set.const z).mul ha, fun d => ?_⟩
  rw [MvPowerSeries.coeff_C_mul]
  simpa only [one_mul] using (is_sum_of_finite_order_roots.is_of_fin_order_one hz).mul (hc d)

theorem bounded_order_power_series_expansion.neg_2 (h : bounded_order_power_series_expansion H A F) : bounded_order_power_series_expansion H A fun ξ => -F ξ := by
  have hz : IsOfFinOrder (-1 : ℂ) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩
  exact (h.bounded_mul_const hz).congr fun ξ _ => neg_one_mul (F ξ)

theorem bounded_order_power_series_expansion.mul (hF : bounded_order_power_series_expansion H A F) (hG : bounded_order_power_series_expansion H B G) :
    bounded_order_power_series_expansion H (A + B + Fintype.card σ) fun ξ => F ξ * G ξ := by
  obtain ⟨a, ha, hca⟩ := hF
  obtain ⟨b, hb, hcb⟩ := hG
  exact ⟨a * b, ha.mul hb, mv_power_series_product_divisibility hca hcb⟩

private theorem bounded_sum_exists_coefficient_bound {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i ∈ s, bounded_order_power_series_expansion H A (F i)) :
    ∃ a, mv_power_series_has_sum_on_set H a (fun ξ => ∑ i ∈ s, F i ξ) ∧
      ∀ d, is_sum_of_finite_order_roots (s.card * (d.degree + 2) ^ A) (MvPowerSeries.coeff d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨MvPowerSeries.C 0, by simpa using mv_power_series_has_sum_on_set.const (H := H) 0, fun d => ?_⟩
    simpa using is_sum_of_finite_order_roots.integrable_zero_2
  | insert i s hi ih =>
    obtain ⟨a, ha, hca⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, hb, hcb⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, by simpa only [Finset.sum_insert hi] using ha.add hb, fun d => ?_⟩
    rw [map_add, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (hca d).add (hcb d)

theorem bounded_order_power_series_expansion.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, bounded_order_power_series_expansion H A (F i)) :
    bounded_order_power_series_expansion H (A + s.card) fun ξ => ∑ i ∈ s, F i ξ := by
  obtain ⟨a, ha, hc⟩ := bounded_sum_exists_coefficient_bound h
  refine ⟨a, ha, fun d => (hc d).mono ?_⟩
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le

theorem bounded_order_power_series_expansion.height_prod_le {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, bounded_order_power_series_expansion H A (F i)) :
    bounded_order_power_series_expansion H (s.card * (A + Fintype.card σ)) fun ξ => ∏ i ∈ s, F i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_order_power_series_expansion.const (H := H) (IsOfFinOrder.one (G := ℂ))
  | insert i s hi ih =>
    have hm := (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (hm.mono (le_of_eq ?_)).congr fun ξ _ => by rw [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem bounded_order_power_series_expansion.pow (h : bounded_order_power_series_expansion H A F) (k : ℕ) :
    bounded_order_power_series_expansion H (k * (A + Fintype.card σ)) fun ξ => F ξ ^ k := by
  simpa using bounded_order_power_series_expansion.height_prod_le (s := Finset.range k) (F := fun _ => F) fun _ _ => h

theorem bounded_order_power_series_expansion.det {ι : Type} [Fintype ι] [DecidableEq ι] {F : (σ → ℂ) → Matrix ι ι ℂ}
    (h : ∀ i j, bounded_order_power_series_expansion H A fun ξ => F ξ i j) :
    bounded_order_power_series_expansion H (Fintype.card ι * (A + Fintype.card σ) + (Fintype.card ι).factorial) fun ξ => (F ξ).det := by
  have log_height_bound_2 : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      bounded_order_power_series_expansion H (Fintype.card ι * (A + Fintype.card σ)) fun ξ => Equiv.Perm.sign p • ∏ i, F ξ (p i) i := by
    intro p _
    have hp := bounded_order_power_series_expansion.height_prod_le (s := Finset.univ) (F := fun i ξ => F ξ (p i) i) fun i _ => h (p i) i
    rw [Finset.card_univ] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
    · exact hp.congr fun ξ _ => by rw [e, one_smul]
    · exact hp.neg_2.congr fun ξ _ => by rw [e, Units.neg_smul, one_smul]
  have hs := bounded_order_power_series_expansion.height_sum_le_bounded_arithmetic_instances_3 log_height_bound_2
  rw [Finset.card_univ, Fintype.card_perm] at hs
  exact hs.congr fun ξ _ => (Matrix.det_apply (F ξ)).symm

end multivariable_power_series_bounds
