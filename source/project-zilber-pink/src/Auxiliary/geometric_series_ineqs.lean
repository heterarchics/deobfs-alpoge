module
public import Auxiliary.weight_bounded_filtration

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace main_structure_unitary_approximation_setup

theorem fin_tprod_geom_series (n : ℕ) (r : Fin n → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ih fun i => r i.succ, ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric]
theorem beta_times_t_pow_beta_le_geom_sum (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (β : ℕ) :
    (β : ℝ) * t ^ β ≤ ∑ i ∈ Finset.range β, t ^ i := by
  simpa using Finset.card_nsmul_le_sum (Finset.range β) (fun i => t ^ i) (t ^ β)
    fun i hi => pow_le_pow_of_le_one h0 h1 (Finset.mem_range.1 hi).le
theorem geom_sum_le_alpha (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α : ℕ) :
    ∑ i ∈ Finset.range α, t ^ i ≤ α := by
  simpa using Finset.sum_le_card_nsmul (Finset.range α) (fun i => t ^ i) 1
    fun i _ => pow_le_one₀ h0 h1
theorem beta_geom_sum_le_alpha_geom_sum (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) {α β : ℕ} (h : β ≤ α) :
    (β : ℝ) * ∑ i ∈ Finset.range α, t ^ i ≤ α * ∑ i ∈ Finset.range β, t ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have ht : ∑ i ∈ Finset.range k, t ^ (β + i) ≤ k * t ^ β := by
    simpa using Finset.sum_le_card_nsmul (Finset.range k) (fun i => t ^ (β + i)) (t ^ β)
      fun i _ => pow_le_pow_of_le_one h0 h1 (Nat.le_add_right β i)
  have hg := beta_times_t_pow_beta_le_geom_sum t h0 h1 β
  have e1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) β)
  have e2 := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) k)
  push_cast
  nlinarith
theorem real_inequality_growth (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) {α β : ℕ} (h : β ≤ α) :
    (β : ℝ) * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← geom_sum_mul_neg t α, ← geom_sum_mul_neg t β]
  have := mul_le_mul_of_nonneg_right (beta_geom_sum_le_alpha_geom_sum t h0 h1 h) (sub_nonneg.2 h1)
  nlinarith
theorem beta_t_pow_beta_one_minus_t_pow_alpha_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α β : ℕ) :
    (β : ℝ) * t ^ β * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← geom_sum_mul_neg t α, ← geom_sum_mul_neg t β]
  have hS : 0 ≤ ∑ i ∈ Finset.range β, t ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg h0 i
  have key := mul_le_mul (beta_times_t_pow_beta_le_geom_sum t h0 h1 β) (geom_sum_le_alpha t h0 h1 α)
    (Finset.sum_nonneg fun i _ => pow_nonneg h0 i) hS
  have := mul_le_mul_of_nonneg_right key (sub_nonneg.2 h1)
  nlinarith
theorem ennreal_one_minus_pow_inv_eq_ofReal {x : ℝ≥0∞} (hx : x < 1) {k : ℕ} (hk : 0 < k) :
    (1 - x ^ k)⁻¹ = ENNReal.ofReal ((1 - x.toReal ^ k)⁻¹) := by
  have height_of_finite_family_nonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have main_hypothesis_bundle_instance : x.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt hx) ENNReal.one_ne_top).2 hx
  have from_membership : x.toReal ^ k < 1 := pow_lt_one₀ height_of_finite_family_nonneg main_hypothesis_bundle_instance hk.ne'
  rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_sub _ (pow_nonneg height_of_finite_family_nonneg k),
    ENNReal.ofReal_one, ENNReal.ofReal_pow height_of_finite_family_nonneg, ENNReal.ofReal_toReal (ne_top_of_lt hx)]
theorem sub_unit_pow_eq_inf_comap {x : ℝ≥0∞} (hx : x < 1) (k : ℕ) : x ^ k = ENNReal.ofReal (x.toReal ^ k) := by
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_lt hx)]
theorem ennreal_toReal_lt_one {x : ℝ≥0∞} (hx : x < 1) : x.toReal < 1 := by
  simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt hx) ENNReal.one_ne_top).2 hx
end main_structure_unitary_approximation_setup
open main_structure_unitary_approximation_setup

theorem fintype_tprod_geom_series {ι : Type*} [Fintype ι] (r : ι → ℝ≥0∞) :
    ∑' a : ι → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  let e := Fintype.equivFin ι
  have h := fin_tprod_geom_series (Fintype.card ι) fun v => r (e.symm v)
  rw [Equiv.prod_comp e.symm fun v => (1 - r v)⁻¹] at h
  rw [← h, ← (e.arrowCongr (Equiv.refl ℕ)).tsum_eq]
  exact tsum_congr fun b => (Equiv.prod_comp e.symm fun v => r v ^ b v).symm
theorem eq_prod_complement {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) :
    lift_sum_formula (m := m) x w (fun _ => True) =
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ w (v.1, v.2.val))⁻¹ := by
  rw [← fintype_tprod_geom_series fun v : Fin n × Fin (m + 1) => x ^ w (v.1, v.2.val)]
  simp only [lift_sum_formula, ↓reduceIte]
  refine tsum_congr fun a => ?_
  rw [spanning_communicator_condition.wt, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, mul_comm]
theorem beta_inv_one_minus_x_pow_beta_le_alpha {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ} (hβ : 0 < β) (h : β ≤ α) :
    (β : ℝ≥0∞) * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have hα : 0 < α := lt_of_lt_of_le hβ h
  have height_of_finite_family_nonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have main_hypothesis_bundle_instance := ennreal_toReal_lt_one hx
  rw [ennreal_one_minus_pow_inv_eq_ofReal hx hβ, ennreal_one_minus_pow_inv_eq_ofReal hx hα, ← ENNReal.ofReal_natCast β, ← ENNReal.ofReal_natCast α,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := sub_pos.2 (pow_lt_one₀ height_of_finite_family_nonneg main_hypothesis_bundle_instance hβ.ne')
  have ha : 0 < 1 - x.toReal ^ α := sub_pos.2 (pow_lt_one₀ height_of_finite_family_nonneg main_hypothesis_bundle_instance hα.ne')
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact real_inequality_growth _ height_of_finite_family_nonneg main_hypothesis_bundle_instance.le h
theorem beta_x_pow_beta_inv_le_alpha_inv {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    (β : ℝ≥0∞) * x ^ β * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have height_of_finite_family_nonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have main_hypothesis_bundle_instance := ennreal_toReal_lt_one hx
  rw [ennreal_one_minus_pow_inv_eq_ofReal hx hβ, ennreal_one_minus_pow_inv_eq_ofReal hx hα, sub_unit_pow_eq_inf_comap hx β, ← ENNReal.ofReal_natCast β,
    ← ENNReal.ofReal_natCast α, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (p := (β : ℝ) * x.toReal ^ β) (by positivity),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := sub_pos.2 (pow_lt_one₀ height_of_finite_family_nonneg main_hypothesis_bundle_instance hβ.ne')
  have ha : 0 < 1 - x.toReal ^ α := sub_pos.2 (pow_lt_one₀ height_of_finite_family_nonneg main_hypothesis_bundle_instance hα.ne')
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact beta_t_pow_beta_one_minus_t_pow_alpha_le _ height_of_finite_family_nonneg main_hypothesis_bundle_instance.le α β

private theorem weight_mult_additive {n m : ℕ} (w w' : V n → ℕ) (a : spanning_communicator_condition n m) :
    a.wt (fun v => w v + w' v) = a.wt w + a.wt w' := by
  simp only [spanning_communicator_condition.wt, mul_add, Finset.sum_add_distrib]

private theorem ennreal_mul_rearrange_inequality {c c' u f g s P P' : ℝ≥0∞} (h1 : c' * u * f ≤ c * g)
    (h2 : c * s * P' ≤ P) : c' * (s * u) * (P' * f) ≤ P * g :=
  calc _ = c' * u * f * (s * P') := by ring
    _ ≤ c * g * (s * P') := mul_le_mul_left h1 _
    _ = g * (c * s * P') := by ring
    _ ≤ g * P := mul_le_mul_right h2 _
    _ = _ := mul_comm _ _

private theorem prod_complement_inequality_with_powers {p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ≥0∞) * x ^ (∑ j ∈ Finset.range k, ((j + 1) * p ^ j + p ^ j)) *
        ∏ j ∈ Finset.range k, (1 - x ^ ((j + 1) * p ^ j + p ^ j))⁻¹ ≤
      ∏ j ∈ Finset.range k, (1 - x ^ ((j + 1) * p ^ j))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : x ^ p ^ k < 1 := pow_lt_one₀ zero_le hx (pow_pos hp k).ne'
    have hg := beta_x_pow_beta_inv_le_alpha_inv hu (α := k + 1) (β := k + 2) (by omega) (by omega)
    rw [← pow_mul, ← pow_mul] at hg
    have e1 : (k + 1) * p ^ k + p ^ k = p ^ k * (k + 2) := by ring
    have e2 : (k + 1) * p ^ k = p ^ k * (k + 1) := by ring
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, e1, e2, pow_add]
    exact ennreal_mul_rearrange_inequality hg ih

private theorem bounded_subset_cardinality {c s P P' : ℝ≥0∞} (hs : 2⁻¹ ≤ s) (h : c * s * P' ≤ P) :
    c * P' ≤ 2 * P :=
  calc c * P' = 2 * (2⁻¹ * (c * P')) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (s * (c * P')) := mul_le_mul_right (mul_le_mul_left hs _) _
    _ = 2 * (c * s * P') := by ring
    _ ≤ 2 * P := mul_le_mul_right h _

theorem weighted_count_bound_with_constraint {n m p T l : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x ^ T = 2⁻¹)
    (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (i : Fin n) :
    ((m + 2 : ℕ) : ℝ≥0∞) * lift_sum_formula (m := m) x (weight_times_exponent p) (fun a => a.wt (weight_value_at p i) < l * T) ≤
      2 * 2 ^ l * lift_sum_formula (n := n) (m := m) x (weight_times_exponent p) (fun _ => True) := by
  classical
  have hx1 : x < 1 := by
    by_contra h
    have h' := one_le_pow₀ (n := T) (not_lt.1 h)
    rw [hx] at h'
    exact absurd h' (not_le.2 (ENNReal.inv_lt_one.2 ENNReal.one_lt_two))
  have hA : lift_sum_formula (m := m) x (weight_times_exponent p) (fun a => a.wt (weight_value_at p i) < l * T) ≤
      2 ^ l * lift_sum_formula (m := m) x (fun v => weight_times_exponent p v + weight_value_at p i v) (fun _ => True) := by
    simp only [lift_sum_formula, ↓reduceIte]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    split_ifs with h
    · rw [weight_mult_additive, pow_add]
      have h1 : 1 ≤ 2 ^ l * x ^ a.wt (weight_value_at p i) :=
        calc (1 : ℝ≥0∞) = 2 ^ l * x ^ (l * T) := by
              rw [mul_comm l T, pow_mul, hx, ← mul_pow,
                ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
          _ ≤ 2 ^ l * x ^ a.wt (weight_value_at p i) :=
              mul_le_mul_right (pow_le_pow_of_le_one zero_le hx1.le h.le) _
      calc x ^ a.wt (weight_times_exponent p) = x ^ a.wt (weight_times_exponent p) * 1 := (mul_one _).symm
        _ ≤ x ^ a.wt (weight_times_exponent p) * (2 ^ l * x ^ a.wt (weight_value_at p i)) := mul_le_mul_right h1 _
        _ = _ := by ring
    · exact zero_le
  have hS : ∑ j ∈ Finset.range (m + 1), ((j + 1) * p ^ j + p ^ j) ≤ T := by
    refine le_trans ?_ hT
    have := Finset.sum_le_card_nsmul (Finset.range (m + 1)) (fun j => (j + 1) * p ^ j + p ^ j)
      ((m + 2) * p ^ m) fun j hj => by
        have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        calc (j + 1) * p ^ j + p ^ j = (j + 2) * p ^ j := by ring
          _ ≤ (m + 2) * p ^ m := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp hj')
    simpa [mul_assoc] using this
  have hxS : (2 : ℝ≥0∞)⁻¹ ≤ x ^ (∑ j ∈ Finset.range (m + 1), ((j + 1) * p ^ j + p ^ j)) :=
    hx ▸ pow_le_pow_of_le_one zero_le hx1.le hS
  have hc : ((m + 2 : ℕ) : ℝ≥0∞) * _ * _ ≤ _ := prod_complement_inequality_with_powers hp hx1 (m + 1)
  simp only [Finset.prod_range] at hc
  have key : ∀ F' F : Fin n → ℝ≥0∞, (∀ k, k ≠ i → F' k = F k) →
      ((m + 2 : ℕ) : ℝ≥0∞) * F' i ≤ 2 * F i →
      ((m + 2 : ℕ) : ℝ≥0∞) * ∏ k, F' k ≤ 2 * ∏ k, F k := by
    intro F' F h1 h2
    have hc' : ∏ k ∈ ({i}ᶜ : Finset (Fin n)), F' k = ∏ k ∈ {i}ᶜ, F k :=
      Finset.prod_congr rfl fun k hk => h1 k (by simpa using hk)
    rw [Fintype.prod_eq_mul_prod_compl i F', Fintype.prod_eq_mul_prod_compl i F, hc',
      ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_left h2 _
  have hB : ((m + 2 : ℕ) : ℝ≥0∞) *
      lift_sum_formula (m := m) x (fun v => weight_times_exponent p v + weight_value_at p i v) (fun _ => True) ≤
      2 * lift_sum_formula (n := n) (m := m) x (weight_times_exponent p) (fun _ => True) := by
    rw [eq_prod_complement, eq_prod_complement, Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine key _ _ (fun k hk => Finset.prod_congr rfl fun j _ => ?_) ?_
    · simp [weight_value_at, hk]
    · simpa [weight_times_exponent, weight_value_at] using bounded_subset_cardinality hxS hc
  calc ((m + 2 : ℕ) : ℝ≥0∞) * lift_sum_formula (m := m) x (weight_times_exponent p) (fun a => a.wt (weight_value_at p i) < l * T)
      ≤ ((m + 2 : ℕ) : ℝ≥0∞) *
          (2 ^ l * lift_sum_formula (m := m) x (fun v => weight_times_exponent p v + weight_value_at p i v) (fun _ => True)) :=
        mul_le_mul_right hA _
    _ = 2 ^ l * (((m + 2 : ℕ) : ℝ≥0∞) *
          lift_sum_formula (m := m) x (fun v => weight_times_exponent p v + weight_value_at p i v) (fun _ => True)) := by ring
    _ ≤ 2 ^ l * (2 * lift_sum_formula (n := n) (m := m) x (weight_times_exponent p) (fun _ => True)) := mul_le_mul_right hB _
    _ = _ := by ring
end valuation_weight_filtration
