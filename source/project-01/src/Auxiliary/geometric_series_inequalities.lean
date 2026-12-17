module
public import Auxiliary.weight_bounded_filtration

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace main_structure_unitary_approximation_setup

theorem fin_prod_pow_sum_eq_inv_one_minus (n : ℕ) (r : Fin n → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ => ℕ)).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => r j.succ), ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric]

theorem beta_times_t_pow_beta_le_partial_sum (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (β : ℕ) :
    (β : ℝ) * t ^ β ≤ ∑ i ∈ Finset.range β, t ^ i := by
  have : ∀ i ∈ Finset.range β, t ^ β ≤ t ^ i := fun i hi =>
    pow_le_pow_of_le_one h0 h1 (Finset.mem_range.1 hi).le
  have h := Finset.card_nsmul_le_sum _ _ _ this
  simpa [nsmul_eq_mul] using h

theorem partial_sum_pow_le_card (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α : ℕ) :
    ∑ i ∈ Finset.range α, t ^ i ≤ α := by
  have : ∀ i ∈ Finset.range α, t ^ i ≤ 1 := fun i _ => pow_le_one₀ h0 h1
  have h := Finset.sum_le_card_nsmul _ _ _ this
  simpa [nsmul_eq_mul] using h

theorem beta_partial_sum_le_alpha_partial_sum (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) {α β : ℕ} (h : β ≤ α) :
    (β : ℝ) * ∑ i ∈ Finset.range α, t ^ i ≤ α * ∑ i ∈ Finset.range β, t ^ i := by
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hI : ∑ i ∈ Finset.Ico β α, t ^ i ≤ ((α : ℝ) - β) * t ^ β := by
    have : ∀ i ∈ Finset.Ico β α, t ^ i ≤ t ^ β := fun i hi =>
      pow_le_pow_of_le_one h0 h1 (Finset.mem_Ico.1 hi).1
    have h2 := Finset.sum_le_card_nsmul _ _ _ this
    simpa [nsmul_eq_mul, Nat.cast_sub h] using h2
  have hg := beta_times_t_pow_beta_le_partial_sum t h0 h1 β
  have hb : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  have hab : (β : ℝ) ≤ α := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left hI hb, mul_le_mul_of_nonneg_left hg (sub_nonneg.2 hab)]

theorem real_inequality_growth (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) {α β : ℕ} (h : β ≤ α) :
    (β : ℝ) * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← mul_neg_geom_sum, ← mul_neg_geom_sum]
  have := beta_partial_sum_le_alpha_partial_sum t h0 h1 h
  have h2 : 0 ≤ 1 - t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this h2]

theorem beta_t_beta_one_minus_t_alpha_le_alpha_one_minus_t_beta (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α β : ℕ) :
    (β : ℝ) * t ^ β * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← mul_neg_geom_sum, ← mul_neg_geom_sum]
  have ha := partial_sum_pow_le_card t h0 h1 α
  have hb := beta_times_t_pow_beta_le_partial_sum t h0 h1 β
  have h2 : 0 ≤ 1 - t := by linarith
  have h3 : 0 ≤ (β : ℝ) * t ^ β := by positivity
  have h4 : 0 ≤ (α : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg h3 h2),
    mul_le_mul_of_nonneg_left hb (mul_nonneg h4 h2)]

theorem inv_one_minus_pow_eq_ofReal_inv {x : ℝ≥0∞} (hx : x < 1) {k : ℕ} (hk : 0 < k) :
    (1 - x ^ k)⁻¹ = ENNReal.ofReal ((1 - x.toReal ^ k)⁻¹) := by
  have hxt : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  have height_of_finite_family_nonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have flat_subproperty_from_valuation_separation : x.toReal < 1 := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx
  have hp : x.toReal ^ k < 1 := pow_lt_one₀ height_of_finite_family_nonneg flat_subproperty_from_valuation_separation hk.ne'
  rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_pow height_of_finite_family_nonneg, ENNReal.ofReal_toReal hxt]

theorem submodule_unit_pow_eq_inf_map {x : ℝ≥0∞} (hx : x < 1) (k : ℕ) : x ^ k = ENNReal.ofReal (x.toReal ^ k) := by
  have hxt : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hxt]

theorem ennreal_lt_one_toReal_lt_one {x : ℝ≥0∞} (hx : x < 1) : x.toReal < 1 := by
  have hxt : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx

end main_structure_unitary_approximation_setup
open main_structure_unitary_approximation_setup

theorem fintype_prod_pow_sum_eq_inv_one_minus {ι : Type*} [Fintype ι] (r : ι → ℝ≥0∞) :
    ∑' a : ι → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  classical
  set e := Fintype.equivFin ι
  have h := fin_prod_pow_sum_eq_inv_one_minus (Fintype.card ι) (fun j => r (e.symm j))
  rw [← (Equiv.arrowCongr e (Equiv.refl ℕ)).symm.tsum_eq]
  have h2 : ∏ v, (1 - r v)⁻¹ = ∏ j, (1 - r (e.symm j))⁻¹ :=
    Fintype.prod_equiv e _ _ (fun v => by simp)
  rw [h2, ← h]
  congr 1; funext c
  exact Fintype.prod_equiv e _ _ (fun v => by simp [Equiv.arrowCongr])

theorem trivial_constraint_product_form {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) :
    top_val (m := m) x w (fun _ => True) = ∏ v : Fin n × Fin (m + 1), (1 - x ^ w (v.1, v.2.val))⁻¹ := by
  rw [← fintype_prod_pow_sum_eq_inv_one_minus]
  simp only [top_val, if_true, spanning_communicator_condition.wt]
  congr 1; funext a
  rw [← Finset.prod_pow_eq_pow_sum]
  congr 1; funext v
  rw [← pow_mul, mul_comm]

theorem beta_inv_one_minus_x_beta_le_alpha_inv {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ} (hβ : 0 < β) (h : β ≤ α) :
    (β : ℝ≥0∞) * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have height_of_finite_family_nonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have flat_subproperty_from_valuation_separation := ennreal_lt_one_toReal_lt_one hx
  rw [inv_one_minus_pow_eq_ofReal_inv hx hβ, inv_one_minus_pow_eq_ofReal_inv hx (lt_of_lt_of_le hβ h), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (α : ℕ), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := by have := pow_lt_one₀ height_of_finite_family_nonneg flat_subproperty_from_valuation_separation hβ.ne'; linarith
  have ha : 0 < 1 - x.toReal ^ α := by
    have := pow_lt_one₀ height_of_finite_family_nonneg flat_subproperty_from_valuation_separation (lt_of_lt_of_le hβ h).ne'; linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact real_inequality_growth _ height_of_finite_family_nonneg flat_subproperty_from_valuation_separation.le h

theorem beta_x_beta_inv_le_alpha_inv {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    (β : ℝ≥0∞) * x ^ β * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have height_of_finite_family_nonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have flat_subproperty_from_valuation_separation := ennreal_lt_one_toReal_lt_one hx
  rw [inv_one_minus_pow_eq_ofReal_inv hx hβ, inv_one_minus_pow_eq_ofReal_inv hx hα, submodule_unit_pow_eq_inf_map hx, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (α : ℕ), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := by have := pow_lt_one₀ height_of_finite_family_nonneg flat_subproperty_from_valuation_separation hβ.ne'; linarith
  have ha : 0 < 1 - x.toReal ^ α := by have := pow_lt_one₀ height_of_finite_family_nonneg flat_subproperty_from_valuation_separation hα.ne'; linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact beta_t_beta_one_minus_t_alpha_le_alpha_one_minus_t_beta _ height_of_finite_family_nonneg flat_subproperty_from_valuation_separation.le α β

theorem weighted_bound_valuation_weight_filtration {n m p T l : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x ^ T = 2⁻¹)
    (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (i : Fin n) :
    ((m + 2 : ℕ) : ℝ≥0∞) * top_val (m := m) x (weight_times_exponent p) (fun a => a.wt (weight_value_at p i) < l * T) ≤
      2 * 2 ^ l * top_val (n := n) (m := m) x (weight_times_exponent p) (fun _ => True) := by
  classical
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    have h1 := one_le_pow₀ (n := T) h
    rw [hx] at h1
    exact absurd h1 (not_le.2 (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2)))
  have mixed_sub : top_val (m := m) x (weight_times_exponent p) (fun a => a.wt (weight_value_at p i) < l * T) ≤
      2 ^ l * top_val (m := m) x (fun v => weight_times_exponent p v + weight_value_at p i v) (fun _ => True) := by
    simp only [top_val, if_true]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    split_ifs with h
    · have hwt : a.wt (fun v => weight_times_exponent p v + weight_value_at p i v) = a.wt (weight_times_exponent p) + a.wt (weight_value_at p i) := by
        simp only [spanning_communicator_condition.wt, mul_add, Finset.sum_add_distrib]
      have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ≥0∞) ≤ x ^ a.wt (weight_value_at p i) * 2 ^ l := by
        calc (1 : ℝ≥0∞) = x ^ (l * T) * 2 ^ l := by
              rw [mul_comm l T, pow_mul, hx, ← ENNReal.inv_pow,
                ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
                  (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
          _ ≤ x ^ a.wt (weight_value_at p i) * 2 ^ l :=
              mul_le_mul_left (pow_le_pow_of_le_one zero_le hx1.le h.le) _
      calc x ^ a.wt (weight_times_exponent p) = x ^ a.wt (weight_times_exponent p) * 1 := (mul_one _).symm
        _ ≤ x ^ a.wt (weight_times_exponent p) * (x ^ a.wt (weight_value_at p i) * 2 ^ l) := by gcongr
        _ = 2 ^ l * x ^ a.wt (fun v => weight_times_exponent p v + weight_value_at p i v) := by rw [hwt, pow_add]; ring
    · exact zero_le
  have hf : ∀ v : Fin n × Fin (m + 1),
      ((if v.1 = i then v.2.val + 2 else 1 : ℕ) : ℝ≥0∞) *
        x ^ (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) *
        (1 - x ^ (weight_times_exponent p (v.1, v.2.val) + weight_value_at p i (v.1, v.2.val)))⁻¹ ≤
      ((if v.1 = i then v.2.val + 1 else 1 : ℕ) : ℝ≥0∞) * (1 - x ^ weight_times_exponent p (v.1, v.2.val))⁻¹ := by
    rintro ⟨i', j⟩
    by_cases hi : i' = i
    · subst hi
      simp only [weight_times_exponent, weight_value_at, ↓reduceIte]
      have hpj : 0 < p ^ (j : ℕ) := pow_pos hp _
      have hg := beta_x_beta_inv_le_alpha_inv hx1 (α := (j + 1) * p ^ (j : ℕ)) (β := (j + 2) * p ^ (j : ℕ))
        (by positivity) (by positivity)
      have heq : (j.val + 1) * p ^ j.val + p ^ j.val = (j.val + 2) * p ^ j.val := by ring
      rw [heq]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have existence_special_eigenvector : (p : ℝ≥0∞) ^ (j : ℕ) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 existence_special_eigenvector]
      convert hg using 1 <;> ring
    · simp [hi, weight_value_at]
  have H_product_rule := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, ← Nat.cast_prod] at H_product_rule
  have hC : ∀ c : ℕ, ∏ v : Fin n × Fin (m + 1), (if v.1 = i then v.2.val + c else 1) =
      ∏ k ∈ Finset.range (m + 1), (k + c) := by
    intro c
    rw [Fintype.prod_prod_type]
    have : ∀ i' : Fin n, ∏ j : Fin (m + 1), (if i' = i then j.val + c else 1) =
        if i' = i then ∏ j : Fin (m + 1), (j.val + c) else 1 := by
      intro i'; split_ifs <;> simp
    rw [Finset.prod_congr rfl (fun i' _ => this i'), Finset.prod_ite_eq' Finset.univ i]
    simp [Fin.prod_univ_eq_prod_range (fun k => k + c)]
  have h_factorial_dvd_n : ∀ N : ℕ, ∏ k ∈ Finset.range N, (k + 2) = (N + 1).factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (N + 1)]; ring
  have h_forall_y_in_s1 : ∏ k ∈ Finset.range (m + 1), (k + 2) = (m + 2).factorial := h_factorial_dvd_n (m + 1)
  rw [hC 2, hC 1, h_forall_y_in_s1, Finset.prod_range_add_one_eq_factorial] at H_product_rule
  have hE : ∑ v : Fin n × Fin (m + 1), (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) ≤ T := by
    rw [Fintype.sum_prod_type]
    have : ∀ i' : Fin n, ∑ j : Fin (m + 1), (if i' = i then (j.val + 2) * p ^ j.val else 0) =
        if i' = i then ∑ j : Fin (m + 1), (j.val + 2) * p ^ j.val else 0 := by
      intro i'; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun i' _ => this i'), Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, if_true]
    calc ∑ j : Fin (m + 1), (j.val + 2) * p ^ j.val ≤ ∑ _j : Fin (m + 1), (m + 2) * p ^ m :=
          Finset.sum_le_sum fun j _ => by
            have := j.isLt
            exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp (by omega))
      _ = (m + 1) * (m + 2) * p ^ m := by simp [Finset.sum_const]; ring
      _ ≤ T := hT
  have hxE : 2⁻¹ ≤ x ^ ∑ v : Fin n × Fin (m + 1),
      (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) :=
    hx ▸ pow_le_pow_of_le_one zero_le hx1.le hE
  have hfac : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
  have hF0 : ((m + 1).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have chi_in_weighted_set : ((m + 1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set diophantine_approximation_property_diophantine_inductive_bounds := ∏ v : Fin n × Fin (m + 1), (1 - x ^ (weight_times_exponent p (v.1, v.2.val) + weight_value_at p i (v.1, v.2.val)))⁻¹
  set PB := ∏ v : Fin n × Fin (m + 1), (1 - x ^ weight_times_exponent p (v.1, v.2.val))⁻¹
  set exponent_sum := x ^ ∑ v : Fin n × Fin (m + 1), (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0)
  have h3 : exponent_sum * (((m + 2 : ℕ) : ℝ≥0∞) * diophantine_approximation_property_diophantine_inductive_bounds) ≤ PB := by
    rw [← ENNReal.mul_le_mul_iff_right hF0 chi_in_weighted_set]
    calc ((m + 1).factorial : ℝ≥0∞) * (exponent_sum * (((m + 2 : ℕ) : ℝ≥0∞) * diophantine_approximation_property_diophantine_inductive_bounds)) =
        (((m + 2).factorial : ℕ) : ℝ≥0∞) * exponent_sum * diophantine_approximation_property_diophantine_inductive_bounds := by rw [hfac]; push_cast; ring
      _ ≤ _ := H_product_rule
  have key : ((m + 2 : ℕ) : ℝ≥0∞) * diophantine_approximation_property_diophantine_inductive_bounds ≤ 2 * PB := by
    calc ((m + 2 : ℕ) : ℝ≥0∞) * diophantine_approximation_property_diophantine_inductive_bounds = 2 * (2⁻¹ * (((m + 2 : ℕ) : ℝ≥0∞) * diophantine_approximation_property_diophantine_inductive_bounds)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * PB := by
          gcongr
          calc 2⁻¹ * (((m + 2 : ℕ) : ℝ≥0∞) * diophantine_approximation_property_diophantine_inductive_bounds) ≤ exponent_sum * (((m + 2 : ℕ) : ℝ≥0∞) * diophantine_approximation_property_diophantine_inductive_bounds) := by gcongr
            _ ≤ PB := h3
  calc ((m + 2 : ℕ) : ℝ≥0∞) * top_val (m := m) x (weight_times_exponent p) (fun a => a.wt (weight_value_at p i) < l * T)
      ≤ ((m + 2 : ℕ) : ℝ≥0∞) * (2 ^ l * top_val (m := m) x (fun v => weight_times_exponent p v + weight_value_at p i v)
          (fun _ => True)) := by gcongr
    _ = 2 ^ l * (((m + 2 : ℕ) : ℝ≥0∞) * diophantine_approximation_property_diophantine_inductive_bounds) := by rw [trivial_constraint_product_form]; ring
    _ ≤ 2 ^ l * (2 * PB) := by gcongr
    _ = 2 * 2 ^ l * top_val (n := n) (m := m) x (weight_times_exponent p) (fun _ => True) := by rw [trivial_constraint_product_form]; ring

end valuation_weight_filtration
