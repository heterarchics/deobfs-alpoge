import Proofs.indicator_sum_geometric_series
import Proofs.weighted_sum_generating_fn
import Proofs.scaled_space_membership

noncomputable section

namespace multivariate_polynomial_homogeneous.substitution_coefficient_estimates

open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]

open Classical in
private def conditional_weighted_power {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (number_field_height_closure.secondary_exponent p) b else 0

omit [Fact p.Prime] in
private theorem generating_function_decomposition {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    weighted_sum_with_condition p x A = ∑' b, conditional_weighted_power p x A b := rfl

omit [Fact p.Prime] in
theorem weighted_sum_identity_substitution_coefficient_estimates {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * set_indicator_sum {b | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧ A b} =
      weighted_sum_with_condition p x A * (1 - x)⁻¹ := by
  simp only [set_indicator_sum, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, generating_function_decomposition, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · simp only [conditional_weighted_power, hA, ↓reduceIte]
    rw [← geometric_series_tail]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w <;> simp [h, hA]
  · simp [conditional_weighted_power, hA]

omit [Fact p.Prime] in
private theorem abs_bound_disjunction {d l t m : ℕ} (h : ¬ |(d : ℤ) - l * p ^ m| ≤ t * p ^ m) :
    (l + t) * p ^ m < d ∨ d + t * p ^ m < l * p ^ m := by
  rw [abs_le, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · right
    have h' : (d : ℤ) + t * p ^ m < l * p ^ m := by linarith
    exact_mod_cast h'
  · left
    have h' : ((l : ℤ) + t) * p ^ m < d := by linarith
    exact_mod_cast h'

omit [Fact p.Prime] in
private theorem negated_condition_generating_bound {s l : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (h_prod_ne_zero : x ^ p ^ 2 ^ l = 2⁻¹) (t : ℕ) :
    ∑' w, x ^ w * set_indicator_sum
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧ ¬ weight_condition_substitution_coefficient_estimates p l t
            w b} ≤
      (∑ i, (weighted_sum_with_condition p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            (l + t) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i) b) +
          weighted_sum_with_condition p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            Finsupp.weight (number_field_height_closure.modified_weight p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l)) +
        2⁻¹ ^ t * weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True)) * (1 - x)⁻¹ := by
  calc _ = ∑' b, ∑' w, x ^ w * {b : Fin s × Fin (2 ^ l) →₀ ℕ |
          Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧ ¬ weight_condition_substitution_coefficient_estimates p l t w b}.indicator 1 b := by
        simp only [set_indicator_sum, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ,
          (∑ i, (conditional_weighted_power p x
              (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i) b) b +
            conditional_weighted_power p x
                (fun b => Finsupp.weight (number_field_height_closure.modified_weight p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^
                    l) b) +
          2⁻¹ ^ t * conditional_weighted_power p x (fun _ => True) b) * (1 - x)⁻¹ := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        by_cases h_bound_41 : ∀ i, |(Finsupp.weight (number_field_height_closure.modified_weight p i) b : ℤ) - l * p ^ 2 ^ l| ≤ t
            * p ^ 2 ^ l
        · calc ∑' w, x ^ w * _ ≤
                ∑' w, (if Finsupp.weight (number_field_height_closure.secondary_exponent p) b + t * p ^ 2 ^ l + 1 ≤ w then x ^
                    w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧ ¬ weight_condition_substitution_coefficient_estimates p l t w b
                · have h3 : Finsupp.weight (number_field_height_closure.secondary_exponent p) b + t * p ^ 2 ^ l + 1 ≤ w := by
                    by_contra h3
                    exact hw.2 ⟨h_bound_41, hw.1, by omega⟩
                  simp [hw, h3]
                · simp [hw]
            _ = x ^ (Finsupp.weight (number_field_height_closure.secondary_exponent p) b + t * p ^ 2 ^ l + 1) * (1 - x)⁻¹ :=
                geometric_series_tail _ _
            _ ≤ _ := by
                gcongr
                calc x ^ (Finsupp.weight (number_field_height_closure.secondary_exponent p) b + t * p ^ 2 ^ l + 1)
                      ≤ x ^ (Finsupp.weight (number_field_height_closure.secondary_exponent p) b + t * p ^ 2 ^ l) :=
                        pow_le_pow_right_of_le_one' hx1 le_self_add
                  _ = 2⁻¹ ^ t * x ^ Finsupp.weight (number_field_height_closure.secondary_exponent p) b := by
                      rw [pow_add, pow_mul', h_prod_ne_zero, mul_comm]
                  _ ≤ _ := by simp only [conditional_weighted_power, ↓reduceIte]; exact le_add_self
        · simp only [not_forall, not_le] at h_bound_41
          obtain ⟨i, hi⟩ := h_bound_41
          calc ∑' w, x ^ w * _ ≤ ∑' w, (if Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w then x ^ w
              else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧ ¬ weight_condition_substitution_coefficient_estimates p l t w b
                    <;> simp [hw]
            _ = x ^ Finsupp.weight (number_field_height_closure.secondary_exponent p) b * (1 - x)⁻¹ := geometric_series_tail _ _
            _ ≤ _ := by
                gcongr
                refine le_trans ?_ le_self_add
                refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
                  conditional_weighted_power p x
                      (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i) b)
                          b +
                    conditional_weighted_power p x
                      (fun b => Finsupp.weight (number_field_height_closure.modified_weight p i) b + t * p ^ 2 ^ l < l * p
                          ^ 2 ^ l) b)
                  (fun _ _ => zero_le) (Finset.mem_univ i))
                rcases abs_bound_disjunction p (not_le.2 hi) with h | h <;> simp [conditional_weighted_power, h]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_add,
          Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ENNReal.tsum_mul_left]
        simp only [ENNReal.tsum_add, generating_function_decomposition]

private theorem negated_condition_exponential_decay {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s)
    (hp : 2 * 2 ^ l ≤ p) (hx1 : x < 1) (h_prod_ne_zero : x ^ p ^ 2 ^ l = 2⁻¹) (t : ℕ) :
    ∑' w, x ^ w * set_indicator_sum
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧ ¬ weight_condition_substitution_coefficient_estimates p l t
            w b} ≤
      ((7 * s : ℕ) : ℝ≥0∞) * (weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) *
        2⁻¹ ^ (t / 2) := by
  set Z := weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True)
  refine (negated_condition_generating_bound p hx1.le h_prod_ne_zero t).trans ?_
  rw [show ((7 * s : ℕ) : ℝ≥0∞) * (Z * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) =
    ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) * (1 - x)⁻¹ by ring]
  refine mul_le_mul_left ?_ _
  have hq : (2⁻¹ : ℝ≥0∞) ^ t ≤ 2⁻¹ ^ (t / 2) :=
    pow_le_pow_right_of_le_one' (by norm_num) (Nat.div_le_self t 2)
  calc _ ≤ ∑ _i : Fin s, (4 * Z * 2⁻¹ ^ (t / 2) + 2 * Z * 2⁻¹ ^ (t / 2)) + Z * 2⁻¹ ^ (t / 2) :=
        add_le_add (Finset.sum_le_sum fun i _ => add_le_add
          (mul_two_pow_le_imp_le_inv_two_pow (weighted_euler_product_bound_power_two p s l h_prod_ne_zero i t))
          ((mul_two_pow_le_imp_le_inv_two_pow (weighted_sum_bound_inequality p s l hp hx1 h_prod_ne_zero i t)).trans
            (mul_le_mul_right hq _)))
          (by rw [mul_comm]; exact mul_le_mul_right hq Z)
    _ = ((6 * s + 1 : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        gcongr
        omega

private theorem condition_satisfaction_lower_bound {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hp : 2 * 2 ^ l ≤ p)
    (hx1 : x < 1) (h_prod_ne_zero : x ^ p ^ 2 ^ l = 2⁻¹)
    (h_radial_scaling_diff : weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤)
    {c' : ℕ} (one_minus_s_sq : 14 * s ≤ 2 ^ (2 * c')) :
    2⁻¹ * (weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) ≤
      ∑' w, x ^ w * set_indicator_sum {b : Fin s × Fin (2 ^ l) →₀ ℕ | weight_condition_substitution_coefficient_estimates p l (4 * c') w b} := by
  set Z' := weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  set S := ∑' w, x ^ w * set_indicator_sum {b : Fin s × Fin (2 ^ l) →₀ ℕ | weight_condition_substitution_coefficient_estimates p l (4 * c') w b}
  have h1 : Z' ≤ S + ∑' w, x ^ w * set_indicator_sum
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧ ¬ weight_condition_substitution_coefficient_estimates p l (4
          * c') w b} := by
    have hZ' : Z' = ∑' w, x ^ w *
        set_indicator_sum {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧
            True} :=
      (weighted_sum_identity_substitution_coefficient_estimates p x fun _ => True).symm
    rw [hZ', ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    simp only [set_indicator_sum]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hS : weight_condition_substitution_coefficient_estimates p l (4 * c') w b
        <;> by_cases hW : Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w <;>
      simp [hS, hW]
  have h2 : ∑' w, x ^ w * set_indicator_sum {b : Fin s × Fin (2 ^ l) →₀ ℕ |
      Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧ ¬ weight_condition_substitution_coefficient_estimates p l (4 * c') w b} ≤ 2⁻¹ * Z' := by
    refine (negated_condition_exponential_decay p hs hp hx1 h_prod_ne_zero (4 * c')).trans ?_
    have h3 : ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 :=
      nat_ineq_to_ennreal_scaled (by rw [show 4 * c' / 2 = 2 * c' by omega]; omega)
    rw [Nat.cast_one, one_mul, pow_one] at h3
    calc ((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ (4 * c' / 2) =
          ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) * Z' := by ring
      _ ≤ 2⁻¹ * Z' := mul_le_mul_left h3 _
  have h4 : 2⁻¹ * Z' + 2⁻¹ * Z' ≤ S + 2⁻¹ * Z' := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact h1.trans (add_le_add le_rfl h2)
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) h_radial_scaling_diff) h4

private theorem polynomial_exponential_sum_bound {s : ℕ} (hs : 0 < s) (c' : ℕ) :
    ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) ≤
      ((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
  calc _ ≤ ∑' y, ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) *
        (if c' ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        split_ifs with h1 h2
        · refine nat_ineq_to_ennreal_scaled ?_
          calc y ^ s * 2 ^ (y / 4) ≤ (4 * s) ^ s * 2 ^ (y / 4) * 2 ^ (y / 4) :=
                Nat.mul_le_mul_right _ (pow_le_mul_pow_two_div (by norm_num) hs y)
            _ = (4 * s) ^ s * 2 ^ (y / 4 + y / 4) := by rw [pow_add]; ring
            _ ≤ (4 * s) ^ s * 2 ^ ((y - 1) / 2 + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
            _ = 2 * (4 * s) ^ s * 2 ^ ((y - 1) / 2) := by rw [pow_succ]; ring
        · omega
        · simp
        · simp
    _ = ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (8 * 2⁻¹ ^ c') := by
        rw [ENNReal.tsum_mul_left, geometric_half_pow_div_four]
    _ = _ := by push_cast; ring

private theorem integer_vector_exponential_sum_bound (s c' : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) ≤
      8 ^ s * 2⁻¹ ^ (2 * c') := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ (2 * c') * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine pow_le_pow_right_of_le_one' (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ (2 * c') * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left, ← tsum_prod_eq_tsum_pow (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s]
    _ ≤ 2⁻¹ ^ (2 * c') * 8 ^ s := by gcongr; exact tsum_half_pow_natAbs_div_two_le_eight
    _ = _ := mul_comm _ _

private theorem transition_count_generating_bound {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hp : 2 * 2 ^ l ≤ p)
    (hx1 : x < 1) (h_prod_ne_zero : x ^ p ^ 2 ^ l = 2⁻¹) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | weight_condition_substitution_coefficient_estimates p l y w b ∧ ¬ weight_condition_substitution_coefficient_estimates p l (y - 1) w b}.ncard *
          (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ((112 * s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s *
          (weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  set Z' := weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  let D : ℕ → ℕ → Set (Fin s × Fin (2 ^ l) →₀ ℕ) := fun t w =>
    {b | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧ ¬ weight_condition_substitution_coefficient_estimates p l t w b}
  let α : ℕ → ℝ≥0∞ := fun y =>
    ((if 4 * c' < y then (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s else 0 : ℕ) : ℝ≥0∞)
  have hw : ∀ w, ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | weight_condition_substitution_coefficient_estimates p l y w b ∧ ¬ weight_condition_substitution_coefficient_estimates p l (y - 1) w b}.ncard *
        (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ∑' y, α y * set_indicator_sum (D (y - 1) w) := by
    intro w
    refine (finsum_coe_le_tsum_coe _).trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [finsum_eq_if]
    simp only [α]
    split_ifs with hy
    · rw [Nat.cast_mul, mul_comm]
      refine mul_le_mul_right
        ((ncard_le_indicator_sum _).trans (indicator_sum_monotone fun b hb => show _ ∧ _ from ⟨hb.1.2.1, hb.2⟩)) _
    · simp
  calc _ ≤ ∑' w, x ^ w * ∑' y, α y * set_indicator_sum (D (y - 1) w) :=
        ENNReal.tsum_le_tsum fun w => mul_le_mul_right (hw w) _
    _ = ∑' y, α y * ∑' w, x ^ w * set_indicator_sum (D (y - 1) w) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun y => tsum_congr fun w => mul_left_comm _ _ _
    _ ≤ ∑' y, α y * (((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ ((y - 1) / 2)) :=
        ENNReal.tsum_le_tsum fun y => mul_le_mul_right
          (negated_condition_exponential_decay p hs hp hx1 h_prod_ne_zero (y - 1)) _
    _ = (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s *
          ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        simp only [α]
        split_ifs
        · push_cast
          simp only [mul_pow]
          ring
        · simp
    _ ≤ (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s *
          ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) * (((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') :=
        mul_le_mul_right (polynomial_exponential_sum_bound hs c') _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

private theorem weight_shift_generating_bound {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s)
    (h_prod_ne_zero : x ^ p ^ 2 ^ l = 2⁻¹) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧
          (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i₀)
              b}.ncard *
          (52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ((4 * s * 8 ^ s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s *
          (weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  set K : ℝ≥0∞ := (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞)
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), weighted_sum_with_condition p (m := 2 ^ l) x
      (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight
          p i₀) b) ≤
        4 * weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) *
          2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := mul_two_pow_le_imp_le_inv_two_pow (weighted_euler_product_bound_power_two p s l h_prod_ne_zero i₀ (4 * c' + ∑ i, (e i).natAbs))
    rwa [← add_assoc] at h
  have hc : ((4 * c') ^ s : ℕ) * (2⁻¹ : ℝ≥0∞) ^ (2 * c') ≤ ((4 * s) ^ s : ℕ) * 2⁻¹ ^ c' := by
    refine nat_ineq_to_ennreal_scaled ?_
    have h := pow_le_mul_pow_two_div (a := 1) (by norm_num) hs c'
    rw [one_mul, Nat.div_one] at h
    calc (4 * c') ^ s * 2 ^ c' = 4 ^ s * c' ^ s * 2 ^ c' := by rw [mul_pow]
      _ ≤ 4 ^ s * (s ^ s * 2 ^ c') * 2 ^ c' := by gcongr
      _ = (4 * s) ^ s * 2 ^ (2 * c') := by rw [mul_pow, two_mul, pow_add]; ring
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, K *
          set_indicator_sum {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧
            (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p
                i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mul_le_mul_right ?_ _
        refine (finsum_coe_le_tsum_coe _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        refine Finset.sum_le_sum fun i₀ _ => ?_
        rw [Nat.cast_mul, mul_comm]
        exact mul_le_mul_right (ncard_le_indicator_sum _) _
    _ = ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, K * (weighted_sum_with_condition p (m := 2 ^ l) x (fun b =>
          (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i₀)
              b) *
            (1 - x)⁻¹) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [← weighted_sum_identity_substitution_coefficient_estimates, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun w => mul_left_comm _ _ _
    _ ≤ _ := ?_
  generalize weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) = Z at hq ⊢
  push_cast at hc
  calc _ ≤ ∑' e : Fin s → ℤ, ∑ w_summand : Fin s, K *
          (4 * Z * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹) :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mul_le_mul_right (mul_le_mul_left (hq e i₀) _) _
    _ = (s * K * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * K * 4 * (Z * (1 - x)⁻¹)) * (8 ^ s * 2⁻¹ ^ (2 * c')) :=
        mul_le_mul_right (integer_vector_exponential_sum_bound s c') _
    _ = (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s *
          (Z * (1 - x)⁻¹)) * ((4 * (c' : ℝ≥0∞)) ^ s * 2⁻¹ ^ (2 * c')) := by
        simp only [K]
        push_cast
        simp only [mul_pow]
        ring
    _ ≤ (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s *
          (Z * (1 - x)⁻¹)) * ((4 * (s : ℝ≥0∞)) ^ s * 2⁻¹ ^ c') := mul_le_mul_right hc _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

theorem main_existence_theorem_substitution_coefficient_estimates (s g n₀ l c' : ℕ) (hs : 0 < s) (hg : 0 < g) (hn₀ : 0 < n₀)
    (hp : 2 * 2 ^ l ≤ p) (hc' : 100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c') :
    let m := 2 ^ l
    let c := 4 * c'
    ∃ w₀ : ℕ, n₀ * ((∑ᶠ (y : ℕ) (_ : c < y),
        {b : Fin s × Fin m →₀ ℕ | weight_condition_substitution_coefficient_estimates p l y w₀ b ∧ ¬ weight_condition_substitution_coefficient_estimates p l (y - 1) w₀ b}.ncard *
          (52 * g * s ^ 2 * y * p ^ m) ^ s) +
        ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight
            (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧
          (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (number_field_height_closure.modified_weight p i₀) b}.ncard
              *
            (52 * g * s ^ 2 * c * p ^ m) ^ s) <
      {b : Fin s × Fin m →₀ ℕ | weight_condition_substitution_coefficient_estimates p l c w₀ b}.ncard * (p ^ m + 1) ^ s := by
  intro m c
  obtain ⟨x, -, hx1, h_prod_ne_zero⟩ :=
    exists_nnnnonneg_root_of_two_inv (N := p ^ 2 ^ l) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_z_nonneg, h_bound_27⟩ := euler_product_nonzero_finite p (s := s) (m := 2 ^ l) hx1
  obtain ⟨hK, one_minus_s_sq⟩ := combined_growth_bound_substitution_coefficient_estimates hs hg hn₀ hc'
  have h_weighted_sum_ne_zero : weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero h_z_nonneg (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have weighted_sum_ne_top : weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top h_bound_27 (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  have hp0 : ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  refine exists_lt_of_tsum_sandwich (x := x) (Q := ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s *
      (weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹))
    (a := ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c')
    (b := 2⁻¹) _ _ (mul_ne_zero hp0 h_weighted_sum_ne_zero)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) weighted_sum_ne_top) ?_ ?_ ?_
  · refine (tsum_linear_combination_bound (transition_count_generating_bound p hs hp hx1 h_prod_ne_zero g c')
      (weight_shift_generating_bound p hs h_prod_ne_zero g c')).trans (le_of_eq ?_)
    generalize weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (tsum_finite_set_card_bound _
      (fun w => (weight_bounded_set_finite_substitution_coefficient_estimates p s _ w).subset fun b hb => hb.2.1) _ _
      (condition_satisfaction_lower_bound p hs hp hx1 h_prod_ne_zero weighted_sum_ne_top one_minus_s_sq))
    generalize weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤
        ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
      rwa [Nat.cast_one, one_mul, pow_one]
    have h' := inv_two_pow_le_imp_mul_le h1
    omega

end multivariate_polynomial_homogeneous.substitution_coefficient_estimates
