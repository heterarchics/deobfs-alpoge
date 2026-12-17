module
public import Proofs.indicator_tsum_bounds

@[expose] public section

noncomputable section
open scoped ENNReal

namespace bounded_height_framework.height_bound_implications.bounded_pole_structure.partition_series_bounds

variable (p : ℕ) [Fact p.Prime]

open Classical in
def single_term_indicator {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b else 0

theorem partition_function_as_tsum {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    weighted_ennreal_sum p x A = ∑' b, single_term_indicator p x A b := rfl

theorem weight_vector_nonzero_partition_series_bounds {s m : ℕ} (v : Fin s × Fin m) : degree_weight_witt_verschiebung_filtration p v ≠ 0 := by
  simp [degree_weight_witt_verschiebung_filtration, (Fact.out : p.Prime).ne_zero]

theorem bounded_weight_set_finite_partition_series_bounds {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ => Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (weight_vector_nonzero_partition_series_bounds p v) b).trans hb

theorem geometric_series_identity_partition_series_bounds {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * floor_log_theta_inverse_over_f {b | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ A b} = weighted_ennreal_sum p x A * (1 - x)⁻¹ := by
  simp only [floor_log_theta_inverse_over_f, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, partition_function_as_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [single_term_indicator, if_pos hA, ← geometric_series_tail]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [single_term_indicator, Set.indicator_apply, hA]

theorem integer_gap_trichotomy {d l t m : ℕ} (h : ¬ |(d : ℤ) - l * p ^ m| ≤ t * p ^ m) :
    (l + t) * p ^ m < d ∨ d + t * p ^ m < l * p ^ m := by
  rw [abs_le, not_and_or, not_le, not_le] at h
  have e : ((l : ℤ) + t) * (p : ℤ) ^ m = l * p ^ m + t * p ^ m := add_mul _ _ _
  rcases h with h | h
  · right
    have h' : (d : ℤ) + t * p ^ m < l * p ^ m := by linarith
    exact_mod_cast h'
  · left
    have h' : ((l : ℤ) + t) * p ^ m < d := by linarith
    exact_mod_cast h'

theorem tail_bound_decomposition {s l : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1) (h_prod_ne_zero : x ^ p ^ 2 ^ l = 2⁻¹) (t : ℕ) :
    ∑' w, x ^ w * floor_log_theta_inverse_over_f {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l t w b} ≤
      (∑ i, (weighted_ennreal_sum p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => (l + t) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i) b) +
          weighted_ennreal_sum p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            Finsupp.weight (weight_exponent p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l)) +
        2⁻¹ ^ t * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True)) * (1 - x)⁻¹ := by
  calc _ = ∑' b, ∑' w, x ^ w *
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l t w b}.indicator 1 b := by
        simp only [floor_log_theta_inverse_over_f, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
    _ ≤ ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ,
          (∑ i, (single_term_indicator p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i) b) b +
            single_term_indicator p x (fun b => Finsupp.weight (weight_exponent p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b) +
          2⁻¹ ^ t * single_term_indicator p x (fun _ => True) b) * (1 - x)⁻¹ := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        by_cases h_bound_97 : ∀ i, |(Finsupp.weight (weight_exponent p i) b : ℤ) - l * p ^ 2 ^ l| ≤ t * p ^ 2 ^ l
        · calc ∑' w, x ^ w * _ ≤
                ∑' w, (if Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b + t * p ^ 2 ^ l + 1 ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l t w b
                · have h3 : Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b + t * p ^ 2 ^ l + 1 ≤ w := by
                    by_contra h3
                    exact hw.2 (by unfold bounded_weight_condition_witt_verschiebung_filtration; exact ⟨h_bound_97, hw.1, by omega⟩)
                  simp [Set.indicator_apply, hw, h3]
                · simp [Set.indicator_apply, hw]
            _ = x ^ (Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b + t * p ^ 2 ^ l + 1) * (1 - x)⁻¹ := geometric_series_tail _ _
            _ ≤ _ := by
                gcongr
                calc x ^ (Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b + t * p ^ 2 ^ l + 1)
                      ≤ x ^ (Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b + t * p ^ 2 ^ l) := pow_anti_for_le_one hx1 (Nat.le_succ _)
                  _ = 2⁻¹ ^ t * x ^ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b := by rw [pow_add, pow_mul', h_prod_ne_zero, mul_comm]
                  _ ≤ _ := by rw [single_term_indicator, if_pos trivial]; exact le_add_self
        · push_neg at h_bound_97
          obtain ⟨i, hi⟩ := h_bound_97
          have hud := integer_gap_trichotomy p (not_le.2 hi)
          calc ∑' w, x ^ w * _ ≤ ∑' w, (if Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w then x ^ w else 0) := by
                refine ENNReal.tsum_le_tsum fun w => ?_
                by_cases hw : Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l t w b
                · simp [Set.indicator_apply, hw, hw.1]
                · simp [Set.indicator_apply, hw]
            _ = x ^ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b * (1 - x)⁻¹ := geometric_series_tail _ _
            _ ≤ _ := by
                gcongr
                refine le_trans ?_ le_self_add
                refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
                  single_term_indicator p x (fun b => (l + t) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i) b) b +
                    single_term_indicator p x (fun b => Finsupp.weight (weight_exponent p i) b + t * p ^ 2 ^ l < l * p ^ 2 ^ l) b)
                  (fun _ _ => zero_le) (Finset.mem_univ i))
                rcases hud with h | h <;> simp [single_term_indicator, h]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
          ENNReal.tsum_mul_left]
        simp only [ENNReal.tsum_add, partition_function_as_tsum]

theorem tail_bound_with_half_power {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1)
    (h_prod_ne_zero : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i) b) ≤
        4 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => Finsupp.weight (weight_exponent p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True)) (t : ℕ) :
    ∑' w, x ^ w * floor_log_theta_inverse_over_f {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l t w b} ≤
      ((7 * s : ℕ) : ℝ≥0∞) * (weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) := by
  set Z := weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True)
  refine (tail_bound_decomposition p hx1 h_prod_ne_zero t).trans ?_
  rw [show ((7 * s : ℕ) : ℝ≥0∞) * (Z * (1 - x)⁻¹) * 2⁻¹ ^ (t / 2) =
    ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) * (1 - x)⁻¹ by ring]
  refine mul_le_mul_right_ennreal ?_ _
  have hq : (2⁻¹ : ℝ≥0∞) ^ t ≤ 2⁻¹ ^ (t / 2) := pow_anti_for_le_one (by norm_num) (Nat.div_le_self t 2)
  calc _ ≤ ∑ _i : Fin s, (4 * Z * 2⁻¹ ^ (t / 2) + 2 * Z * 2⁻¹ ^ (t / 2)) + Z * 2⁻¹ ^ (t / 2) :=
        add_le_add (Finset.sum_le_sum fun i _ => add_le_add (le_of_pow_two_mul_le (htail i t).1)
          ((le_of_pow_two_mul_le (htail i t).2).trans (mul_le_mul_left_ennreal hq _)))
          (by rw [mul_comm]; exact mul_le_mul_left_ennreal hq Z)
    _ = ((6 * s + 1 : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((7 * s : ℕ) : ℝ≥0∞) * Z * 2⁻¹ ^ (t / 2) := by
        gcongr
        omega

theorem series_lower_bound {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (h_prod_ne_zero : x ^ p ^ 2 ^ l = 2⁻¹)
    (h_radial_scaling_diff : weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i) b) ≤
        4 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => Finsupp.weight (weight_exponent p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True)) {c' : ℕ} (one_minus_s_sq : 14 * s ≤ 2 ^ (2 * c')) :
    2⁻¹ * (weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹) ≤
      ∑' w, x ^ w * floor_log_theta_inverse_over_f {b : Fin s × Fin (2 ^ l) →₀ ℕ | bounded_weight_condition_witt_verschiebung_filtration p l (4 * c') w b} := by
  set Z' := weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  set S := ∑' w, x ^ w * floor_log_theta_inverse_over_f {b : Fin s × Fin (2 ^ l) →₀ ℕ | bounded_weight_condition_witt_verschiebung_filtration p l (4 * c') w b}
  have h1 : Z' ≤ S + ∑' w, x ^ w *
      floor_log_theta_inverse_over_f {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l (4 * c') w b} := by
    have hZ' : Z' = ∑' w, x ^ w *
        floor_log_theta_inverse_over_f {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ True} :=
      (geometric_series_identity_partition_series_bounds p x (fun _ => True)).symm
    rw [hZ', ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    rw [← mul_add]
    refine mul_le_mul_left_ennreal ?_ _
    simp only [floor_log_theta_inverse_over_f]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    by_cases hS : bounded_weight_condition_witt_verschiebung_filtration p l (4 * c') w b <;> by_cases hW : Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w <;> simp [hS, hW]
  have h2 : ∑' w, x ^ w *
      floor_log_theta_inverse_over_f {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l (4 * c') w b} ≤ 2⁻¹ * Z' := by
    refine (tail_bound_with_half_power p hs hx1 h_prod_ne_zero htail (4 * c')).trans ?_
    have h3 : ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 :=
      nat_ineq_to_ennreal_scaled (by rw [show 4 * c' / 2 = 2 * c' by omega]; omega)
    simp only [Nat.cast_one, one_mul, pow_one] at h3
    calc ((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ (4 * c' / 2) = ((7 * s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (4 * c' / 2) * Z' := by
          ring
      _ ≤ 2⁻¹ * Z' := mul_le_mul_right_ennreal h3 _
  have h4 : 2⁻¹ * Z' + 2⁻¹ * Z' ≤ S + 2⁻¹ * Z' := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact h1.trans (add_le_add le_rfl h2)
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) h_radial_scaling_diff) h4

theorem polynomial_geometric_sum_bound {s : ℕ} (hs : 0 < s) (c' : ℕ) :
    ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) ≤
      ((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
  calc _ ≤ ∑' y, ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (if c' ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        split_ifs with h1 h2
        · refine nat_ineq_to_ennreal_scaled ?_
          have h3 := power_bound_by_exponential_partition_series_bounds (a := 4) (by norm_num) hs y
          calc y ^ s * 2 ^ (y / 4) ≤ (4 * s) ^ s * 2 ^ (y / 4) * 2 ^ (y / 4) := Nat.mul_le_mul_right _ h3
            _ = (4 * s) ^ s * 2 ^ (y / 4 + y / 4) := by rw [pow_add]; ring
            _ ≤ (4 * s) ^ s * 2 ^ ((y - 1) / 2 + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
            _ = 2 * (4 * s) ^ s * 2 ^ ((y - 1) / 2) := by rw [pow_succ]; ring
        · exact absurd (by omega) h2
        · simp
        · simp
    _ = ((2 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * (8 * 2⁻¹ ^ c') := by
        rw [ENNReal.tsum_mul_left, geometric_half_pow_div_four]
    _ = _ := by push_cast; ring

theorem integer_vector_geometric_bound (s c' : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ (2 * c') := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ (2 * c') * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine pow_anti_for_le_one (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ (2 * c') * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum_prod_factorization_partition_series_bounds (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ (2 * c') * 8 ^ s := by gcongr; exact tsum_half_pow_natAbs_div_two
    _ = _ := mul_comm _ _

theorem cardinality_weighted_series_bound {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s) (hx1 : x ≤ 1) (h_prod_ne_zero : x ^ p ^ 2 ^ l = 2⁻¹)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i) b) ≤
        4 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => Finsupp.weight (weight_exponent p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | bounded_weight_condition_witt_verschiebung_filtration p l y w b ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l (y - 1) w b}.ncard *
          (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ((112 * s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  set Z' := weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹
  let D : ℕ → ℕ → Set (Fin s × Fin (2 ^ l) →₀ ℕ) := fun t w =>
    {b | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l t w b}
  let α : ℕ → ℝ≥0∞ := fun y => ((if 4 * c' < y then (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s else 0 : ℕ) : ℝ≥0∞)
  have hw : ∀ w, ((∑ᶠ (y : ℕ) (_ : 4 * c' < y),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | bounded_weight_condition_witt_verschiebung_filtration p l y w b ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l (y - 1) w b}.ncard *
        (52 * g * s ^ 2 * y * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤ ∑' y, α y * floor_log_theta_inverse_over_f (D (y - 1) w) := by
    intro w
    refine (finsupp_sum_le_tsum_partition_series_bounds_2 _).trans (ENNReal.tsum_le_tsum fun y => ?_)
    rw [finsum_eq_if]
    simp only [α]
    split_ifs with hy
    · rw [Nat.cast_mul, mul_comm]
      refine mul_le_mul_left_ennreal ((ncard_le_indicator_tsum _).trans (indicator_tsum_mono fun b hb => ?_)) _
      simp only [Set.mem_setOf_eq, D, bounded_weight_condition_witt_verschiebung_filtration] at hb ⊢
      exact ⟨hb.1.2.1, hb.2⟩
    · simp
  calc _ ≤ ∑' w, x ^ w * ∑' y, α y * floor_log_theta_inverse_over_f (D (y - 1) w) :=
        ENNReal.tsum_le_tsum fun w => mul_le_mul_left_ennreal (hw w) _
    _ = ∑' y, α y * ∑' w, x ^ w * floor_log_theta_inverse_over_f (D (y - 1) w) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun y => tsum_congr fun w => ?_
        ring
    _ ≤ ∑' y, α y * (((7 * s : ℕ) : ℝ≥0∞) * Z' * 2⁻¹ ^ ((y - 1) / 2)) :=
        ENNReal.tsum_le_tsum fun y =>
          mul_le_mul_left_ennreal (tail_bound_with_half_power p hs hx1 h_prod_ne_zero htail (y - 1)) _
    _ = (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          ∑' y, (if 4 * c' < y then ((y ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ ((y - 1) / 2) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        simp only [α]
        split_ifs
        · push_cast
          simp only [mul_pow]
          ring
        · simp
    _ ≤ (((7 * s : ℕ) : ℝ≥0∞) * Z' * ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * ((52 * g * s ^ 2 : ℕ) : ℝ≥0∞) ^ s) *
          (((16 * (4 * s) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') := mul_le_mul_left_ennreal (polynomial_geometric_sum_bound hs c') _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

theorem ncard_series_to_partition_decomposition {s l : ℕ} (x : ℝ≥0∞) (g c' : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧
          (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i₀) b}.ncard *
          (52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) ≤
      ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (weighted_ennreal_sum p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i₀) b) * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
            floor_log_theta_inverse_over_f {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w ∧
              (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mul_le_mul_left_ennreal ?_ _
        refine (finsupp_sum_le_tsum_partition_series_bounds_2 _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        refine Finset.sum_le_sum fun i₀ _ => ?_
        rw [Nat.cast_mul, mul_comm]
        exact mul_le_mul_left_ennreal (ncard_le_indicator_tsum _) _
    _ = _ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        rw [← geometric_series_identity_partition_series_bounds, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        ring

theorem partition_double_sum_bound {s l : ℕ} {x : ℝ≥0∞} (hs : 0 < s)
    (htail : ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i) b) ≤
        4 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => Finsupp.weight (weight_exponent p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
        2 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True)) (g c' : ℕ) :
    ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
        (weighted_ennreal_sum p (m := 2 ^ l) x
          (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i₀) b) * (1 - x)⁻¹) ≤
      ((4 * s * 8 ^ s * (208 * g * s ^ 3) ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' *
        (((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), weighted_ennreal_sum p (m := 2 ^ l) x
      (fun b => (l + 4 * c' + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i₀) b) ≤
        4 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := le_of_pow_two_mul_le (htail i₀ (4 * c' + ∑ i, (e i).natAbs)).1
    rwa [← add_assoc] at h
  have hc : ((4 * c') ^ s : ℕ) * (2⁻¹ : ℝ≥0∞) ^ (2 * c') ≤ ((4 * s) ^ s : ℕ) * 2⁻¹ ^ c' := by
    refine nat_ineq_to_ennreal_scaled ?_
    have h := power_bound_by_exponential_partition_series_bounds (a := 1) (by norm_num) hs c'
    simp only [one_mul, Nat.div_one] at h
    calc (4 * c') ^ s * 2 ^ c' = 4 ^ s * c' ^ s * 2 ^ c' := by rw [mul_pow]
      _ ≤ 4 ^ s * (s ^ s * 2 ^ c') * 2 ^ c' := by gcongr
      _ = (4 * s) ^ s * 2 ^ (2 * c') := by rw [mul_pow, two_mul, pow_add]; ring
  generalize weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) = Z at hq ⊢
  push_cast at hc
  calc _ ≤ ∑' e : Fin s → ℤ, ∑ w_summand : Fin s, (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) *
          (4 * Z * 2⁻¹ ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹) :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mul_le_mul_left_ennreal (mul_le_mul_right_ennreal (hq e i₀) _) _
    _ = (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((4 * c' + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * (((52 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) ^ s : ℕ) : ℝ≥0∞) * 4 * (Z * (1 - x)⁻¹)) *
          (8 ^ s * 2⁻¹ ^ (2 * c')) := mul_le_mul_left_ennreal (integer_vector_geometric_bound s c') _
    _ = (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (c' : ℝ≥0∞)) ^ s * 2⁻¹ ^ (2 * c')) := by
        push_cast
        simp only [mul_pow]
        ring
    _ ≤ (4 * s * 8 ^ s * ((52 : ℝ≥0∞) * g * s ^ 2) ^ s * ((p : ℝ≥0∞) ^ 2 ^ l) ^ s * (Z * (1 - x)⁻¹)) *
          ((4 * (s : ℝ≥0∞)) ^ s * 2⁻¹ ^ c') := mul_le_mul_left_ennreal hc _
    _ = _ := by
        rw [show 208 * g * s ^ 3 = 52 * g * s ^ 2 * (4 * s) by ring]
        push_cast
        simp only [mul_pow]
        ring

end bounded_height_framework.height_bound_implications.bounded_pole_structure.partition_series_bounds

open bounded_height_framework.height_bound_implications.bounded_pole_structure.partition_series_bounds in
theorem bounded_height_framework.height_bound_implications.bounded_pole_structure.main_result_7_2 : ∀ (p : ℕ) [Fact p.Prime], bounded_height_framework.height_bound_implications.bounded_pole_structure.bounds_imply_counting p := by
  intro p _ hM s g n₀ l c' hs hg hn₀ hl hc'
  intro m c
  obtain ⟨x, _, hx1, h_prod_ne_zero, h_z_nonneg, h_bound_62, htail⟩ := hM s l hl
  obtain ⟨hK, one_minus_s_sq⟩ := log_inequality_for_sieve hs hg hn₀ hc'
  have h_weighted_sum_ne_zero : weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero h_z_nonneg (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have weighted_sum_ne_top : weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top h_bound_62 (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  have hp0 : ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  refine exists_w_lt_Rw_from_series_bound (x := x)
    (Q := ((p ^ 2 ^ l : ℕ) : ℝ≥0∞) ^ s * (weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹))
    (a := ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c') (b := 2⁻¹)
    _ _ (mul_ne_zero hp0 h_weighted_sum_ne_zero) (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) weighted_sum_ne_top)
    ?_ ?_ ?_
  · refine (sum_mul_add_bound (cardinality_weighted_series_bound p hs hx1.le h_prod_ne_zero htail g c') ((ncard_series_to_partition_decomposition p x g c').trans (partition_double_sum_bound p hs htail g c'))).trans
      (le_of_eq ?_)
    generalize weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (ncard_pow_bound_series _ (fun w => (bounded_weight_set_finite_partition_series_bounds p w).subset fun b hb => by
      simp only [Set.mem_setOf_eq, bounded_weight_condition_witt_verschiebung_filtration] at hb ⊢
      exact hb.2.1) _ _ (series_lower_bound p hs hx1.le h_prod_ne_zero weighted_sum_ne_top htail one_minus_s_sq))
    generalize weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z'
    push_cast
    ring
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤
        ((n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) : ℕ) : ℝ≥0∞) * 2⁻¹ ^ c' := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := ennreal_scaled_to_nat_ineq h1
    omega
