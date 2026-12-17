import Proofs.witt_vector_jacobian_3
import Proofs.weighted_sum_generating

section

noncomputable section
open scoped ENNReal

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition


variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
open Classical in
private theorem measure_subadditivity_witt_vector_approximation_2 {s m : ℕ} (x : ℝ≥0∞) (A B : (Fin s × Fin m →₀ ℕ) → Prop)
    (C : Fin s → (Fin s × Fin m →₀ ℕ) → Prop) (h : ∀ b, A b → B b ∨ ∃ i, C i b) :
    substitution_coefficient_estimates.weighted_sum_with_condition p x A ≤ substitution_coefficient_estimates.weighted_sum_with_condition p x B + ∑ i,
        substitution_coefficient_estimates.weighted_sum_with_condition p x (C i) := by
  unfold substitution_coefficient_estimates.weighted_sum_with_condition
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hA : A b
  · rcases h b hA with hB | ⟨i, hC⟩
    · simp only [hA, hB, ite_true]
      exact le_self_add
    · refine le_trans ?_ le_add_self
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => if C i b then x ^ Finsupp.weight (number_field_height_closure.secondary_exponent p) b else 0)
        (fun _ _ => zero_le) (Finset.mem_univ i))
      simp [hA, hC]
  · simp [hA]

private theorem exponential_sum_bound_witt_vector_approximation_2 (s k : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ k := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ k * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine pow_le_pow_right_of_le_one' (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ k * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact substitution_coefficient_estimates.tsum_prod_eq_tsum_pow (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ k * 8 ^ s := by gcongr; exact substitution_coefficient_estimates.tsum_half_pow_natAbs_div_two_le_eight
    _ = _ := mul_comm _ _

omit [Fact p.Prime] in
private theorem weighted_count_upper_bound_witt_vector_approximation_2 {s l : ℕ} {x Z : ℝ≥0∞}
    (bound_monotone_exponent : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      substitution_coefficient_estimates.weighted_sum_with_condition p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i) b) ≤ 4 * Z)
    (k : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧
          (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i₀)
              b}.ncard : ℕ) :
        ℝ≥0∞) ≤
      ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * (Z * (1 - x)⁻¹) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), substitution_coefficient_estimates.weighted_sum_with_condition p (m := 2 ^ l) x
      (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight
          (number_field_height_closure.modified_weight p i₀) b) ≤
        4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := substitution_coefficient_estimates.mul_two_pow_le_imp_le_inv_two_pow (bound_monotone_exponent i₀ (2 * k + ∑ i, (e i).natAbs))
    rwa [← add_assoc] at h
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          substitution_coefficient_estimates.set_indicator_sum {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight
              (number_field_height_closure.secondary_exponent p) b ≤ w ∧
              (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p
                  i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mul_le_mul_right ?_ _
        refine (substitution_coefficient_estimates.finsum_coe_le_tsum_coe _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        exact Finset.sum_le_sum fun i₀ _ => substitution_coefficient_estimates.ncard_le_indicator_sum _
    _ = ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, substitution_coefficient_estimates.weighted_sum_with_condition p (m := 2 ^ l) x
          (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight
              (number_field_height_closure.modified_weight p i₀) b) *
            (1 - x)⁻¹ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun i₀ _ => substitution_coefficient_estimates.weighted_sum_identity_substitution_coefficient_estimates p x _
    _ ≤ ∑' e : Fin s → ℤ, ∑ w_summand : Fin s,
          4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹ :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mul_le_mul_left (hq e i₀) _
    _ = (s * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * 4 * (Z * (1 - x)⁻¹)) * (8 ^ s * 2⁻¹ ^ k) :=
        mul_le_mul_right (exponential_sum_bound_witt_vector_approximation_2 s k) _
    _ = _ := by push_cast; ring

omit [Fact p.Prime] in
private theorem weighted_count_upper_bound_2 {s l y H : ℕ} {x Z : ℝ≥0∞}
    (ideal_restriction_norm_bound : ∀ i : Fin s, 2 ^ 2 ^ y * substitution_coefficient_estimates.weighted_sum_with_condition p (m := 2 ^ l) x
      (fun b => Finsupp.weight (number_field_height_closure.modified_weight p i) b +
          (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤ 16 * Z) :
    ∑' w, x ^ w * ((H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w
        ∧
        ∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^
            l}.ncard : ℕ) : ℝ≥0∞) ≤
      ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y * (Z * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, (H : ℝ≥0∞) * (x ^ w * substitution_coefficient_estimates.set_indicator_sum {b : Fin s × Fin (2 ^ l) →₀ ℕ |
          Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧
            ∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^
                l}) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [Nat.cast_mul, mul_left_comm]
        gcongr
        exact substitution_coefficient_estimates.ncard_le_indicator_sum _
    _ = H * (substitution_coefficient_estimates.weighted_sum_with_condition p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) *
              (1 - x)⁻¹) := by
        rw [ENNReal.tsum_mul_left, substitution_coefficient_estimates.weighted_sum_identity_substitution_coefficient_estimates]
    _ ≤ H * ((0 + ∑ _i : Fin s, 16 * Z * 2⁻¹ ^ 2 ^ y) * (1 - x)⁻¹) := by
        gcongr
        refine (measure_subadditivity_witt_vector_approximation_2 p x
          (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            ∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          (fun _ => False)
          (fun i b => Finsupp.weight (number_field_height_closure.modified_weight p i) b +
              (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          fun b hb => Or.inr hb).trans ?_
        refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum
            fun i _ => substitution_coefficient_estimates.mul_two_pow_le_imp_le_inv_two_pow (ideal_restriction_norm_bound i))
        simp [substitution_coefficient_estimates.weighted_sum_with_condition]
    _ = _ := by
        simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private theorem weighted_count_lower_bound {s l : ℕ} {x Z : ℝ≥0∞}
    (morphism_evaluation_at_points : substitution_coefficient_estimates.weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) = Z) (h_radial_scaling_diff : Z ≠ ⊤)
    (bound_monotone_exponent : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      substitution_coefficient_estimates.weighted_sum_with_condition p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i) b) ≤ 4 * Z)
    (k : ℕ) (hk : s * 4 * 2 ≤ 2 ^ k) :
    2⁻¹ * (Z * (1 - x)⁻¹) ≤ ∑' w, x ^ w * (({b : Fin s × Fin (2 ^ l) →₀ ℕ |
      Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w ∧
        ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ (l + 2 * k) * p ^ 2 ^ l}.ncard : ℕ) :
        ℝ≥0∞) := by
  have left_kernel_of_one_minus_eps : 2⁻¹ * Z ≤ substitution_coefficient_estimates.weighted_sum_with_condition p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
      ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) := by
    have h1 := measure_subadditivity_witt_vector_approximation_2 p x (fun _ => True)
      (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤
          (l + 2 * k) * p ^ 2 ^ l)
      (fun i b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i) b)
          fun b _ => by
        by_cases h : ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ (l + 2 * k) * p ^ 2 ^ l
        · exact Or.inl h
        · simp only [not_forall, not_le] at h
          exact Or.inr h
    rw [morphism_evaluation_at_points] at h1
    have h2 : ∑ i : Fin s, substitution_coefficient_estimates.weighted_sum_with_condition p (m := 2 ^ l) x
        (fun b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i) b) ≤
            2⁻¹ * Z := by
      calc _ ≤ ∑ _i : Fin s, 4 * Z * 2⁻¹ ^ k := Finset.sum_le_sum fun i _ => by
              have h := substitution_coefficient_estimates.mul_two_pow_le_imp_le_inv_two_pow (bound_monotone_exponent i (2 * k))
              rwa [Nat.mul_div_cancel_left k two_pos] at h
        _ = ((s * 4 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * Z := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 * Z :=
            mul_le_mul_left
              (substitution_coefficient_estimates.nat_ineq_to_ennreal_scaled
                  (by rw [pow_one, one_mul]; exact hk)) _
        _ = 2⁻¹ * Z := by rw [Nat.cast_one, one_mul, pow_one]
    have h4 : 2⁻¹ * Z + 2⁻¹ * Z ≤ substitution_coefficient_estimates.weighted_sum_with_condition p x
        (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
        ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) + 2⁻¹ * Z := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact h1.trans (add_le_add le_rfl h2)
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) h_radial_scaling_diff) h4
  calc 2⁻¹ * (Z * (1 - x)⁻¹) = 2⁻¹ * Z * (1 - x)⁻¹ := (mul_assoc _ _ _).symm
    _ ≤ substitution_coefficient_estimates.weighted_sum_with_condition p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) * (1 -
              x)⁻¹ :=
        mul_le_mul_left left_kernel_of_one_minus_eps _
    _ = ∑' w, x ^ w * substitution_coefficient_estimates.set_indicator_sum {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight
        (number_field_height_closure.secondary_exponent p) b ≤ w ∧
          ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ (l + 2 * k) * p ^ 2 ^ l} :=
        (substitution_coefficient_estimates.weighted_sum_identity_substitution_coefficient_estimates p x _).symm
    _ = _ := by
        refine tsum_congr fun w => ?_
        rw [substitution_coefficient_estimates.ncard_eq_indicator_sum_finite
          ((substitution_coefficient_estimates.weight_bounded_set_finite_substitution_coefficient_estimates p _ _ w).subset fun b hb => hb.1)]

private theorem tsum_additivity_bound {x β γ : ℝ≥0∞} {B C : ℕ → ℕ} (hB : ∑' w, x ^ w * (B w : ℝ≥0∞) ≤ β)
    (hC : ∑' w, x ^ w * (C w : ℝ≥0∞) ≤ γ) : ∑' w, x ^ w * ((B w + C w : ℕ) : ℝ≥0∞) ≤ β + γ := by
  calc _ = ∑' w, x ^ w * (B w : ℝ≥0∞) + ∑' w, x ^ w * (C w : ℝ≥0∞) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun w => ?_
        push_cast
        ring
    _ ≤ β + γ := add_le_add hB hC

private theorem power_inequality_s_4_8s (s : ℕ) : s * 4 * 8 ^ s * 2 ^ 3 ≤ 1 * 2 ^ (5 * s + 5) := by
  have hs : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  calc s * 4 * 8 ^ s * 2 ^ 3 ≤ 2 ^ s * 4 * 8 ^ s * 2 ^ 3 := by gcongr
    _ = 2 ^ (4 * s + 5) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
        ring
    _ ≤ 1 * 2 ^ (5 * s + 5) := by
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem main_implication_chain_bounded_lattice : main_implication_chain_1_number_field_approximation_and_witt_vectors := by
  intro hM hD p _ s l y H hs hl hH
  obtain ⟨x, hx0, hx1, h_prod_ne_zero, h_z_nonneg, h_bound_27, htail⟩ := hM p s l hl
  have bound_monotone_exponent := fun (i : Fin s) (y : ℕ) => (htail i y).1
  have ideal_restriction_norm_bound := fun i : Fin s => hD p s l x hl hx0 hx1 h_prod_ne_zero i y
  rw [show l + 10 * s + 10 = l + 2 * (5 * s + 5) by ring]
  have h_weighted_sum_ne_zero : substitution_coefficient_estimates.weighted_sum_with_condition p (s := s) (m := 2 ^ l) x
      (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero h_z_nonneg (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have weighted_sum_ne_top : substitution_coefficient_estimates.weighted_sum_with_condition p (s := s) (m := 2 ^ l) x
      (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top h_bound_27 (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  refine substitution_coefficient_estimates.exists_lt_of_tsum_sandwich (x := x)
    (Q := substitution_coefficient_estimates.weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)
    (a := ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3) (b := 2⁻¹) _ _ h_weighted_sum_ne_zero weighted_sum_ne_top ?_ ?_ ?_
  · refine (tsum_additivity_bound (weighted_count_upper_bound_witt_vector_approximation_2 p bound_monotone_exponent (5 * s + 5)) (weighted_count_upper_bound_2 p (H := H) ideal_restriction_norm_bound)).trans ?_
    have c1 : ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (5 * s + 5) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 :=
      substitution_coefficient_estimates.nat_ineq_to_ennreal_scaled (power_inequality_s_4_8s s)
    have c2 : ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y ≤ ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      refine substitution_coefficient_estimates.nat_ineq_to_ennreal_scaled ?_
      calc H * s * 16 * 2 ^ 3 = 2 * (64 * s * H) := by ring
        _ ≤ 2 * 2 ^ 2 ^ y := Nat.mul_le_mul_left 2 hH
    generalize substitution_coefficient_estimates.weighted_sum_with_condition p (s := s) (m := 2 ^ l) x
        (fun _ => True) * (1 - x)⁻¹ = Z' at *
    calc _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' + ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' :=
          add_le_add (mul_le_mul_left c1 _) (mul_le_mul_left c2 _)
      _ = _ := by push_cast; ring
  · refine weighted_count_lower_bound p rfl h_bound_27 bound_monotone_exponent (5 * s + 5) ?_
    have pfaffian_as_determinant_of_submatrix : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    calc s * 4 * 2 ≤ 2 ^ s * 2 ^ 3 := by omega
      _ = 2 ^ (s + 3) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (5 * s + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤ ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := substitution_coefficient_estimates.inv_two_pow_le_imp_mul_le h1
    omega

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
