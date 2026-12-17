import Proofs.monomial_energy_height
import Proofs.log_height_subadditivity
import Proofs.height_subadditivity
import Proofs.height_normalization

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

private theorem absolute_value_zero_le_zero {K : Type} [Field K] [NumberField K] : log_height_single_element (0 : K) ≤ 0 := by
  have := (height_axioms_height_and_lattice_definitions_2 K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem absolute_value_one_le_zero {K : Type} [Field K] [NumberField K] : log_height_single_element (1 : K) ≤ 0 := by
  have := (height_axioms_height_and_lattice_definitions_2 K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem absolute_value_integer_mul_subadditive {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : log_height_single_element ((z : K) * y) ≤ D₀ + log_height_single_element y := by
  have h0 := ((height_subadditivity_from_normalization height_normalization_conjecture_theorem) K (z : K) y).1
  have h1 := (height_axioms_height_and_lattice_definitions_2 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem log_two_le_one_height_and_lattice_definitions : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem absolute_value_coefficient_bound_linear_combination {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, log_height_single_element (P.coeff l) ≤ F) (hQ : ∀ i l, log_height_single_element ((Q i).coeff l) ≤ F)
    (ha : ∀ i, log_height_single_element (a i) ≤ A) (l : ℕ) :
    log_height_single_element ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (height_subadditivity_from_normalization height_normalization_conjecture_theorem) K y z
  have h_x_le_qx : ∀ i, log_height_single_element ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact absolute_value_zero_le_zero.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have log_height_bound_2 : ∀ i, log_height_single_element (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (h_x_le_qx i))
  have hsum := (height_axioms_height_and_lattice_definitions_2 K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, log_height_single_element (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_height_bound_2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have nonvanishing_log_representation := log_two_le_one_height_and_lattice_definitions
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one_height_and_lattice_definitions
  have h4 := hP l
  nlinarith

private theorem recursive_polynomial_coefficient_bound {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, log_height_single_element (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      log_height_single_element ((recursive_polynomial_construction_height_and_lattice_definitions D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [recursive_polynomial_construction_height_and_lattice_definitions] using absolute_value_zero_le_zero
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have reduce_polynomial_identity_to_S : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [recursive_polynomial_construction_height_and_lattice_definitions]
    split_ifs with opaque_X_property_from_group_data hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact absolute_value_one_le_zero.trans hB
        · exact absolute_value_zero_le_zero.trans hB
      · rw [coeff_zero]
        exact absolute_value_zero_le_zero.trans hB
    · refine (absolute_value_coefficient_bound_linear_combination _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans reduce_polynomial_identity_to_S
      have := absolute_value_integer_mul_subadditive (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (absolute_value_coefficient_bound_linear_combination _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans reduce_polynomial_identity_to_S
      have := absolute_value_integer_mul_subadditive (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact absolute_value_zero_le_zero.trans hB

theorem coefficient_height_bound_recursive_polys {K : Type} [Field K] [NumberField K] {s m : ℕ} (D₀ h : ℕ)
    (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, log_height_single_element (c i) ≤ h) (a b : Fin s → Fin (2 * linear_bound_s_D0 s D₀)) (l : ℕ) :
    log_height_single_element ((matrix_from_recursive_polys D₀ c e a b).coeff l) ≤ bound_s_m_D0_h s m D₀ h := by
  have hR := recursive_polynomial_coefficient_bound (linear_bound_s_D0 s D₀) D₀ h c e he hc (bound_s_D0 s D₀)
  simp only [matrix_from_recursive_polys, finsetSum_coeff, coeff_C_mul]
  have log_height_bound_2 : ∀ i, log_height_single_element (c i * (recursive_polynomial_construction_height_and_lattice_definitions (linear_bound_s_D0 s D₀) c e (bound_s_D0 s D₀)
      (centered_index_map (linear_bound_s_D0 s D₀) a + e i) b).coeff l) ≤
      h + bound_s_D0 s D₀ * ((m : ℝ) + 1) ^ bound_s_D0 s D₀ * (h + D₀ + 1) :=
    fun i => ((height_subadditivity_from_normalization height_normalization_conjecture_theorem) K _ _).1.trans
      (add_le_add (hc i) (hR _ _ _))
  have hsum := (height_axioms_height_and_lattice_definitions_2 K).1 (Fin m) Finset.univ (fun i => c i *
    (recursive_polynomial_construction_height_and_lattice_definitions (linear_bound_s_D0 s D₀) c e (bound_s_D0 s D₀)
      (centered_index_map (linear_bound_s_D0 s D₀) a + e i) b).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_height_bound_2 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (m : ℝ) * Real.log 2 ≤ m :=
    mul_le_of_le_one_right (Nat.cast_nonneg m) log_two_le_one_height_and_lattice_definitions
  have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ bound_s_D0 s D₀ := by positivity
  have opaque_X_property_from_group_data : (h : ℝ) + bound_s_D0 s D₀ * ((m : ℝ) + 1) ^ bound_s_D0 s D₀ * (h + D₀ + 1)
      + 1 ≤ ((m : ℝ) + 1) ^ bound_s_D0 s D₀ * (bound_s_D0 s D₀ * (h + D₀ + 1) + 1)
        + h + 1 := by nlinarith
  have hout := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (Nat.cast_nonneg (α := ℝ) m)
  unfold bound_s_m_D0_h
  push_cast
  nlinarith

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
