module
public import Proofs.congruence_lattice_membership
public import Proofs.theta_quasi_periodicity

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem add_mul_lt_bound {a M s : ℕ} (ha : a < M) (hs : s < 2) : a + M * s < 2 * M := by
  interval_cases s <;> omega

private def mod_lift_pair (M : ℕ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M)
    (hb : ∀ j, b j < M) (c : derivation_rank_kernel_structure g 2) : derivation_rank_kernel_structure g (2 * M) :=
  (fun j => ⟨a j + M * (c.1 j : ℕ), add_mul_lt_bound (ha j) (c.1 j).isLt⟩,
    fun j => ⟨b j + M * (c.2 j : ℕ), add_mul_lt_bound (hb j) (c.2 j).isLt⟩)

private theorem quadratic_form_split (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm)
    (u α z γ : Fin g → ℂ) :
    Real.pi * I * ((u + α) ⬝ᵥ τ *ᵥ (u + α)) + 2 * Real.pi * I * ((u + α) ⬝ᵥ (z + γ)) =
      (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + γ))) +
      (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + τ *ᵥ α + γ))) := by
  have h1 : α ᵥ* τ = τ *ᵥ α := by rw [← vecMul_transpose, hτ.eq]
  have hsym : α ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α := by
    rw [dotProduct_mulVec, h1, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [hsym]
  ring

private theorem gauss_sum_decomposition_gaussian_theta_transformations (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M)
    (c : derivation_rank_kernel_structure g 2) :
    theta_series_with_shift_gaussian_theta_transformations_3 (2 * M) τ z (mod_lift_pair M a b ha hb c) =
      exp (Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ τ *ᵥ fun j => (a j : ℂ) / (2 * M)) +
          2 * Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ
            (z + ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2)))) *
        theta_series_with_shift_gaussian_theta_transformations_3 2 τ (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          fun j => (b j : ℂ) / (2 * M)) c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold theta_series_with_shift_gaussian_theta_transformations_3
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add]
  have boolean_component_weight : (fun j => (n j : ℂ) + (((mod_lift_pair M a b ha hb c).1 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) +
        fun j => (a j : ℂ) / (2 * M) := by
    funext j
    simp only [mod_lift_pair, Pi.add_apply]
    push_cast
    field_simp
    ring
  have hw : (fun j => z j + (((mod_lift_pair M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [mod_lift_pair, Pi.add_apply]
    push_cast
    field_simp
  have exists_lift_with_decomposition : (fun j => (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
      fun j => (b j : ℂ) / (2 * M)) j + ((c.2 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  simp only []
  rw [boolean_component_weight, hw, exists_lift_with_decomposition, quadratic_form_split τ hτ]

private theorem bilinear_form_integer_scaling (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    shift_vector τ (fun j => k * p j) (fun j => k * q j) = (k : ℂ) • shift_vector τ p q := by
  ext i
  simp only [shift_vector, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    Int.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private def phase_exponent (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) : ℂ :=
  -(Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((2 * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ z) +
    2 * Real.pi * I * (((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) -
      (fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => (b j : ℂ) / (2 * M))

private theorem dot_product_halves_identity (p : Fin g → ℤ) (t : Fin g → Fin 2) :
    ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => ((t j : ℕ) : ℂ) / 2) =
      ((∑ j, p j * ((t j : ℕ) : ℤ) : ℤ) : ℂ) := by
  simp only [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem gauss_sum_shift_identity_gaussian_theta_transformations_3 (M : ℕ) (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M) (c : derivation_rank_kernel_structure g 2) :
    theta_series_with_shift_gaussian_theta_transformations_3 (2 * M) τ (z + shift_vector τ (fun j => 2 * p j) (fun j => 2 * q j))
        (mod_lift_pair M a b ha hb c) =
      exp (phase_exponent M τ z p q a b) *
        theta_series_with_shift_gaussian_theta_transformations_3 (2 * M) τ z (mod_lift_pair M a b ha hb c) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [theta_quasi_periodicity_main g (2 * M) τ z _ _ _ hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have h1 : (fun j => z j + (((mod_lift_pair M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [mod_lift_pair, Pi.add_apply]
    push_cast
    field_simp
  have h2 : (fun j => (((mod_lift_pair M a b ha hb c).1 j : ℕ) : ℂ) / ((2 * M : ℕ) : ℂ)) =
      (fun j => (a j : ℂ) / (2 * M)) + fun j => ((c.1 j : ℕ) : ℂ) / 2 := by
    funext j
    simp only [mod_lift_pair, Pi.add_apply]
    push_cast
    field_simp
  have h3 : ((fun j => ((c.1 j : ℕ) : ℂ) / 2) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    rw [dotProduct_comm, dot_product_halves_identity]
    push_cast
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  simp only [dotProduct_add, add_dotProduct, dot_product_halves_identity, h3, phase_exponent]
  push_cast
  ring

public theorem trivial_congruence_lattice_implication : congruence_lattice_implication_chain := by
  intro aux_combined nonvanishing_period g N τ z z' hN hN2 hτ log_height_div
  obtain ⟨M, rfl⟩ := hN2
  have hM : 0 < M := by omega
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨κ, h_nonneg_expression, hκ⟩ := log_height_div
  have h_obtained_11 : ∀ c, theta_series_with_shift_gaussian_theta_transformations_3 (2 * M) τ z' c = κ * theta_series_with_shift_gaussian_theta_transformations_3 (2 * M) τ z c :=
    fun c => congrFun hκ c
  have h0 : ∀ (w : Fin g → ℂ) (c : derivation_rank_kernel_structure g 2),
      theta_series_with_shift_gaussian_theta_transformations_3 (2 * M) τ w (mod_lift_pair M 0 0 (fun _ => hM) (fun _ => hM) c) =
        theta_series_with_shift_gaussian_theta_transformations_3 2 τ w c := by
    intro w c
    rw [gauss_sum_decomposition_gaussian_theta_transformations M hM τ hτ.1 w 0 0 _ _ c]
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div]
    rw [show (fun _ : Fin g => (0 : ℂ)) = 0 from rfl]
    simp
  obtain ⟨p, q, hz'⟩ := aux_combined g τ z z' hτ ⟨κ, h_nonneg_expression, funext fun c => by
    simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul]
    rw [← h0, ← h0, h_obtained_11]⟩
  have h_det_bound : z' = z + shift_vector τ (fun j => 2 * p j) (fun j => 2 * q j) := by
    rw [hz', bilinear_form_integer_scaling]
    norm_num
  have trace_bound_condition : ∀ (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M),
      exp (phase_exponent M τ z p q a b) = κ := by
    intro a b ha hb
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (nonvanishing_period g 2 τ
      (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) + fun j => (b j : ℂ) / (2 * M))
      two_pos dvd_rfl hτ)
    have kernel_nonzero : theta_series_with_shift_gaussian_theta_transformations_3 (2 * M) τ z (mod_lift_pair M a b ha hb c) ≠ 0 := by
      rw [gauss_sum_decomposition_gaussian_theta_transformations M hM τ hτ.1 z a b ha hb c]
      exact mul_ne_zero (Complex.exp_ne_zero _) hc
    have := h_obtained_11 (mod_lift_pair M a b ha hb c)
    rw [h_det_bound, gauss_sum_shift_identity_gaussian_theta_transformations_3 M hM τ hτ.1 z p q a b ha hb c] at this
    exact mul_right_cancel₀ kernel_nonzero this
  have log_height_division_bound : ∀ j, (∃ m : ℤ, q j = M * m) ∧ ∃ m : ℤ, p j = M * m := by
    intro j
    rcases Nat.lt_or_ge 1 M with h1 | h1
    · have ha : ∀ i, (Pi.single j 1 : Fin g → ℕ) i < M := fun i => by
        rcases eq_or_ne i j with rfl | hij
        · simpa using h1
        · simpa [hij] using hM
      have e0 := trace_bound_condition 0 0 (fun _ => hM) (fun _ => hM)
      have e1 := trace_bound_condition _ 0 ha (fun _ => hM)
      have e2 := trace_bound_condition 0 _ (fun _ => hM) ha
      rw [← e0, Complex.exp_eq_exp_iff_exists_int] at e1 e2
      obtain ⟨m1, hm1⟩ := e1
      obtain ⟨double_poly_map, exponential_inverse_for_level_two⟩ := e2
      simp only [phase_exponent] at hm1 exponential_inverse_for_level_two
      have integral_valued_implies_bounded_denominator : ((fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = q j / M := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
        simp only [Pi.single_eq_same]
        push_cast
        field_simp
      have hp1 : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) = p j / M := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
        simp only [Pi.single_eq_same]
        push_cast
        field_simp
      have norm_nonneg_z : ((fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = 0 := by
        simp [dotProduct]
      have coordinate_satisfies_H : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) = 0 := by
        simp [dotProduct]
      rw [integral_valued_implies_bounded_denominator, norm_nonneg_z, coordinate_satisfies_H] at hm1
      rw [hp1, norm_nonneg_z, coordinate_satisfies_H] at exponential_inverse_for_level_two
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have ceiling_quotient_formula : (q j : ℂ) / M = m1 := mul_left_cancel₀ hpi (by linear_combination hm1)
      have degree_formula_local_embedding_approximation : (p j : ℂ) / M = -double_poly_map := mul_left_cancel₀ hpi (by linear_combination -exponential_inverse_for_level_two)
      rw [div_eq_iff hM'] at ceiling_quotient_formula degree_formula_local_embedding_approximation
      refine ⟨⟨m1, ?_⟩, ⟨-double_poly_map, ?_⟩⟩
      · exact_mod_cast (by rw [ceiling_quotient_formula]; ring : (q j : ℂ) = M * m1)
      · exact_mod_cast (by rw [degree_formula_local_embedding_approximation]; push_cast; ring : (p j : ℂ) = M * (-double_poly_map : ℤ))
    · obtain rfl : M = 1 := by omega
      exact ⟨⟨q j, by simp⟩, ⟨p j, by simp⟩⟩
  choose q' hq' using fun j => (log_height_division_bound j).1
  choose p' hp' using fun j => (log_height_division_bound j).2
  refine ⟨p', q', ?_⟩
  rw [hz', show p = fun j => (M : ℤ) * p' j from funext hp',
    show q = fun j => (M : ℤ) * q' j from funext hq', bilinear_form_integer_scaling, smul_smul,
    show ((2 * M : ℕ) : ℂ) = 2 * ((M : ℤ) : ℂ) by push_cast; ring]

end bounded_height_framework.gaussian_theta_transformations
