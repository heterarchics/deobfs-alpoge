module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.theta_series_modular

open Matrix Complex

variable {g M : ℕ}

def theta_exponential_factor (τ : Matrix (Fin g) (Fin g) ℂ) (u w : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ w))

def system_power_series (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (A B : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, theta_exponential_factor τ (fun j => (n j : ℂ) + (A j : ℂ) / M) (fun j => z j + (B j : ℂ) / M)

theorem truncated_statement_theta_series_modular (hM : 0 < M) (x : ℤ) :
    haveI := NeZero.of_pos hM; (((Fin.intCast x : Fin M) : ℕ) : ℤ) = x % M := by
  haveI := NeZero.of_pos hM
  rw [show ((Fin.intCast x : Fin M) : ℕ) = (x % M).toNat from Fin.val_intCast x]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hM.ne'))

theorem theta_series_modular_reduction (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ z (dual_integer_weight_pair hM n) =
      system_power_series M τ (fun j => n (.inl j) % M) (fun j => n (.inr j) % M) z := by
  have h1 : ∀ x : ℤ, (((haveI := NeZero.of_pos hM; (Fin.intCast x : Fin M)) : ℕ) : ℂ) = ((x % M : ℤ) : ℂ) :=
    fun x => by rw [← truncated_statement_theta_series_modular hM x, Int.cast_natCast]
  unfold theta_series_with_shift_gaussian_theta_transformations_3 system_power_series dual_integer_weight_pair
  simp only [h1, theta_exponential_factor]

theorem theta_shift_periodicity (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (A k B : Fin g → ℤ) (z : Fin g → ℂ) :
    system_power_series M τ (fun j => A j + M * k j) B z = system_power_series M τ A B z := by
  have omega1_relation : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold system_power_series
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun n => ?_
  congr 1
  funext j
  simp only [Equiv.coe_addRight, Pi.add_apply]
  push_cast
  field_simp
  ring

theorem theta_shift_B_translation (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (A B m : Fin g → ℤ) (z : Fin g → ℂ) :
    system_power_series M τ A (fun j => B j + M * m j) z =
      exp (2 * Real.pi * I * ∑ j, (A j : ℂ) / M * m j) * system_power_series M τ A B z := by
  have omega1_relation : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold system_power_series
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [theta_exponential_factor]
  rw [← exp_add]
  have hw : (fun j => z j + ((B j + M * m j : ℤ) : ℂ) / M) = (fun j => z j + (B j : ℂ) / M) + fun j => (m j : ℂ) := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    field_simp
    ring
  have hint : ((fun j => (n j : ℂ) + (A j : ℂ) / M) ⬝ᵥ fun j => (m j : ℂ)) =
      ((∑ j, n j * m j : ℤ) : ℂ) + ∑ j, (A j : ℂ) / M * m j := by
    simp only [dotProduct]
    push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hw, dotProduct_add, hint]
  have h1 : exp (2 * Real.pi * I * ((∑ j, n j * m j : ℤ) : ℂ)) = 1 := by
    rw [show 2 * Real.pi * I * ((∑ j, n j * m j : ℤ) : ℂ) = ((∑ j, n j * m j : ℤ) : ℂ) * (2 * Real.pi * I) by ring]
    exact exp_int_mul_two_pi_mul_I _
  have h2 : Real.pi * I * ((fun j => (n j : ℂ) + (A j : ℂ) / M) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ) + (A j : ℂ) / M) +
      2 * Real.pi * I * (((fun j => (n j : ℂ) + (A j : ℂ) / M) ⬝ᵥ fun j => z j + (B j : ℂ) / M) +
        (((∑ j, n j * m j : ℤ) : ℂ) + ∑ j, (A j : ℂ) / M * m j)) =
      2 * Real.pi * I * ((∑ j, n j * m j : ℤ) : ℂ) + (2 * Real.pi * I * ∑ j, (A j : ℂ) / M * m j +
        (Real.pi * I * ((fun j => (n j : ℂ) + (A j : ℂ) / M) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ) + (A j : ℂ) / M) +
          2 * Real.pi * I * ((fun j => (n j : ℂ) + (A j : ℂ) / M) ⬝ᵥ fun j => z j + (B j : ℂ) / M))) := by ring
  rw [h2, exp_add, h1, one_mul]

theorem theta_factor_symmetric_transformation (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τᵀ = τ) (u α w : Fin g → ℂ) :
    theta_exponential_factor τ u (w + τ *ᵥ α) =
      exp (-(Real.pi * I * (α ⬝ᵥ τ *ᵥ α)) - 2 * Real.pi * I * (α ⬝ᵥ w)) * theta_exponential_factor τ (u + α) w := by
  unfold theta_exponential_factor
  rw [← exp_add]
  congr 1
  have hs : α ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ, dotProduct_comm]
  rw [dotProduct_add, add_dotProduct, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add, hs]
  ring

theorem theta_series_full_transformation (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τᵀ = τ) (A B C D : Fin g → ℤ)
    (z : Fin g → ℂ) :
    system_power_series M τ A B (fun j => z j + (τ *ᵥ fun i => (C i : ℂ) / M) j + (D j : ℂ) / M) =
      exp (-(Real.pi * I * ((fun i => (C i : ℂ) / M) ⬝ᵥ τ *ᵥ fun i => (C i : ℂ) / M)) -
        2 * Real.pi * I * ((fun i => (C i : ℂ) / M) ⬝ᵥ fun j => z j + ((B j + D j : ℤ) : ℂ) / M)) *
        system_power_series M τ (fun j => A j + C j) (fun j => B j + D j) z := by
  have omega1_relation : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold system_power_series
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hw : (fun j => z j + (τ *ᵥ fun i => (C i : ℂ) / M) j + (D j : ℂ) / M + (B j : ℂ) / M) =
      (fun j => z j + ((B j + D j : ℤ) : ℂ) / M) + τ *ᵥ fun i => (C i : ℂ) / M := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  have hu : (fun j => (n j : ℂ) + ((A j + C j : ℤ) : ℂ) / M) =
      (fun j => (n j : ℂ) + (A j : ℂ) / M) + fun i => (C i : ℂ) / M := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  simp only [hw, hu, theta_factor_symmetric_transformation τ hτ]

def pairing_modular_form (M : ℕ) (v : Fin g ⊕ Fin g → ℤ) : ℚ :=
  ∑ j, ((v (.inl j) % M : ℤ) : ℚ) / M * ((v (.inr j) / M : ℤ) : ℚ)

def bilinear_form_on_lattice (M : ℕ) (n n' : Fin g ⊕ Fin g → ℤ) : ℚ :=
  ∑ j, (n' (.inl j) : ℚ) / M * ((n (.inr j) : ℚ) / M)

theorem theta_series_phase_decomposition (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℤ)
    (z : Fin g → ℂ) : theta_series_with_shift_gaussian_theta_transformations_3 M τ z (dual_integer_weight_pair hM v) =
      exp (2 * Real.pi * I * -(pairing_modular_form M v : ℂ)) * system_power_series M τ (fun j => v (.inl j)) (fun j => v (.inr j)) z := by
  have h1 : system_power_series M τ (fun j => v (.inl j)) (fun j => v (.inr j)) z =
      system_power_series M τ (fun j => v (.inl j) % M + M * (v (.inl j) / M))
        (fun j => v (.inr j) % M + M * (v (.inr j) / M)) z := by
    simp only [Int.emod_add_mul_ediv]
  rw [h1, theta_shift_periodicity hM τ (fun j => v (.inl j) % M) (fun j => v (.inl j) / M),
    theta_shift_B_translation hM τ (fun j => v (.inl j) % M) (fun j => v (.inr j) % M) (fun j => v (.inr j) / M),
    theta_series_modular_reduction hM, ← mul_assoc, ← exp_add]
  have h2 : 2 * Real.pi * I * -(pairing_modular_form M v : ℂ) +
      2 * Real.pi * I * ∑ j, ((v (.inl j) % M : ℤ) : ℂ) / M * ((v (.inr j) / M : ℤ) : ℂ) = 0 := by
    simp only [pairing_modular_form]
    push_cast
    ring
  rw [h2, exp_zero, one_mul]

theorem dual_functional_shift_identity (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM) = system_power_series M τ (fun _ => 0) (fun _ => 0) z := by
  unfold theta_series_with_shift_gaussian_theta_transformations_3 system_power_series
  simp [zero_cocycle, theta_exponential_factor]

theorem exponential_phase_rearrangement (ε₁ ε₂ ε₃ d X Y S₁ S₂ : ℂ) :
    exp (2 * Real.pi * I * -ε₁) * (exp (X - 2 * Real.pi * I * (Y + d)) * S₁) * (exp (2 * Real.pi * I * -ε₂) * S₂) =
      exp (2 * Real.pi * I * (ε₃ - ε₁ - ε₂ - d)) * (exp (2 * Real.pi * I * -ε₃) * S₁) *
        (exp (X - 2 * Real.pi * I * Y) * S₂) := by
  rw [show exp (2 * Real.pi * I * -ε₁) * (exp (X - 2 * Real.pi * I * (Y + d)) * S₁) *
      (exp (2 * Real.pi * I * -ε₂) * S₂) = exp (2 * Real.pi * I * -ε₁ + (X - 2 * Real.pi * I * (Y + d)) +
        2 * Real.pi * I * -ε₂) * (S₁ * S₂) by rw [exp_add, exp_add]; ring,
    show exp (2 * Real.pi * I * (ε₃ - ε₁ - ε₂ - d)) * (exp (2 * Real.pi * I * -ε₃) * S₁) *
      (exp (X - 2 * Real.pi * I * Y) * S₂) = exp (2 * Real.pi * I * (ε₃ - ε₁ - ε₂ - d) + 2 * Real.pi * I * -ε₃ +
        (X - 2 * Real.pi * I * Y)) * (S₁ * S₂) by rw [exp_add, exp_add]; ring]
  congr 2
  ring

public theorem _root_.bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_main_theorem_theta_series_modular : dual_theta_multiplication_formula_alias := by
  intro g M hM τ hτ n n'
  have omega1_relation : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsym : τᵀ = τ := hτ.1
  refine ⟨pairing_modular_form M (n + n') - pairing_modular_form M n - pairing_modular_form M n' - bilinear_form_on_lattice M n n', fun z => ?_, fun l hl => ?_⟩
  · have hP : (z + affine_transform τ fun j => (n' j : ℚ) / M) =
        fun j => z j + (τ *ᵥ fun i => (n' (.inl i) : ℂ) / M) j + (n' (.inr j) : ℂ) / M := by
      funext j
      simp only [affine_transform, fromCols_mulVec, one_mulVec, Pi.add_apply, Function.comp_def]
      push_cast
      ring
    rw [hP, theta_series_phase_decomposition hM τ n, theta_series_phase_decomposition hM τ n',
      theta_series_phase_decomposition hM τ (n + n'), dual_functional_shift_identity hM,
      theta_series_full_transformation hM τ hsym (fun j => n (.inl j)) (fun j => n (.inr j)) (fun i => n' (.inl i))
        (fun j => n' (.inr j)),
      theta_series_full_transformation hM τ hsym (fun _ => 0) (fun _ => 0) (fun i => n' (.inl i)) (fun j => n' (.inr j))]
    have hd : ((fun i => (n' (.inl i) : ℂ) / M) ⬝ᵥ fun j => z j + ((n (.inr j) + n' (.inr j) : ℤ) : ℂ) / M) =
        ((fun i => (n' (.inl i) : ℂ) / M) ⬝ᵥ fun j => z j + ((0 + n' (.inr j) : ℤ) : ℂ) / M) +
          (bilinear_form_on_lattice M n n' : ℂ) := by
      simp only [dotProduct, bilinear_form_on_lattice]
      push_cast
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hd]
    simp only [Pi.add_apply, zero_add]
    push_cast
    exact exponential_phase_rearrangement _ _ _ _ _ _ _ _
  · refine ⟨-∑ j, n (.inl j) / M * l (.inr j), ?_⟩
    have h_m_le_z : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [pairing_modular_form, bilinear_form_on_lattice, swap_properties, Pi.add_apply, hl, Int.add_mul_emod_self_left,
      Int.add_mul_ediv_left _ _ h_m_le_z, Int.mul_emod_right, Int.cast_zero, zero_div, zero_mul,
      Finset.sum_const_zero, sub_zero]
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn : (n (.inl j) : ℚ) = ((n (.inl j) % M : ℤ) : ℚ) + M * ((n (.inl j) / M : ℤ) : ℚ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (n (.inl j)) M).symm
    rw [hn]
    field_simp
    ring

end bounded_height_framework_2.gaussian_theta_transformations.Dual.theta_series_modular
