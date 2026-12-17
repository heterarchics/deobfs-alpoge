module
public import Proofs.bounded_height_diophantine

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

private theorem abs_poly_expression_bound {s : ℕ} (H E : ℕ) (q : Fin s → ℕ) (c : Fin s → ℤ) (β : ℤ)
    (n : Fin s → ℕ) (hq : ∀ i, q i ≤ H) (hc : ∀ i, |c i| ≤ H) (hβ : |β| ≤ H)
    (hn : ∀ i, n i ≤ E) :
    |β - ∑ i, c i * (q i : ℤ) ^ n i| ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
  have log_height_bound_2 : ∀ i, |c i * (q i : ℤ) ^ n i| ≤ ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
    intro i
    rw [abs_mul, abs_pow, Nat.abs_cast]
    have h_inv_ge_one : (q i : ℤ) ≤ (H : ℤ) + 1 := by exact_mod_cast (hq i).trans (Nat.le_succ H)
    have h1 : |c i| ≤ (H : ℤ) + 1 := by linarith [hc i]
    have h2 : (q i : ℤ) ^ n i ≤ ((H : ℤ) + 1) ^ E :=
      (pow_le_pow_left₀ (by positivity) h_inv_ge_one _).trans
        (pow_le_pow_right₀ (by linarith [Int.natCast_nonneg H]) (hn i))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc |β - ∑ i, c i * (q i : ℤ) ^ n i|
      ≤ |β| + |∑ i, c i * (q i : ℤ) ^ n i| := abs_sub _ _
    _ ≤ |β| + ∑ i, |c i * (q i : ℤ) ^ n i| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (H : ℤ) + ∑ _i : Fin s, ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        gcongr with i; exact log_height_bound_2 i
    _ ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

theorem restate_poly_bound (A : ℕ → ℕ) : computable_bound_implication A := by
  intro h_nonvanishing_frame h_intro_var_31 s L D H q C C' b hq h_remainder_bound hC hC' hb n z h_solution_exists
  obtain ⟨n', z₁, h_sum_extend, hn'⟩ := h_nonvanishing_frame s L D H q C C' b hq h_remainder_bound hC hC' hb n z h_solution_exists
  obtain ⟨-, -, -, -, -, -, hbound⟩ := h_intro_var_31 L D H C' hC'
  let w : Fin L → ℤ := fun r => b r - ∑ i, C r i * (q i : ℤ) ^ n' i
  have hwz : ∀ r, ∑ d, C' r d * z₁ d = w r := fun r => by
    have := h_sum_extend r
    simp only [w]
    linarith
  have hz_2 : ∀ r, |w r| ≤ (power_bound_height_and_lattice_definitions A s L H : ℤ) := fun r => by
    have := abs_poly_expression_bound H (auxiliary_height_bound_height_and_lattice_definitions A s L H) q (C r) (b r) n' h_remainder_bound (hC r) (hb r) hn'
    simp only [w, power_bound_height_and_lattice_definitions]
    push_cast
    exact this
  obtain ⟨z', hz', h_z_prime_2⟩ := hbound w (power_bound_height_and_lattice_definitions A s L H) hz_2 ⟨z₁, hwz⟩
  refine ⟨n', z', fun r => ?_, fun i => (hn' i).trans ?_, fun d => (h_z_prime_2 d).trans ?_⟩
  · have := hz' r
    simp only [w] at this
    linarith
  · unfold composite_bound_height_and_lattice_definitions
    omega
  · have hle : factorial_power_bound_height_and_lattice_definitions_4 L H + L * factorial_power_bound_height_and_lattice_definitions_4 L H * (power_bound_height_and_lattice_definitions A s L H + D * (H + 1) *
        factorial_power_bound_height_and_lattice_definitions_4 L H) ≤ composite_bound_height_and_lattice_definitions A s L D H := by
      unfold composite_bound_height_and_lattice_definitions
      rw [add_assoc]
      exact Nat.le_add_left _ _
    exact_mod_cast hle

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
