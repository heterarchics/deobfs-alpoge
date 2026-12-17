module
public import Proofs.gowers_sphere_energy_bounds

public section

namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

namespace sphere_quadruple_bounds

private theorem singleton_set_ncard_le_one {α : Type*} {s : Set α} (c : α) (h : ∀ x ∈ s, x = c) :
    (s.ncard : ℝ) ≤ 1 := by
  have hle := Set.ncard_le_ncard (show s ⊆ {c} from fun x hx => h x hx) (Set.finite_singleton c)
  rw [Set.ncard_singleton] at hle
  exact_mod_cast hle

private theorem forward_backward_bound (hS : determinant_row_operations) (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ)
    (forward backward : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ))
    (forward_eq : ∀ p q r s, R p q r s → (r, s) = forward p q)
    (h_backward_unique : ∀ p q r s, R p q r s → (p, q) = backward r s) :
    quadruple_sum_with_relation d n R a ≤ l2_mass_on_sphere d n a ^ 2 := by
  have hbound := hS d n R 1 a
    (fun p _ q _ => singleton_set_ncard_le_one (forward p q) fun int_to_zmod_reduction h => forward_eq p q int_to_zmod_reduction.1 int_to_zmod_reduction.2 h.2.2)
    (fun r _ s _ => singleton_set_ncard_le_one (backward r s) fun scaled_rational_vector_pair h => h_backward_unique scaled_rational_vector_pair.1 scaled_rational_vector_pair.2 r s h.2.2)
  simpa using hbound

end sphere_quadruple_bounds

open sphere_quadruple_bounds in
theorem restricted_sumset_count_bound_gowers_sphere_energy_bounds_3 (hS : determinant_row_operations) (hQ : gowers_count_monotonicity_and_subadditivity) : sphere_quadruple_bounds := by
  intro d n a
  have h_c_prime : quadruple_sum_with_relation d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄) a ≤ l2_mass_on_sphere d n a ^ 2 :=
    forward_backward_bound hS d n _ a (fun p q => (p, q)) (fun r s => (r, s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hswap : quadruple_sum_with_relation d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃) a ≤ l2_mass_on_sphere d n a ^ 2 :=
    forward_backward_bound hS d n _ a (fun p q => (q, p)) (fun r s => (s, r))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hneg : quadruple_sum_with_relation d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) a ≤ l2_mass_on_sphere d n a ^ 2 :=
    forward_backward_bound hS d n _ a (fun p q => (-p, -q)) (fun r s => (-r, -s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have quadruple_sum_bound : quadruple_sum_with_relation d n (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a ≤ l2_mass_on_sphere d n a ^ 2 :=
    (hQ d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) (fun _ _ _ _ => False) a).2.2.trans_le hneg
  have hcover := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₃ ∧ x₂ = x₄) ∨ (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).1
    (by
      rintro x₁ x₂ x₃ x₄ ⟨hsum, h | h | h⟩
      · exact Or.inr (Or.inr ⟨by linear_combination h, by linear_combination h - hsum⟩)
      · exact Or.inl ⟨h, by linear_combination hsum - h⟩
      · exact Or.inr (Or.inl ⟨h, by linear_combination hsum - h⟩))
  have first_map_eq := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄)
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).2.1
  have h_second_in_k0 := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃)
    (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a).2.1
  linarith

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
