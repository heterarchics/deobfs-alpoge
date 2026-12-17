import Proofs.filtered_witt_vector_poly

noncomputable section

namespace multivariate_polynomial_homogeneous.substitution_coefficient_estimates

open MvPolynomial valuation_weight_filtration

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def degree_weight_function_witt_verschiebung_filtration {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def lattice_linear_form {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (number_field_height_closure.secondary_exponent p) b +
    ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * Finsupp.weight (number_field_height_closure.modified_weight p i) b

def polynomial_support_condition {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : number_field_height_closure.filtered_ring K R s H)
    {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (Q : number_field_height_closure.mv_polynomial_indexed R s m) : Prop :=
  ∀ b, (lattice_linear_form p g α i₀ x b < 0 → Q.coeff b = 0) ∧
    Q.coeff b ∈ Φ.space (lattice_linear_form p g α i₀ x b).toNat

section parameter_constraints_main_result_estimates

variable {p} {s m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime]

private theorem lattice_linear_form_additive (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    lattice_linear_form p g α i₀ (x + y) (b₁ + b₂) = lattice_linear_form p g α i₀ x b₁ + lattice_linear_form p g α i₀ y b₂ := by
  simp only [lattice_linear_form, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

private theorem aux_function_additive_shift (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    lattice_linear_form p g α i₀ y b = lattice_linear_form p g α i₀ x b + (y - x) := by
  simp only [lattice_linear_form]
  ring

private theorem aux_function_zero_base (x : ℤ) : lattice_linear_form p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [lattice_linear_form]

private theorem aux_function_single_coeff (x : ℤ) (v : Fin s × Fin m) :
    lattice_linear_form p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [lattice_linear_form, Finsupp.weight_apply, Finsupp.sum_single_index, number_field_height_closure.secondary_exponent,
      number_field_height_closure.modified_weight]

end parameter_constraints_main_result_estimates

section diophantine_approximation_main_results

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : number_field_height_closure.filtered_ring K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

private theorem constant_poly_in_relation {D : ℕ} {r : R} (hr : r ∈ Φ.space D) :
    polynomial_support_condition p K Φ g α i₀ D (C r : number_field_height_closure.mv_polynomial_indexed R s m) := by
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [aux_function_zero_base]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

private theorem relation_mul_closed {x y : ℤ} {P Q : number_field_height_closure.mv_polynomial_indexed R s m}
    (hP : polynomial_support_condition p K Φ g α i₀ x P) (hQ : polynomial_support_condition p K Φ g α i₀ y Q) :
    polynomial_support_condition p K Φ g α i₀ (x + y) (P * Q) := by
  intro c
  have key : ∀ c₁ c₂, c₁ + c₂ = c →
      (lattice_linear_form p g α i₀ (x + y) c < 0 → P.coeff c₁ * Q.coeff c₂ = 0) ∧
        P.coeff c₁ * Q.coeff c₂ ∈ Φ.space (lattice_linear_form p g α i₀ (x + y) c).toNat := by
    rintro c₁ c₂ rfl
    rw [lattice_linear_form_additive]
    by_cases h₁ : lattice_linear_form p g α i₀ x c₁ < 0
    · simp [(hP c₁).1 h₁]
    by_cases h₂ : lattice_linear_form p g α i₀ y c₂ < 0
    · simp [(hQ c₂).1 h₂]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    rw [Int.toNat_add (by omega) (by omega)]
    exact Φ.mul_mem (hP c₁).2 (hQ c₂).2
  rw [coeff_mul]
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q.1 q.2 (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q.1 q.2 (by simpa using hq)).2⟩

end diophantine_approximation_main_results

def graded_ideal_def {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : number_field_height_closure.filtered_ring K R s H) (m g α : ℕ) (i₀ : Fin s) :
    step_function_structure_entropy_decomposition_determinant (number_field_height_closure.mv_polynomial_indexed R s m) where
  F x :=
    { carrier := {Q | polynomial_support_condition p K Φ g α i₀ x Q}
      add_mem' := fun h₁ h₂ b =>
        ⟨fun h => by simp [(h₁ b).1 h, (h₂ b).1 h], by simpa using add_mem (h₁ b).2 (h₂ b).2⟩
      zero_mem' := fun b => by simp
      neg_mem' := fun h b => ⟨fun hb => by simp [(h b).1 hb], by simpa using neg_mem (h b).2⟩ }
  one := show polynomial_support_condition p K Φ g α i₀ 0 1 by simpa using constant_poly_in_relation Φ g α i₀ (m := m) (D := 0) Φ.one_mem
  mul := relation_mul_closed Φ g α i₀

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : number_field_height_closure.filtered_ring K R s H) (m g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

theorem graded_ideal_membership_iff (x : ℤ) (Q : number_field_height_closure.mv_polynomial_indexed R s m) :
    Q ∈ (graded_ideal_def p K Φ m g α i₀).F x ↔ polynomial_support_condition p K Φ g α i₀ x Q :=
  Iff.rfl

theorem graded_ideal_monotone : Monotone (graded_ideal_def p K Φ m g α i₀).F := by
  intro x y hxy Q hQ
  rw [graded_ideal_membership_iff] at hQ ⊢
  intro b
  have e := aux_function_additive_shift (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega), Φ.mono (by omega) (hQ b).2⟩

theorem constant_in_graded_degree (D : ℕ) (r : R) (hr : r ∈ Φ.space D) :
    (C r : number_field_height_closure.mv_polynomial_indexed R s m) ∈ (graded_ideal_def p K Φ m g α i₀).F D :=
  constant_poly_in_relation Φ g α i₀ hr

theorem variable_in_graded_degree (v : Fin s × Fin m) :
    (X v : number_field_height_closure.mv_polynomial_indexed R s m) ∈ (graded_ideal_def p K Φ m g α i₀).F
      ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [graded_ideal_membership_iff]
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have e : lattice_linear_form p g α i₀
        ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [aux_function_single_coeff]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one_mem⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

end multivariate_polynomial_homogeneous.substitution_coefficient_estimates
