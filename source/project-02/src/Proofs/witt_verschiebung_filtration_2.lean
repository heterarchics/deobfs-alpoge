module
public import Proofs.witt_filtration_graded

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open MvPolynomial valuation_weight_filtration

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem additive_witt_verschiebung_filtration {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    filtration_graded_exponent p g α i₀ (x + y) (b₁ + b₂) = filtration_graded_exponent p g α i₀ x b₁ + filtration_graded_exponent p g α i₀ y b₂ := by
  simp only [filtration_graded_exponent, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem shift_integer_witt_verschiebung_filtration {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    filtration_graded_exponent p g α i₀ y b = filtration_graded_exponent p g α i₀ x b + (y - x) := by
  simp only [filtration_graded_exponent]
  ring

theorem zero_finsupp {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) :
    filtration_graded_exponent p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [filtration_graded_exponent]

theorem single_witt_verschiebung_filtration {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (v : Fin s × Fin m) :
    filtration_graded_exponent p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [filtration_graded_exponent, Finsupp.weight_apply, Finsupp.sum_single_index, degree_weight_witt_verschiebung_filtration, weight_exponent]

def valuation_add_subgroup_witt_verschiebung_filtration {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (m g α : ℕ) (i₀ : Fin s)
    (x : ℤ) : AddSubgroup (mv_poly_ring_witt_verschiebung_filtration R s m) where
  carrier := {Q | graded_coefficient_membership p K Φ g α i₀ x Q}
  zero_mem' := by
    intro b
    have e : (0 : mv_poly_ring_witt_verschiebung_filtration R s m).coeff b = 0 := by simp
    exact ⟨fun _ => e, by rw [e]; exact zero_mem _⟩
  add_mem' := by
    intro Q₁ Q₂ h₁ h₂ b
    have e : (Q₁ + Q₂).coeff b = Q₁.coeff b + Q₂.coeff b := by simp
    refine ⟨fun h => by rw [e, (h₁ b).1 h, (h₂ b).1 h, add_zero], ?_⟩
    rw [e]
    exact add_mem (h₁ b).2 (h₂ b).2
  neg_mem' := by
    intro Q h b
    have e : (-Q).coeff b = -Q.coeff b := by simp
    refine ⟨fun hb => by rw [e, (h b).1 hb, neg_zero], ?_⟩
    rw [e]
    exact neg_mem (h b).2

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (m g α : ℕ) (i₀ : Fin s)

theorem valuation_add_subgroup_mem_iff_witt_verschiebung_filtration (x : ℤ) (Q : mv_poly_ring_witt_verschiebung_filtration R s m) :
    Q ∈ valuation_add_subgroup_witt_verschiebung_filtration (p := p) Φ m g α i₀ x ↔ graded_coefficient_membership p K Φ g α i₀ x Q :=
  Iff.rfl

theorem valuation_of_phi_element (D : ℕ) (r : R) (hr : r ∈ Φ.F D) :
    (C r : mv_poly_ring_witt_verschiebung_filtration R s m) ∈ valuation_add_subgroup_witt_verschiebung_filtration (p := p) Φ m g α i₀ D := by
  rw [valuation_add_subgroup_mem_iff_witt_verschiebung_filtration]
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rw [zero_finsupp]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem valuation_of_X_generator (v : Fin s × Fin m) :
    (X v : mv_poly_ring_witt_verschiebung_filtration R s m) ∈ valuation_add_subgroup_witt_verschiebung_filtration (p := p) Φ m g α i₀
      ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [valuation_add_subgroup_mem_iff_witt_verschiebung_filtration]
  intro b
  rw [coeff_X']
  split_ifs with h
  · subst h
    have e : filtration_graded_exponent p g α i₀ ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [single_witt_verschiebung_filtration]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem valuation_monotone_witt_verschiebung_filtration : Monotone (valuation_add_subgroup_witt_verschiebung_filtration (p := p) Φ m g α i₀) := by
  intro x y hxy Q hQ
  rw [valuation_add_subgroup_mem_iff_witt_verschiebung_filtration] at hQ ⊢
  intro b
  have e := shift_integer_witt_verschiebung_filtration (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega),
    Φ.mono (by omega : (filtration_graded_exponent p g α i₀ x b).toNat ≤ (filtration_graded_exponent p g α i₀ y b).toNat) (hQ b).2⟩

theorem valuation_mul_witt_verschiebung_filtration {x y : ℤ} {a b : mv_poly_ring_witt_verschiebung_filtration R s m} (ha : a ∈ valuation_add_subgroup_witt_verschiebung_filtration (p := p) Φ m g α i₀ x)
    (hb : b ∈ valuation_add_subgroup_witt_verschiebung_filtration (p := p) Φ m g α i₀ y) : a * b ∈ valuation_add_subgroup_witt_verschiebung_filtration (p := p) Φ m g α i₀ (x + y) := by
  rw [valuation_add_subgroup_mem_iff_witt_verschiebung_filtration] at ha hb ⊢
  intro c
  rw [MvPolynomial.coeff_mul]
  have key : ∀ q : (Fin s × Fin m →₀ ℕ) × (Fin s × Fin m →₀ ℕ), q.1 + q.2 = c → (filtration_graded_exponent p g α i₀ (x + y) c < 0 → a.coeff q.1 * b.coeff q.2 = 0) ∧
      a.coeff q.1 * b.coeff q.2 ∈ Φ.F (filtration_graded_exponent p g α i₀ (x + y) c).toNat := by
    rintro ⟨c₁, c₂⟩ hq
    dsimp only at hq ⊢
    subst hq
    rw [additive_witt_verschiebung_filtration]
    by_cases h₁ : filtration_graded_exponent p g α i₀ x c₁ < 0
    · rw [(ha c₁).1 h₁, zero_mul]
      exact ⟨fun _ => rfl, zero_mem _⟩
    by_cases h₂ : filtration_graded_exponent p g α i₀ y c₂ < 0
    · rw [(hb c₂).1 h₂, mul_zero]
      exact ⟨fun _ => rfl, zero_mem _⟩
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have e : (filtration_graded_exponent p g α i₀ x c₁ + filtration_graded_exponent p g α i₀ y c₂).toNat =
        (filtration_graded_exponent p g α i₀ x c₁).toNat + (filtration_graded_exponent p g α i₀ y c₂).toNat := by omega
    rw [e]
    exact Φ.mul (ha c₁).2 (hb c₂).2
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q (by simpa using hq)).2⟩

def valuation_filtered_ring_hom : step_function_structure_entropy_decomposition_determinant (mv_poly_ring_witt_verschiebung_filtration R s m) where
  F := valuation_add_subgroup_witt_verschiebung_filtration (p := p) Φ m g α i₀
  one := by
    simpa using valuation_of_phi_element (p := p) Φ m g α i₀ 0 1 Φ.one
  mul := valuation_mul_witt_verschiebung_filtration (p := p) Φ m g α i₀

theorem prime_field_has_frobenius : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], graded_filtration_existence p K := by
  intro p _ K _ _ s H m g α R _ _ Φ i₀
  exact ⟨valuation_filtered_ring_hom (p := p) Φ m g α i₀, valuation_monotone_witt_verschiebung_filtration (p := p) Φ m g α i₀, fun x Q => Iff.rfl,
    fun D r hr => valuation_of_phi_element (p := p) Φ m g α i₀ D r hr, fun v => valuation_of_X_generator (p := p) Φ m g α i₀ v⟩

end bounded_height_framework.height_bound_implications.bounded_pole_structure
