import Proofs.galois_discriminant_divisibility
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility.bounded_ramification_sets
open malle_conjecture_number_field_counting NumberField Module

def number_fields_fixed_discriminant (d D : ℕ) : Set finite_dim_number_field := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

def core_implies_transformed_property (d m : ℕ) : Set finite_dim_number_field :=
  {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}

theorem fixed_disc_subset_bounded_ram (d D : ℕ) : number_fields_fixed_discriminant d D ⊆ core_implies_transformed_property d D := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

theorem bounded_disc_union_finite (d : ℕ) (X : ℝ) :
    {K : finite_dim_number_field | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊,
        number_fields_fixed_discriminant d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility.bounded_ramification_sets
