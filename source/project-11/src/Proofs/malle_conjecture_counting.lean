import Mathlib.Computability.Partrec
import Proofs.number_field_counting_bounds
import Proofs.density_counting_properties
import Mathlib.Order.CompletePartialOrder

section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.bounded_model_framework
open malle_conjecture_number_field_counting _root_.NumberField Module

theorem primrec_two_pow_density_counting_properties : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_iterated_composition_density_counting_properties {C : ℕ → ℕ} (h : Computable C) : Computable (cubed_degree_constant C) :=
  h.comp (primrec_two_pow_density_counting_properties.comp Primrec.succ (Primrec.const 3)).to_comp

theorem computable_auxiliary_transform {C : ℕ → ℕ} (h : Computable C) : Computable (polynomial_degree_constant C) :=
  Primrec.nat_mul.to_comp.comp
    (primrec_two_pow_density_counting_properties.comp Primrec.succ (Primrec.nat_add.comp Primrec.id (Primrec.const 3))).to_comp
    (h.comp (primrec_two_pow_density_counting_properties.comp Primrec.id (Primrec.const 2)).to_comp)

theorem exists_large_nat_with_small_reciprocal (d l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ g : ℕ, d ≤ g ∧ l ≤ g ∧
    (1 / (g + 1) : ℝ) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨d + l + n, by omega, by omega,
      le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) l]

theorem monotone_pow_mul (C : ℕ) {x s t : ℝ} (hx : 1 ≤ x) (h : s ≤ t) : C * x ^ s ≤ C * x ^ t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h) (Nat.cast_nonneg C)

theorem malle_conjecture_divisibility_bound {C : ℕ → ℕ} (h : ramification_counting C) : malle_conjecture_divisibility :=
  fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_large_nat_with_small_reciprocal d 0 hε
  exact ⟨C g, fun m hm => minimal_poly_height_bounds.bounded_model_framework.density_monotone_subset (h g d hd m hm) subset_rfl
      (monotone_pow_mul _ (by exact_mod_cast hm) hg)⟩

theorem exact_discriminant_counting_implies_malle_conjecture {C : ℕ → ℕ} (h : fixed_discriminant_counting C) :
    malle_conjecture_fixed_discriminant := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_large_nat_with_small_reciprocal d 0 hε
  exact ⟨C g, fun D hD => minimal_poly_height_bounds.bounded_model_framework.density_monotone_subset (h g d hd D hD) subset_rfl
      (monotone_pow_mul _ (by exact_mod_cast hD) hg)⟩

theorem disc_bound_counting_implies_malle_conjecture {C : ℕ → ℕ} (h : discriminant_bound_counting C) : number_field_discriminant_sets := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_large_nat_with_small_reciprocal d 0 hε
  exact ⟨C g,
      fun X hX => minimal_poly_height_bounds.bounded_model_framework.density_monotone_subset (h g d hd X hX) subset_rfl
          (monotone_pow_mul _ hX (by linarith))⟩

theorem index_bound_counting_implies_malle_conjecture {C : ℕ → ℕ} (h : index_restricted_counting C) : malle_conjecture_index_bounded := fun d a ha _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_large_nat_with_small_reciprocal d 0 hε
  exact ⟨C g, fun X hX => minimal_poly_height_bounds.bounded_model_framework.density_monotone_subset (h g d a hd ha X hX) subset_rfl
      (monotone_pow_mul _ hX (by linarith))⟩

theorem class_group_torsion_bound_self_implication {C : ℕ → ℕ} (h : class_group_torsion_bound_number_field_counting_bounds_3 C) : class_group_torsion_bound_malle_conjecture_number_field_counting_2 :=
  fun d l hl _ hε => by
  obtain ⟨g, hd, hlg, hg⟩ := exists_large_nat_with_small_reciprocal d l hε
  refine ⟨C g, fun K _ _ hK => (h g l hl hlg K (hK.le.trans hd)).trans (monotone_pow_mul _ ?_ hg)⟩
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.bounded_model_framework
