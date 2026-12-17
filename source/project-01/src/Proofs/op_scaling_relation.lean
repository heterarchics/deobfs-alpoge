import Proofs.minkowski_lattice_reduction

open scoped ENNReal
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

variable {A : adelic_structure} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : structure_tate_data A F}
namespace graded_module_with_power_structure

theorem op_preserves_relation_leq (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.rel_le_of_monotone_val_preserving (patched_algebra_field_extension ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem op_commutes_with_scaling (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.power_sum_product_bound s X) = (B.pl ℓ).T.power_sum_product_bound s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.power_sum_product_bound, P.power_sum_product_bound, h.e_op, ← shifted_submodule_shift.shift_map_shift_lift_convexity (t := patched_algebra_field_extension ω t) (hX := (P.mem X).1 hX)]

end graded_module_with_power_structure

end bounded_height_framework_2.algebraic_number_theory_minkowski
