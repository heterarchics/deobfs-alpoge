import Proofs.minkowski_lattice_reduction

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

variable {A : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : structure_tate_data A F}
namespace graded_module_with_power_structure

theorem op_preserves_relation_leq (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.rel_monotone_map_le (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem op_commutes_with_scaling (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.nat_poly_bound_growth_bound_predicates s X) = (B.pl ℓ).T.nat_poly_bound_growth_bound_predicates s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.nat_poly_bound_growth_bound_predicates, P.nat_poly_bound_growth_bound_predicates, h.e_op, ← eigenvalue_scaling_condition_p_adic_valuation_galois_2.phi_map_matrix_commutes (t := left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) (hX := (P.mem X).1 hX)]

end graded_module_with_power_structure

end bounded_height_framework.algebraic_number_theory_minkowski
