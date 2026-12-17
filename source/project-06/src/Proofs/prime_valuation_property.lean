import Proofs.op_scaling_relation

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

variable {A : adelic_structure} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : structure_tate_data A F}
namespace graded_module_with_power_structure

theorem prime_valuation_property (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.finite_step_range_condition y) :
    B.scalar_operator_bounded ℓ ((B.pl ℓ).scale_selection y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have h_shift_translation := v.range_finite_x y.shift_by_neg_mean (step_function_structure_entropy_decomposition_determinant.translation_preserves_finite_range hy.1 _)
  change B.op ℓ t (v.step_function_map y.shift_by_neg_mean).pt.1 ≤ (v.step_function_map y.shift_by_neg_mean).pt.1
  set N := (v.step_function_map y.shift_by_neg_mean).pt.1
  have hS : ∀ S, B.op ℓ t (v.map_stab S) ≤ v.map_stab S := fun S => by
    rw [← B.uniform_avg_eq_2 ℓ S]
    refine (B.tate_data ℓ t S).trans (B.map_stab ℓ |>.monotone ?_)
    have ht : matrix_map_algebra_map_algebraic_number_theory_minkowski_2 t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, matrix_map_algebra_map_algebraic_number_theory_minkowski_2]
    rw [ht]
    exact (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_monotone _ _ S).trans_eq (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one S)
  have hC : ∀ S, B.op ℓ t (v.map_stab S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.map_preserves _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.power_2 (-β) (v.map_stab (y.shift_by_neg_mean.step β))) ≤ N := fun β => by
    rw [h.op_commutes_with_scaling ℓ t (-β) (v.pure _).1]
    exact ((v.T.shift_le_iff (-β) (hC _) (v.pure _).1).2 (hS _)).trans (h_shift_translation.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 h_shift_translation
  have h2 := (matroid_structure_entropy_decomposition_determinant_2.Sub.map_comap_galois_connection (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end graded_module_with_power_structure

end bounded_height_framework.algebraic_number_theory_minkowski
