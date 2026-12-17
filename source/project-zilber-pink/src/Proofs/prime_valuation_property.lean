import Proofs.op_scaling_relation

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

variable {A : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : structure_tate_data A F}
namespace graded_module_with_power_structure

theorem prime_valuation_property (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.finite_step_range_condition y) :
    B.scalar_operator_bounded ℓ ((B.pl ℓ).nonunit_iff_valuation_lt_one y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have h_shift_translation := v.range_finite_2 y.is_rat_of (step_function_structure_entropy_decomposition_determinant.step_range_finite_of_scaled hy.1 _)
  change B.op ℓ t (v.step_function_map y.is_rat_of).pt.1 ≤ (v.step_function_map y.is_rat_of).pt.1
  set N := (v.step_function_map y.is_rat_of).pt.1
  have hS : ∀ S, B.op ℓ t (v.conjugate_tau S) ≤ v.conjugate_tau S := fun S => by
    rw [← B.uniform_avg_eq ℓ S]
    refine (B.tate_data ℓ t S).trans (B.conjugate_tau ℓ |>.monotone ?_)
    have ht : quotient_alg_hom_cyclotomic_quotient_ring_construction t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, quotient_alg_hom_cyclotomic_quotient_ring_construction]
    rw [ht]
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ S).trans_eq (matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self S)
  have hC : ∀ S, B.op ℓ t (v.conjugate_tau S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.map_preserves _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.nat_poly_bound_growth_bound_predicates (-β) (v.conjugate_tau (y.is_rat_of.step β))) ≤ N := fun β => by
    rw [h.op_commutes_with_scaling ℓ t (-β) (v.pure _).1]
    exact ((v.T.strict_mono_iff (-β) (hC _) (v.pure _).1).2 (hS _)).trans (h_shift_translation.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 h_shift_translation
  have h2 := (matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end graded_module_with_power_structure

end bounded_height_framework.algebraic_number_theory_minkowski
