import Proofs.minkowski_lattice_reduction

open scoped ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

variable {A : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : structure_tate_data A F}
namespace structure_tate_data

private theorem op_monotone_x (B : structure_tate_data A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤ B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem op_zero_matrix (B : structure_tate_data A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.op_matrix_map_eq ℓ (0 : Matrix κ ι ℤ) S
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot] at h
  simpa [matrix_map_int_to_ring] using h

private theorem op_sum_le_sup (B : structure_tate_data A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op_zero_matrix]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem matrix_single_decomposition {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = matrix_map_int_to_ring (𝓞 F) (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * matrix_map_int_to_ring (𝓞 F) (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, indicator_matrix_entropy_decomposition_determinant_3, matrix_map_int_to_ring, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem op_pow_bound_local_relation_admissible_filter_2 (B : structure_tate_data A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.scalar_operator_bounded ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (op_sum_le_sup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (op_sum_le_sup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrix_single_decomposition, B.op_mul, B.op_mul, B.op_matrix_map_eq, B.op_matrix_map_eq]
  have height_bound_bilinear : (n.pt.1.pow ι).map (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] using matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun _ : Unit => i) n.pt.1
  have eval2_homogeneous_scaling_compatible_embedding_lifting := (op_monotone_x B ℓ _ height_bound_bilinear).trans (hn (t k i))
  refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ eval2_homogeneous_scaling_compatible_embedding_lifting).trans ?_
  simpa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] using matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun _ : Unit => k).transpose (n.pt.1.pow Unit)

end structure_tate_data

end bounded_height_framework.algebraic_number_theory_minkowski
