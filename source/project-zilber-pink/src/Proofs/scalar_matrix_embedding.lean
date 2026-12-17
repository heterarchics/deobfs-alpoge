module
public import Proofs.matrix_subobject_actions

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem scalar_matrix_embedding [DecidableEq D] (q : ℤ) :
    at_4 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [at_4, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    have h : (q : O) * ω c = q • ω c := (zsmul_eq_mul (ω c) q).symm
    simp only [ite_true, mul_one, h, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, true_and, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, Ne.symm hca]
  · simp [hki]

theorem padic_val_scaling_identity {P : Nat.Primes} (hT : T.scalar_map_padic_val_property P) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (q : ℤ)
    (hq : q ≠ 0) : scalar_matrix_subobject_map T ω (q : O) S = T.nat_poly_bound_growth_bound_predicates (padicValInt P q) S := by
  classical
  unfold scalar_matrix_subobject_map subobject_map_matrix
  rw [scalar_matrix_embedding ω q]
  exact hT S hS q hq

theorem field_unit_sub_id (S : T.Sub (κ × D)) : scalar_matrix_subobject_map T ω (1 : O) S = S := by
  classical
  unfold scalar_matrix_subobject_map subobject_map_matrix
  have h := scalar_matrix_embedding (κ := κ) ω 1
  rw [Int.cast_one, one_smul] at h
  rw [one_smul, h, one_smul]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self S

end additive_combinatorics_sieve.Field
