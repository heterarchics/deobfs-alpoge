module

public import Proofs.matrix_truncation_gauss_sum
public import Proofs.frobenius_twist_construction
public import Proofs.resultant_ring_map
public import Proofs.submodule_coloring_predicate

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

def symplectic_matrix_2x2_additive_combinatorics_sieve : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

def truncated_symplectic_matrix_product (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * left_J_negation symplectic_matrix_2x2_additive_combinatorics_sieve e

theorem point_at_infinity_equals_matrix_evaluation (K : Type) [Field K] (q e : ℕ) :
    trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint K)) q e = matrix_map_int_to_ring K (truncated_symplectic_matrix_product q e) := by
  have hmul : one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint K) * symplectic_matrix_2x2_additive_combinatorics_sieve.map (Int.castRingHom K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [one_point_matrix_matrix_step_filtration_foundations, symplectic_matrix_2x2_additive_combinatorics_sieve, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint K)) e)⁻¹ =
      left_J_negation (symplectic_matrix_2x2_additive_combinatorics_sieve.map (Int.castRingHom K)) e := by
    apply Matrix.inv_eq_left_inv
    rw [← mul_anti, hmul, matrix_fn_identity]
  have pred_trace : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  unfold trunc_times_inverse truncated_symplectic_matrix_product
  rw [hinv]
  show _ = (trunc ℤ q e * left_J_negation symplectic_matrix_2x2_additive_combinatorics_sieve e).map (Int.castRingHom K)
  rw [Matrix.map_mul, pred_trace, matrix_fn_commutes_with_map]

variable (P : Nat.Primes)

theorem restrict_to_fin_injective : Function.Injective (a1_2 P) := by
  intro v w hvw
  have h := (CharP.natCast_eq_natCast (algebraic_closure_zmod P) (P : ℕ)).1 hvw
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt h (ZMod.val_lt v) (ZMod.val_lt w))

theorem zmod_to_one_point_injective : Function.Injective (zmod_to_one_point P) := fun _ _ h => restrict_to_fin_injective P (OnePoint.coe_injective h)

theorem map_ne_infinity (v : ZMod P) : zmod_to_one_point P v ≠ OnePoint.infty := OnePoint.coe_ne_infty _

open Classical in
def projective_line_finset : Finset (OnePoint (algebraic_closure_zmod P)) := insert OnePoint.infty (Finset.univ.image (zmod_to_one_point P))

theorem sum_over_projective_line_additive_combinatorics_sieve {β : Type} [AddCommMonoid β] (f : OnePoint (algebraic_closure_zmod P) → β) :
    ∑ s ∈ projective_line_finset P, f s = f OnePoint.infty + ∑ v : ZMod P, f (zmod_to_one_point P v) := by
  classical
  unfold projective_line_finset
  rw [Finset.sum_insert, Finset.sum_image (fun a _ b _ h => zmod_to_one_point_injective P h)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun v => map_ne_infinity P v

theorem fin_indexed_sum_eq_finset_sum {α β : Type} [AddCommMonoid β] (N : Finset α) (f : α → β) :
    ∑ i : Fin N.card, f (N.equivFin.symm i).1 = ∑ s ∈ N, f s := by
  rw [← Finset.sum_coe_sort N f]
  exact Equiv.sum_comp N.equivFin.symm (fun x => f x.1)

end additive_combinatorics_sieve
