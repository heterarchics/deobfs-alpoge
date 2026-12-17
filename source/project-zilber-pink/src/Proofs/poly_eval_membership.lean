module
public import Proofs.valuation_interpolation_bound
public import Proofs.linear_poly_coeff_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
open entropy_decomposition_determinant Polynomial
open additive_combinatorics_sieve.basis_polynomial_construction (linear_poly_coeff_zero linear_poly_coeff_succ linear_poly_pow_natDegree product_linear_poly_natDegree)

section Vec
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L}

def coeff_scalar_family (e : ℕ) (Q : L[X]) (y : h.W.M.W) : Fin e → h.W.M.W := fun r => Q.coeff r • y

theorem coeff_scalar_family_shift (p : L × L) {Q : L[X]} {e : ℕ} (hQ : Q.natDegree < e) (y : h.W.M.W) :
    coeff_scalar_family (e + 1) (linear_poly_from_pair p * Q) y = multiplicative_action_instance h.W.M.W (matrix_step_filtration_foundations.bidiagonal_matrix p.1 p.2 e) (coeff_scalar_family e Q y) := by
  funext ⟨r, hr⟩
  rw [linear_combination_index_formula]
  rcases r with _ | r
  · have he : 0 < e := by omega
    simp [coeff_scalar_family, mul_smul, linear_poly_from_pair, he]
  · by_cases hr1 : r + 1 < e
    · simp [coeff_scalar_family, linear_poly_coeff_succ, add_smul, mul_smul, hr1]
    · simp [coeff_scalar_family, linear_poly_coeff_succ, mul_smul, hr1,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r + 1)]

theorem coeff_scalar_family_one (y : h.W.M.W) : coeff_scalar_family 1 (1 : L[X]) y = fun _ => y := by
  funext r
  fin_cases r
  simp [coeff_scalar_family]

variable {k : ℕ} (E : h.matrix_family_structure k) (w : Fin k)

theorem eval_membership_respects_exponent_equality {e₁ e₂ : ℕ} (hee : e₁ = e₂) {Q : L[X]} {y : h.W.M.W} {b : ℤ} :
    coeff_scalar_family e₁ Q y ∈ (sub_step E w b e₁).1 ↔ coeff_scalar_family e₂ Q y ∈ (sub_step E w b e₂).1 := by
  subst hee
  rfl

theorem base_case_step_membership {y : h.W.M.W} {a : ℤ} (hy : (fun _ : Unit => y) ∈ ((E.z w).step (a : ℝ)).1) :
    coeff_scalar_family 1 (1 : L[X]) y ∈ (sub_step E w a 1).1 := by
  rw [coeff_scalar_family_one, sub_step, matrix_det_one_additive_combinatorics_sieve, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matrix_step_filtration_foundations.pi_mem_iff_forall]
  intro j
  fin_cases j
  simpa using hy

theorem step_degree_increment_arbitrary {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : coeff_scalar_family e Q y ∈ (sub_step E w b e).1) (p : L × L) :
    coeff_scalar_family (e + 1) (linear_poly_from_pair p * Q) y ∈ (sub_step E w b (e + 1)).1 := by
  rw [coeff_scalar_family_shift p hQ]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (sub_map_bound E w b e p.1 p.2) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, hx, rfl⟩)

theorem step_degree_increment_specific {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : coeff_scalar_family e Q y ∈ (sub_step E w b e).1) :
    coeff_scalar_family (e + 1) (linear_poly_from_pair (E.g w 0 0, E.g w 0 1) * Q) y ∈ (sub_step E w (b + 1) (e + 1)).1 := by
  rw [coeff_scalar_family_shift _ hQ]
  rw [← sub_step_identity E w b e] at hx
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 hx

theorem eval_pair_pow_j_preserves_membership {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : coeff_scalar_family e Q y ∈ (sub_step E w b e).1) (p : L × L) (j : ℕ) :
    coeff_scalar_family (e + j) (linear_poly_from_pair p ^ j * Q) y ∈ (sub_step E w b (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (linear_poly_from_pair p ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (linear_poly_pow_natDegree p j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (linear_poly_from_pair p ^ j) (linear_poly_from_pair p), mul_assoc, ← Nat.add_assoc]
    exact step_degree_increment_arbitrary E w hd ih p

theorem step_degree_increment_power_specific {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : coeff_scalar_family e Q y ∈ (sub_step E w b e).1) (j : ℕ) :
    coeff_scalar_family (e + j) (linear_poly_from_pair (E.g w 0 0, E.g w 0 1) ^ j * Q) y ∈ (sub_step E w (b + j) (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (linear_poly_from_pair (E.g w 0 0, E.g w 0 1) ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (linear_poly_pow_natDegree _ j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (linear_poly_from_pair _ ^ j) (linear_poly_from_pair _), mul_assoc, ← Nat.add_assoc]
    have := step_degree_increment_specific E w hd ih
    push_cast
    rwa [← add_assoc]

theorem step_degree_increment_product {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : coeff_scalar_family e Q y ∈ (sub_step E w b e).1) (S : Finset (Fin k)) (q : Fin k → L × L) (f : Fin k → ℕ) :
    coeff_scalar_family (e + ∑ u ∈ S, f u) ((∏ u ∈ S, linear_poly_from_pair (q u) ^ f u) * Q) y ∈ (sub_step E w b (e + ∑ u ∈ S, f u)).1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    exact (eval_membership_respects_exponent_equality E w (by simp)).2 hx
  | insert a S ha ih =>
    have hd : ((∏ u ∈ S, linear_poly_from_pair (q u) ^ f u) * Q).natDegree < e + ∑ u ∈ S, f u :=
      (natDegree_mul_le.trans (Nat.add_le_add (product_linear_poly_natDegree S q f) le_rfl)).trans_lt (by omega)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc]
    exact (eval_membership_respects_exponent_equality E w (by omega)).1 (eval_pair_pow_j_preserves_membership E w hd ih (q a) (f a))

end Vec

end additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
