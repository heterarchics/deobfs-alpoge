import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.analytic_vanishing_product
import Proofs.homogeneous_poly_evaluation_3

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem matrix_entry_diagonal_bound {l : ℕ} (m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) (f : Fin l → Fin g → ℤ) (i j : Fin g) :
    |quadratic_form_entry m f i j| ≤ ∑ t, quadratic_form_entry m f t t := by
  have a : ∀ i, quadratic_form_entry m f i i ≤ ∑ t, quadratic_form_entry m f t t := fun i =>
    Finset.single_le_sum (f := fun t => quadratic_form_entry m f t t)
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have b : 2 * quadratic_form_entry m f i j ≤ quadratic_form_entry m f i i + quadratic_form_entry m f j j := by
    simp only [quadratic_form_entry, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => by
      nlinarith [sq_nonneg ((r * f t i + (m t).1 i) - (r * f t j + (m t).1 j) : ℤ)]
  have c : -(2 * quadratic_form_entry m f i j) ≤ quadratic_form_entry m f i i + quadratic_form_entry m f j j := by
    simp only [quadratic_form_entry, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun t _ => by
      nlinarith [sq_nonneg ((r * f t i + (m t).1 i) + (r * f t j + (m t).1 j) : ℤ)]
  have := a i
  have := a j
  rw [abs_le]
  omega

theorem sym2_integer_matrix_decomposition_or_vanishing {l N : ℕ} (ζ : ℂ) {M : Fin g → Fin g → ℤ} (h : (∑ i, M i i).toNat ≤ N) :
    (∃ μ : Sym2 (Fin g) → Fin (2 * N + 1), M = fun i j => (μ s(i, j) : ℤ) - N) ∨
      ∀ m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, row m ζ M = 0 := by
  refine or_iff_not_imp_left.2 fun n m => Finset.sum_eq_zero fun f k => absurd ?_ n
  obtain rfl := (Finset.mem_filter.1 k).2
  have b : ∀ i j, |quadratic_form_entry m f i j| ≤ N := fun i j => (matrix_entry_diagonal_bound m f i j).trans (by omega)
  have s : ∀ i j, quadratic_form_entry m f i j = quadratic_form_entry m f j i := fun i j => Finset.sum_congr rfl fun _ _ => mul_comm ..
  refine ⟨Sym2.lift ⟨fun i j => ⟨(quadratic_form_entry m f i j + N).toNat, by have := abs_le.1 (b i j); omega⟩,
    fun i j => Fin.ext (by simp only [s i j])⟩, funext₂ fun i j => ?_⟩
  have := abs_le.1 (b i j)
  simp only [Sym2.lift_mk]
  omega

open divisibility_constraints_full.H MvPolynomial in
theorem n_lt_T_bound : ∃ A : ℕ → ℕ, Computable A ∧ ∀ (g r : ℕ), 2 ∣ r → r ≠ 0 → ∀ (k m : ℕ)
    (P : Fin m → MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) ℂ), (∀ a, (P a).totalDegree ≤ k) →
      LinearIndependent ℂ (fun a (u : theta_lattice_set g r) => MvPolynomial.eval u.1 (P a)) →
        m ≤ (A (g + r) * (k + 1)) ^ finrank ℂ (monomial_product_eval_multilinear_expansion_and_weighted_bounds g) := by
  obtain ⟨A, a₁, a₂, h⟩ := computable_vanishing_bound_for_matrix_sums
  refine ⟨_, (((constant_is_computable_monotone 2).mul ⟨a₁, a₂⟩).add (constant_is_computable_monotone 1)).1, fun g r d z k m P deg li => ?_⟩
  choose x hx using fun a l => (homogeneous_poly_eval_char id (fun v => eval v (homogeneousComponent l (P a))) l).1
    ⟨_, homogeneousComponent_isHomogeneous l (P a), fun _ => rfl⟩
  have w : LinearIndependent ℂ fun a (p : Fin (k + 1) × (Sym2 (Fin g) → Fin (2 * (A (g + r) * (k + 1)) + 1))) =>
      ∑ t, x a p.1 t * row t (ex (1 / r ^ 2)) fun i j => (p.2 s(i, j) : ℤ) - (A (g + r) * (k + 1) : ℕ) := by
    rw [Fintype.linearIndependent_iff] at li ⊢
    refine fun c e => li c (_root_.funext ?_)
    rintro ⟨_, W, t, s, -, rfl⟩
    have v : ∀ l ∈ Finset.range (k + 1), ∑ a, c a * eval (t • fin_function_fin_equiv_combinatorics r W) (homogeneousComponent l (P a)) = 0 :=
      fun l o => by
        have o := Finset.mem_range.1 o
        have := h g r l d z (fun t => ∑ a, c a * x a l t) (fun M y => by
          rcases sym2_integer_matrix_decomposition_or_vanishing (r := r) (l := l) (ex (1 / r ^ 2)) (y.le.trans (Nat.mul_le_mul_left _ o)) with ⟨μ, rfl⟩ | y
          · have := congrFun e (⟨l, o⟩, μ)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.zero_apply] at this
            simp only [Finset.sum_mul, mul_assoc]
            rwa [Finset.sum_comm]
          · simp only [y, mul_zero, Finset.sum_const_zero]) W s
        simp only [Finset.sum_mul, mul_assoc] at this
        rw [Finset.sum_comm] at this
        simp only [hx, id, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_left_comm _ (t ^ l), ← Finset.mul_sum] at this ⊢
        rw [this, mul_zero]
    have u : ∀ a, P a = ∑ l ∈ Finset.range (k + 1), homogeneousComponent l (P a) := fun a =>
      (sum_homogeneousComponent (P a)).symm.trans (Finset.sum_subset
        (Finset.range_mono (Nat.succ_le_succ (deg a))) fun l _ o =>
          homogeneousComponent_eq_zero _ _ (by simpa using o))
    have := Finset.sum_eq_zero v
    rw [Finset.sum_comm] at this
    simp only [← Finset.mul_sum, ← map_sum, ← u] at this
    exact (Finset.sum_apply ..).trans this
  have := w.fintype_card_le_finrank
  simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at this ⊢
  rw [pow_add, pow_one]
  exact this.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (Nat.pow_le_pow_left (by nlinarith) _))

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
