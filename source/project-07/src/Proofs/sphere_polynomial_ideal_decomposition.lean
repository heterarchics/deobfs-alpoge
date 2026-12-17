module
public import Proofs.lattice_point_conjectures
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
open MvPolynomial bounded_height_framework.divisor_bound_lattice_geometry.pair_with_step_bound

namespace sphere_polynomial_ideal

def sphere_polynomial_sphere_polynomial_ideal (m : ℕ) : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - C (m : ℚ)

def coordinate_permutation (c : Fin 3) : Fin 3 → Fin 3 := ![![2, 0, 1], ![0, 2, 1], ![0, 1, 2]] c

def dependent (c : Fin 3) (x₀ : Fin 3 → ℤ) : Fin 9 → MvPolynomial (Fin 3) ℚ :=
  let y : Fin 3 → MvPolynomial (Fin 3) ℚ := fun i => X (coordinate_permutation c i)
  ![y 0 - C (x₀ 0 : ℚ), y 1 - C (x₀ 1 : ℚ), y 2 - C (x₀ 2 : ℚ), y 0 + 1, y 1 + 1, y 2 + 1,
    y 0 - C (x₀ 0 : ℚ) + 1, y 1 - C (x₀ 1 : ℚ) + 1, y 2 - C (x₀ 2 : ℚ) + 1]

theorem eval_eq_sphere_polynomial (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (parameter_vector m x₀ j)) X) (polynomial_system c 0)) =
      (rename (Fin.castAdd 9) (sphere_polynomial_sphere_polynomial_ideal m) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> simp [polynomial_system, variable_type_map, sphere_polynomial_sphere_polynomial_ideal, parameter_vector] <;> ring!

theorem eval_eq_linear_dependent (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (j : Fin 9) :
    rename finSumFinEquiv (aeval (Sum.elim (fun j => C (parameter_vector m x₀ j)) X) (polynomial_system c j.succ)) =
      (X (Fin.natAdd 3 j) - rename (Fin.castAdd 9) (dependent c x₀ j) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  fin_cases c <;> fin_cases j <;> simp [polynomial_system, variable_type_map, dependent, coordinate_permutation, parameter_vector] <;> ring!

theorem rename_sum_inl_cast (H : MvPolynomial (Fin 2) ℚ) :
    rename (fun a => finSumFinEquiv (Sum.inl a : Fin 2 ⊕ Fin 10)) H =
      (rename (Fin.castAdd 9) (rename (Fin.castAdd 1) H) : MvPolynomial (Fin (2 + 10)) ℚ) := by
  rw [rename_rename]
  congr 1

theorem ideal_span_decomposition_sphere_polynomial_ideal (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ) :
    Ideal.span (kernel_ideal (polynomial_system c) (parameter_vector m x₀) H) =
      extend_ideal_by_substitutions (Ideal.span {sphere_polynomial_sphere_polynomial_ideal m} ⊔ Ideal.span {rename (Fin.castAdd 1) H}) (dependent c x₀) := by
  unfold extend_ideal_by_substitutions
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro g (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, rename_sum_inl_cast]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    · induction i using Fin.cases with
      | zero =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [eval_eq_sphere_polynomial]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
      | succ j =>
        rw [SetLike.mem_coe]
        dsimp only
        rw [eval_eq_linear_dependent]
        exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  · refine sup_le (Ideal.map_le_iff_le_comap.mpr (sup_le ?_ ?_)) (Ideal.span_le.mpr ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← eval_eq_sphere_polynomial c m x₀]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← rename_sum_inl_cast]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe]
      dsimp only
      rw [← eval_eq_linear_dependent c m x₀ j]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j.succ, rfl⟩)

def mv3_to_poly_mv2_equiv : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  (renameEquiv ℚ (Equiv.swap 0 2)).trans (finSuccEquiv ℚ 2)

theorem equiv_maps_constant_sphere_polynomial_ideal (q : ℚ) : mv3_to_poly_mv2_equiv (C q) = Polynomial.C (C q) := by
  have h := mv3_to_poly_mv2_equiv.commutes q
  rwa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h

theorem equiv_maps_variable (i : Fin 3) : mv3_to_poly_mv2_equiv (X i) = finSuccEquiv ℚ 2 (X (Equiv.swap 0 2 i)) := by
  rw [mv3_to_poly_mv2_equiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]

theorem equiv_sphere_polynomial (m : ℕ) : mv3_to_poly_mv2_equiv (sphere_polynomial_sphere_polynomial_ideal m) =
    Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ)) := by
  have h0 : mv3_to_poly_mv2_equiv (X 0) = Polynomial.C (X 1) := by
    rw [equiv_maps_variable, Equiv.swap_apply_left, show (2 : Fin 3) = Fin.succ 1 from rfl, finSuccEquiv_X_succ]
  have h1 : mv3_to_poly_mv2_equiv (X 1) = Polynomial.C (X 0) := by
    rw [equiv_maps_variable, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), show (1 : Fin 3) = Fin.succ 0 from rfl,
      finSuccEquiv_X_succ]
  have h2 : mv3_to_poly_mv2_equiv (X 2) = Polynomial.X := by
    rw [equiv_maps_variable, Equiv.swap_apply_right, finSuccEquiv_X_zero]
  rw [sphere_polynomial_sphere_polynomial_ideal, map_sub, map_add, map_add, map_pow, map_pow, map_pow, h0, h1, h2, equiv_maps_constant_sphere_polynomial_ideal]
  simp only [map_sub, map_add, map_pow]
  ring

theorem equiv_maps_castadd_rename (H : MvPolynomial (Fin 2) ℚ) :
    mv3_to_poly_mv2_equiv (rename (Fin.castAdd 1) H) = Polynomial.C (rename (Equiv.swap 0 1) H) := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, rename_C, equiv_maps_constant_sphere_polynomial_ideal]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.C_add]
  | mul_X p i hp =>
    rw [map_mul, rename_X, map_mul, hp, map_mul, rename_X, Polynomial.C_mul, equiv_maps_variable]
    congr 1
    match i with
    | 0 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 0) = Fin.succ 1 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_left]
    | 1 =>
      rw [show Equiv.swap (0 : Fin 3) 2 (Fin.castAdd 1 1) = Fin.succ 0 by decide, finSuccEquiv_X_succ,
        Equiv.swap_apply_right]

theorem nonmembership_in_sphere_ideal (m : ℕ) (H : MvPolynomial (Fin 2) ℚ) (hH : H ≠ 0) :
    rename (Fin.castAdd 1) H ∉ Ideal.span {sphere_polynomial_sphere_polynomial_ideal m} := by
  rw [Ideal.mem_span_singleton]
  intro hdvd
  have h := map_dvd mv3_to_poly_mv2_equiv hdvd
  rw [equiv_sphere_polynomial, equiv_maps_castadd_rename] at h
  have kernel_nonzero : Polynomial.C (rename (Equiv.swap (0 : Fin 2) 1) H) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero, map_eq_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)]
    exact hH
  have total_coeff_degree := Polynomial.natDegree_le_of_dvd h kernel_nonzero
  rw [Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_C] at total_coeff_degree
  omega

theorem sphere_polynomial_irreducible (m : ℕ) : Irreducible (sphere_polynomial_sphere_polynomial_ideal m) := by
  refine (MulEquiv.irreducible_iff mv3_to_poly_mv2_equiv).mp ?_
  rw [equiv_sphere_polynomial]
  have hmonic := Polynomial.monic_X_pow_add_C (X 0 ^ 2 + X 1 ^ 2 - C (m : ℚ) : MvPolynomial (Fin 2) ℚ) two_ne_zero
  rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [Polynomial.natDegree_X_pow_add_C])
    (by rw [Polynomial.natDegree_X_pow_add_C]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hr
  have h := congrArg (MvPolynomial.eval ![(m : ℚ) + 1, 0]) hr
  simp only [map_add, map_sub, map_pow, eval_X, eval_C, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  nlinarith [sq_nonneg (MvPolynomial.eval ![(m : ℚ) + 1, 0] r), (Nat.cast_nonneg m : (0 : ℚ) ≤ m)]

end sphere_polynomial_ideal

open sphere_polynomial_ideal in
theorem krull_dim_bound_from_hypotheses (drop : prime_ideal_dim_drop_by_one) (exists_derivation_on_quotient_by_principal_ideal : maximal_ideal_height_bound) (graph : aeval_variable_extension) : sphere_polynomial_ideal := by
  intro c m x₀ H hH
  obtain ⟨hprime, hdim⟩ := exists_derivation_on_quotient_by_principal_ideal 3 (sphere_polynomial_sphere_polynomial_ideal m) (sphere_polynomial_irreducible m)
  have h_k_g_snd := drop 3 _ _ hprime (by rw [hdim]; norm_num) (nonmembership_in_sphere_ideal m H hH)
  rw [ideal_span_decomposition_sphere_polynomial_ideal]
  exact (graph 3 9 _ (dependent c x₀)).2.trans_le h_k_g_snd

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
