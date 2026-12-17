module
public import Proofs.dual_basis_determinant_heights

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.heights_valuations_kahler

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma aeval_via_adjoin_simple_element (𝓑 : witt_polynomial_data k K) (p : k[X]) :
    aeval 𝓑.t p = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

private lemma trace_of_basis_element (𝓑 : witt_polynomial_data k K) (a : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω a) = if a = 0 then ((𝓑.m : k⟮𝓑.t⟯) + 1) else 0 := by
  split_ifs with h
  · subst h
    have : Module.Finite k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    rw [𝓑.omega_zero_eq_one, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.trace_eq_aeval_minpoly a h

private lemma trace_of_basis_product (𝓑 : witt_polynomial_data k K) (l c : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω c) =
      ((𝓑.m : k⟮𝓑.t⟯) + 1) * aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l c 0) := by
  rw [𝓑.mul_eq, map_sum]
  simp_rw [aeval_via_adjoin_simple_element, ← Algebra.smul_def, map_smul, trace_of_basis_element, smul_eq_mul]
  simp [mul_comm]

private lemma dual_basis_expansion_heights_valuations_kahler (𝓑 : witt_polynomial_data k K) (l' : Fin (𝓑.m + 1)) :
    𝓑.dual l' = ∑ c, algebraMap k⟮𝓑.t⟯ K (𝓑.ω.repr (𝓑.dual l') c) * 𝓑.ω c := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  simp_rw [Algebra.smul_def]

private def table_matrix_def (𝓑 : witt_polynomial_data k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  (aeval (AdjoinSimple.gen k 𝓑.t)).mapMatrix (Matrix.of fun l l' => 𝓑.table l l' 0)

private def dual_repr_matrix_def (𝓑 : witt_polynomial_data k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  Matrix.of fun c l' => 𝓑.ω.repr (𝓑.dual l') c

private lemma table_matrix_times_dual_is_identity (𝓑 : witt_polynomial_data k K) :
    table_matrix_def 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • dual_repr_matrix_def 𝓑) = 1 := by
  ext l l'
  have h := 𝓑.dual_basis_trace_identity l l'
  rw [dual_basis_expansion_heights_valuations_kahler 𝓑 l', Finset.mul_sum, map_sum] at h
  simp_rw [mul_left_comm (𝓑.ω l), ← Algebra.smul_def, map_smul, trace_of_basis_product,
    smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [table_matrix_def, dual_repr_matrix_def]
  ring

private lemma char_zero_implies_degree_nonzero (𝓑 : witt_polynomial_data k K) [CharZero k] : ((𝓑.m : k⟮𝓑.t⟯) + 1) ≠ 0 := by
  have h : ((𝓑.m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero 𝓑.m
  have := (algebraMap k k⟮𝓑.t⟯).injective.ne h
  simpa using this

public theorem dual_basis_determinant_inversion_heights_valuations_kahler_3 : dual_basis_determinant_inversion_heights_valuations_kahler_2 := by
  intro k K _ _ _ _ 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] := Matrix.of fun l l' => 𝓑.table l l' 0
    with hT
  have hmul := table_matrix_times_dual_is_identity 𝓑
  have h_nu_det_bounded : (table_matrix_def 𝓑).det = aeval (AdjoinSimple.gen k 𝓑.t) T.det := by
    rw [AlgHom.map_det]; rfl
  have det_bound_divisibility : (table_matrix_def 𝓑).det ≠ 0 := by
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  refine ⟨fun h => det_bound_divisibility (by rw [h_nu_det_bounded, h, map_zero]), fun l' => ?_⟩
  have hadj : (table_matrix_def 𝓑).adjugate =
      (table_matrix_def 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • dual_repr_matrix_def 𝓑) := by
    calc (table_matrix_def 𝓑).adjugate
        = (table_matrix_def 𝓑).adjugate * (table_matrix_def 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • dual_repr_matrix_def 𝓑)) := by
          rw [hmul, Matrix.mul_one]
      _ = (table_matrix_def 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • dual_repr_matrix_def 𝓑) := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hentry : ∀ c, aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') =
      (table_matrix_def 𝓑).det * (((𝓑.m : k⟮𝓑.t⟯) + 1) * 𝓑.ω.repr (𝓑.dual l') c) := by
    intro c
    have h1 : (table_matrix_def 𝓑).adjugate c l' = aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') := by
      rw [table_matrix_def, ← hT, ← AlgHom.map_adjugate]; rfl
    rw [← h1, hadj]
    simp [dual_repr_matrix_def]
  have hm := char_zero_implies_degree_nonzero 𝓑
  rw [dual_basis_expansion_heights_valuations_kahler, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, aeval_via_adjoin_simple_element, aeval_via_adjoin_simple_element, ← map_mul, map_mul (aeval _),
    aeval_C, hentry, ← h_nu_det_bounded]
  congr 2
  rw [map_inv₀, map_add, map_natCast, map_one]
  field_simp

end valuation_height_bounds_4.heights_valuations_kahler
