module
public import Proofs.matroid_field_bridge
public import Proofs.matrix_entry_divisibility
public import Proofs.valuation_multiplicative_props
public import Proofs.matrix_image_galois_connection

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem val_pow_eq_nsmul {a : O} (ha : a ≠ 0) (n : ℕ) : B.val (a ^ n) = n * B.val a := by
  have h1 : B.val (1 : O) = 0 := by
    have h := B.val_mul_product (one_ne_zero (α := O)) (one_ne_zero (α := O))
    rw [mul_one] at h
    omega
  induction n with
  | zero => simpa using h1
  | succ k ih =>
    rw [pow_succ, B.val_mul_product (pow_ne_zero k ha) ha, ih]
    ring

theorem trunc_divisibility (a : O) (e n : ℕ) (k : Unit) (i : Fin e) :
    a ^ n ∣ matrix_step_filtration_foundations.row_vector_from_pair (a, 1) e k i - (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n * matrix_step_filtration_foundations.trunc O n e) k i := by
  simp only [matrix_step_filtration_foundations.row_vector_from_pair, matrix_step_filtration_foundations.trunc, Matrix.mul_apply, one_pow, mul_one, mul_ite, mul_zero]
  by_cases h : (i : ℕ) < n
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (Fin.ext hji) hj
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  · rw [Finset.sum_eq_zero]
    · rw [sub_zero]
      exact pow_dvd_pow a (not_lt.1 h)
    · intro j _
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (hji ▸ j.2) h

theorem truncation_map_bound {a : O} (ha : a ≠ 0) {e n : ℕ} {Γ : M.Sub (Fin e)} {H : M.Sub (Fin n)}
    (left_kernel_of_one_minus_eps : Γ.map (matrix_step_filtration_foundations.trunc 𝔽 n e) ≤ H) :
    B.entropy_dual_of (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) e) (B.stab_preserved_under Γ) ≤
      B.entropy_dual_of (matrix_step_filtration_foundations.row_vector_from_pair (a, 1) n) (B.stab_preserved_under H) ⊔ B.T.power_2 ((n * B.val a : ℕ) : ℝ) (B.T.o.pow Unit) := by
  have hY := B.approx_dual_basis Γ
  have h1 := B.matrix_entry_divisibility_bound (pow_ne_zero n ha) (trunc_divisibility a e n) hY.1.1 hY.1.2.1
  rw [val_pow_eq_nsmul B ha n] at h1
  refine h1.trans (sup_le_sup_right ?_ _)
  rw [← B.matrix_mul_image_composition]
  apply (B.matrix_image_preimage_galois _).monotone_l
  have pred_trace : toF (𝔽 := 𝔽) (matrix_step_filtration_foundations.trunc O n e) = matrix_step_filtration_foundations.trunc 𝔽 n e := by
    ext i j
    simp only [toF, Matrix.map_apply, matrix_step_filtration_foundations.trunc]
    split_ifs <;> simp
  calc B.entropy_dual_of (matrix_step_filtration_foundations.trunc O n e) (B.stab_preserved_under Γ) ≤ B.stab_preserved_under (Γ.map (toF (𝔽 := 𝔽) (matrix_step_filtration_foundations.trunc O n e))) := B.homomorphism_commutes_with_map _ Γ
    _ = B.stab_preserved_under (Γ.map (matrix_step_filtration_foundations.trunc 𝔽 n e)) := by rw [pred_trace]
    _ ≤ B.stab_preserved_under H := B.stab_preserved_under.monotone left_kernel_of_one_minus_eps

end additive_combinatorics_sieve.Field.field_bridge_data
