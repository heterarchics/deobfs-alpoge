module
public import Proofs.commuting_matrix_scalar_2

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem pseudodifferential_structure.modular_form_nonvanishing_valuation_height_bounds_5_2 {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R) (hp : p ≠ 2)
    {a : ZMod p} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ≠ 0) (left_kernel_of_one_minus_eps : J.trace = 0) (hJ₀ : J ≠ 0)
    (ht : (a • 1 + J).det = t) {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (period_pair_from_tau τ).lattice, α * ω ∈ (period_pair_from_tau τ).lattice) → ∃ n : ℤ, α = n) :
    R (a • 1 + J) τ τ ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')
  have hJ' : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at left_kernel_of_one_minus_eps
    linear_combination left_kernel_of_one_minus_eps
  refine hR.ne_zero _ τ τ ht fun X hX hM => ?_
  obtain ⟨n, rfl⟩ := commuting_matrix_is_scalar hτ hX
  have is_unit_preserved_under_ring_map : (n • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map ((↑) : ℤ → ZMod p) = (n : ZMod p) • 1 := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hn : (n : ZMod p) = 0 := by
    unfold ideal_supported_on_set at hM
    rw [is_unit_preserved_under_ring_map] at hM
    rcases hM with h | ⟨k, hk⟩
    · rw [smul_mul, one_mul, trace_smul, trace_fin_two, adjugate_fin_two] at h
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
        Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one] at h
      rw [hJ'] at h
      have h'' : (n : ZMod p) * (2 * a) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h'').resolve_right (mul_ne_zero h2 ha)
    · have block_matrix_product_first_entry := congrFun (congrFun hk 0) 0
      have h_upper_unipotent_apply := congrFun (congrFun hk 0) 1
      have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun hk 1) 0
      have h_block_one := congrFun (congrFun hk 1) 1
      simp [hJ'] at block_matrix_product_first_entry h_upper_unipotent_apply frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one
      by_cases transition_matrix_existence : k = 0
      · simpa [transition_matrix_existence] using block_matrix_product_first_entry
      · exfalso
        apply hJ₀
        have h0 : J 0 0 = 0 := by
          have : k * (2 * J 0 0) = 0 := by linear_combination h_block_one - block_matrix_product_first_entry
          exact ((mul_eq_zero.mp this).resolve_left transition_matrix_existence |> mul_eq_zero.mp).resolve_left h2
        ext i j
        fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn
  exact ⟨k, 1, by rw [hk]; rfl⟩

end valuation_height_bounds_4
