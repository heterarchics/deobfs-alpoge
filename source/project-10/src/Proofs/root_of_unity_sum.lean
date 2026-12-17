module
public import Proofs.galois_height_averaging

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core

theorem root_of_unity_sum_identity_algebraic_height_bounds_5 {L M : Type} [Field L] [AddCommMonoid M] [Module L M] {ζ : L} {N : ℕ}
    (hζ : IsPrimitiveRoot ζ N) (v : ℕ → M) :
    ∑ k : Fin N, ∑ j ∈ Finset.range N, ζ ^ (j * (k : ℕ)) • v j = (N : L) • v 0 := by
  rw [Finset.sum_comm]
  have hsum : ∀ j ∈ Finset.range N,
      ∑ k : Fin N, ζ ^ (j * (k : ℕ)) • v j = (if j = 0 then (N : L) else 0) • v j := by
    intro j hj
    rw [← Finset.sum_smul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ (j * k)) N]
    split_ifs with h0
    · subst h0
      simp
    · have kernel_nonzero : ζ ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.mp hj)
      simp_rw [pow_mul]
      rw [geom_sum_eq kernel_nonzero, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
  rw [Finset.sum_congr rfl hsum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    simp only [Finset.mem_range, not_lt, Nat.le_zero] at h
    subst h
    simp

theorem main_result_placeholder_algebraic_height_bounds_5 : sum_identities_with_primitive_root := by
  intro L _ d s ζ x g π u i hζ
  constructor
  · simp only [branch_data.pair_def, branch_data_tuple_constructor, Bool.false_eq_true, ↓reduceIte, add_zero]
    have h := root_of_unity_sum_identity_algebraic_height_bounds_5 (M := L) hζ (fun j => mobius_transforms u (x ((π ^ j) i)))
    simp only [smul_eq_mul, pow_zero, Equiv.Perm.one_apply] at h
    exact h
  · simp only [branch_data.braid_vector, branch_data_tuple_constructor]
    have h := root_of_unity_sum_identity_algebraic_height_bounds_5 (M := Fin s → L) hζ
      (fun j => mobius_derivatives u (x ((π ^ j) i)) • g ((π ^ j) i))
    simp only [pow_zero, Equiv.Perm.one_apply, smul_smul] at h ⊢
    exact h

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
