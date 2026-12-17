module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

open diophantine_approximation_height_bounds

namespace zmod_lattice_expansion

theorem zmod_val_as_complex (q : ℕ) [NeZero q] (x : ℤ) :
    (((x : ZMod q).val : ℕ) : ℂ) = x - q * ((x / q : ℤ) : ℂ) := by
  have h1 : (((x : ZMod q).val : ℕ) : ℂ) = ((((x : ZMod q).val : ℕ) : ℤ) : ℂ) := by norm_cast
  rw [h1, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

theorem period_pair_lattice_expansion (Λ : PeriodPair) (p : ℕ) [NeZero p] (w_measure ν₁ α β : ℤ) (k : ℕ) :
    sum_of_two_lattice_shifts Λ ![(α : ZMod 2), β] ((-(k : ZMod p)) • ![(w_measure : ZMod p), ν₁]) =
      (α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((w_measure * Λ.ω₁ + ν₁ * Λ.ω₂) / p) +
        (((-(α / 2) - (-(k * w_measure)) / p : ℤ) : ℂ) * Λ.ω₁ +
          ((-(β / 2) - (-(k * ν₁)) / p : ℤ) : ℂ) * Λ.ω₂) := by
  have e0 : -(k : ZMod p) * (w_measure : ZMod p) = ((-(k * w_measure) : ℤ) : ZMod p) := by push_cast; ring
  have e1 : -(k : ZMod p) * (ν₁ : ZMod p) = ((-(k * ν₁) : ℤ) : ZMod p) := by push_cast; ring
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [sum_of_two_lattice_shifts, lattice_point_from_zmod_pair, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  rw [e0, e1, zmod_val_as_complex p, zmod_val_as_complex p, zmod_val_as_complex 2, zmod_val_as_complex 2]
  push_cast
  field_simp
  ring

end zmod_lattice_expansion

theorem periodic_function_sum_identity_sigma_four_decomposition_3 : zmod_lattice_expansion := by
  intro Λ p _ w_measure ν₁ α β f hf
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Finset.sum_nbij' (fun k => -(k : ZMod p)) (fun t => (-t).val) ?_ ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_univ _
  · intro t _
    exact Finset.mem_range.2 (ZMod.val_lt _)
  · intro k hk
    simp [ZMod.val_natCast_of_lt (Finset.mem_range.1 hk)]
  · intro t _
    simp
  · intro k _
    rw [zmod_lattice_expansion.period_pair_lattice_expansion, hf _ _ (PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩)]

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
