module
public import Proofs.sieve_truncation_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

namespace additive_combinatorics_sieve

variable {g : Parameters} {Lp : ℕ}

theorem flat_sequence.trunc_increment_characterization (t : flat_sequence g Lp) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ t.n) :
    ∃ l : ℕ, (∀ i, l ≤ i → i < l + Lp → (t.trunc r).f i = (t.trunc (r - 1)).f i + 1) ∧
      ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc r).f i = (t.trunc (r - 1)).f i := by
  classical
  have hex : ∃ i, t.amf_construction i < r := ⟨g.K, by rw [t.zero g.K le_rfl]; omega⟩
  have hlt : ∀ i, i < Nat.find hex → r ≤ t.amf_construction i := fun i hi => not_lt.mp (Nat.find_min hex hi)
  have independent_on_Z : ∀ i, Nat.find hex ≤ i → t.amf_construction i < r := fun i hi =>
    lt_of_le_of_lt (t.anti hi) (Nat.find_spec hex)
  have hn : t.n = t.amf_construction 0 := rfl
  have hLp : Lp ≤ Nat.find hex := by
    by_contra h
    push_neg at h
    have h1 := independent_on_Z (Nat.find hex) le_rfl
    have h2 := t.flat (Nat.find hex) h
    omega
  refine ⟨Nat.find hex - Lp, fun i h1 h2 => ?_, fun i h => ?_⟩
  · have a1 := hlt i (by omega)
    have a2 := independent_on_Z (i + Lp) (by omega)
    simp only [flat_sequence.trunc, Nat.min_def]
    split_ifs <;> omega
  · rcases h with h | h
    · have a1 := hlt i (by omega)
      have a2 := hlt (i + Lp) (by omega)
      simp only [flat_sequence.trunc, Nat.min_def]
      split_ifs <;> omega
    · have a1 := independent_on_Z i (by omega)
      have a2 : t.amf_construction (i + Lp) ≤ t.amf_construction i := t.anti (by omega)
      simp only [flat_sequence.trunc, Nat.min_def]
      split_ifs <;> omega

theorem flat_sequence.trunc_upper_bound (t : flat_sequence g Lp) (r i : ℕ) : (t.trunc r).f i ≤ r := by
  simp only [flat_sequence.trunc]
  omega

theorem flat_sequence.trunc_zero_is_zero_additive_combinatorics_sieve_2 (t : flat_sequence g Lp) (i : ℕ) : (t.trunc 0).f i = 0 := by
  simp only [flat_sequence.trunc]
  omega

end additive_combinatorics_sieve
