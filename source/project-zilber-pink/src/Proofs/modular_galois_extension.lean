module
public import Proofs.sieve_truncated_sequence
public import Proofs.renaming_dependent_functions

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem modular_galois_extension {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : saturation_set → ZMod q₀} {Y : saturation_set → ZMod q'}
    (h : proper_analytic_action_data (pair_height_add X Y)) (v : ℤ) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g X = coprimality_of_Z_up X (fun o => -v * inv_apply_2 Y o) ∧ loc_action g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  obtain ⟨g, hg, h_fiberwise_renaming⟩ := exists_adjusted_element hX hXY fun y => Equiv.addRight (((-v * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₀))
  refine ⟨g, ?_, h_fiberwise_renaming⟩
  rw [hg]
  funext o
  simp [coprimality_of_Z_up, inv_apply_2]

end additive_combinatorics_sieve
