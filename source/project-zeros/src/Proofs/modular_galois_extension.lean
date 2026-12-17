module
public import Proofs.mollifier_step_functions
public import Proofs.renaming_dependent_functions

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem modular_galois_extension {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : product_finite_type → ZMod q₀} {Y : product_finite_type → ZMod q'}
    (h : uniform_random_variable (shifted_pair X Y)) (v : ℤ) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g X = shift_label X (fun o => -v * lift_vec_to_O Y o) ∧ loc_action g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  obtain ⟨g, hg, h_fiberwise_renaming⟩ := exists_adjusted_element hX hXY fun y => Equiv.addRight (((-v * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₀))
  refine ⟨g, ?_, h_fiberwise_renaming⟩
  rw [hg]
  funext o
  simp [shift_label, lift_vec_to_O]

end additive_combinatorics_sieve
