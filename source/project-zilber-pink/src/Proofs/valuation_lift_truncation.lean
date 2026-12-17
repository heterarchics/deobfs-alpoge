module

public import Proofs.module_element_vanishing_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

structure valuation_lift_structure (D : dense_data_structure W) (η l : ℝ) (G : divisibility_structure W j) where
  T : ultrapower_structure (chosen_scalar_action_map W j) (mf_truncation G)
  Z : admissible_data_probabilistic_independence_bounds p T.N
  valuation_lift : ∀ d : finsupp_zmod_p p, d ≠ 0 → Z.F 1 d = T.low (select_good_mf G (Submodule.span (ZMod p) {d}))
  h_val_lift_eq : ∀ φ, is_nonzero_vanishing_eventually p φ → Z.H 1 φ = T.to_onnf_abbrev.to_module_map (eventually_vanishing_lift D η l G φ)

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}

namespace valuation_lift_structure

variable (O : valuation_lift_structure D η l G)

abbrev to_onnf_abbrev (u : W.M.F) : O.T.N.F := O.T.to_onnf_abbrev.to_module_map u

abbrev G' (a : localization_at_prime_derivation_existence_localization p j) : O.T.N.F := O.to_onnf_abbrev (G.up (j + 1) (lift_to_zmod_p_pow a))

def low_truncation_spectral_lift_constructions (g : transfer_structure_congruence p j) (i : ℕ) : O.T.N.F := O.T.low fun d => lift_to_module_element G g ((Finset.range d).erase i)

end valuation_lift_structure

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
