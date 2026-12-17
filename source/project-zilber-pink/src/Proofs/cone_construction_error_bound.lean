module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.probabilistic_independence_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)

def cone_construction_additive_combinatorics_sieve (n : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → saturation_set → ZMod (p ^ n)) (i j : σ) (s : ℤ) : W.M.F :=
  Cone.cone_module_from_family S n b fun ω α => update_add_multiple_additive_combinatorics_sieve E i j (s : ZMod (p ^ n)) α ω

def one_point_elim_weight (x : ℤ → W.M.F) (r : OnePoint (ZMod p)) : W.M.F := r.elim 0 fun v => x (v.val : ℤ)

def error_term_bound_additive_combinatorics_sieve (poly_bounded_at T τ : ℝ) (card k : ℕ) : ℝ :=
  10 ^ 4 * poly_bounded_at ^ 2 * T ^ 4 * (1 + k ^ 2 * mutual_info_fano_fintype (8 * card * τ) (3 * T ^ 2))

end additive_combinatorics_sieve
