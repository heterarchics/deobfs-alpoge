import Proofs.derivation_approximation
import Proofs.submodule_valuation_bound

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.valuation_submodule_bounds
open GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set

theorem make_instance (derivation_valuation_trivial_action_consequence : derivation_approximation_framework.derivation_trivial_action_derivation_approximation_framework) (sigma_tendsto_at_top : derivation_approximation_framework.height_reduction_statement) : derivation_approximation_framework.existence_of_approximation_data_derivation_approximation_framework := by
  classical
  intro Ω R _ _ _ _ fg κ _ _ y D teichmuller_rep_eval gt
  obtain ⟨Z₀, morphism_evaluation_at_points⟩ := id fg
  obtain ⟨m, m0, g, degree_bound_s, hg⟩ := (sigma_tendsto_at_top Ω R fg κ y D teichmuller_rep_eval Z₀ Subtype.val).1 gt
  have reg : ∀ j : Option Z₀, full_diophantine_data D m (fun _ => 1) (g * j.elim 1 Subtype.val) := by
    intro j O d
    obtain ⟨u, k, l⟩ := hg O d
    refine ⟨u, k, ?_⟩
    have a : O.valuation (j.elim 1 Subtype.val) ≤ ht (Subtype.val : Z₀ → R) O := by
      rcases j with _ | j
      · exact (map_one O.valuation).trans_le (le_max_left _ _)
      · exact (Finset.le_sup (f := fun i : Z₀ => O.valuation i.1) (Finset.mem_univ j)).trans (le_max_right _ _)
    have b : ht (Subtype.val : Z₀ → R) O ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    rw [map_mul]
    exact (mul_le_mul' l a).trans_eq ((mul_right_comm _ _ _).trans (congrArg (· * O.valuation (wronskian_det_derivation_valuation_bounds_6 D u) ^ m) (inv_mul_cancel₀ b)))
  obtain ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩ := combined_construction (wronskian_det_derivation_valuation_bounds_6 D) (q := Fintype.card κ + 1) m0 (fun _ x => bounded_growth_witness Ω (D ·) x) (fun M x t u t0 r => by
    choose J left_kernel_of_one_minus_eps using r
    exact subset_span ⟨J, (congrArg (derivative_matrix_determinant (D ·)) (funext left_kernel_of_one_minus_eps)).trans (derivation_option_matrix_det_formula D t0 u)⟩) y morphism_evaluation_at_points degree_bound_s fun j O o => derivation_valuation_trivial_action_consequence Ω R fg κ y D teichmuller_rep_eval m m0 _ (reg j) O o
  exact ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩
end derivation_approximation_framework.valuation_submodule_bounds
