import Proofs.derivation_approximation
import Proofs.submodule_valuation_bound

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.valuation_submodule_bounds
open GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Submodule Set

theorem make_instance (submatrix_top_left_sum_type : derivation_approximation_framework.derivation_trivial_action_derivation_approximation_framework) (sigma_tendsto_at_top : derivation_approximation_framework.omitted_set_continuity) : derivation_approximation_framework.exists_auxiliary_structure := by
  classical
  intro Ω R _ _ _ _ fg κ _ _ y D G_composition gt
  obtain ⟨Z₀, morphism_evaluation_at_points⟩ := id fg
  obtain ⟨m, m0, g, g_at_base, hg⟩ := (sigma_tendsto_at_top Ω R fg κ y D G_composition Z₀ Subtype.val).1 gt
  have reg : ∀ j : Option Z₀, full_data_transcendence_bounded_freeness D m (fun _ => 1) (g * j.elim 1 Subtype.val) := by
    intro j O d
    obtain ⟨u, k, l⟩ := hg O d
    refine ⟨u, k, ?_⟩
    have a : O.valuation (j.elim 1 Subtype.val) ≤ ht (Subtype.val : Z₀ → R) O := by
      rcases j with _ | j
      · exact (map_one O.valuation).trans_le (le_max_left _ _)
      · exact (Finset.le_sup (f := fun i : Z₀ => O.valuation i.1) (Finset.mem_univ j)).trans (le_max_right _ _)
    have b : ht (Subtype.val : Z₀ → R) O ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    rw [map_mul]
    exact (mul_le_mul' l a).trans_eq ((mul_right_comm _ _ _).trans (congrArg (· * O.valuation (wronskian_2x2 D u) ^ m) (inv_mul_cancel₀ b)))
  obtain ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩ := index_type_constructor (wronskian_2x2 D) (q := Fintype.card κ + 1) m0 (fun _ x => derivative_span_submodule_derivation_approximation_framework Ω (D ·) x) (fun M x t u t0 r => by
    choose J left_kernel_of_one_minus_eps using r
    exact subset_span ⟨J, (congrArg (wronskian_divisibility_by_gcd (D ·)) (funext left_kernel_of_one_minus_eps)).trans (derivation_option_matrix_det_formula D t0 u)⟩) y morphism_evaluation_at_points g_at_base fun j O o => submatrix_top_left_sum_type Ω R fg κ y D G_composition m m0 _ (reg j) O o
  exact ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩
end derivation_approximation_framework.valuation_submodule_bounds
