module

public import Proofs.tensor_refinement
public import Proofs.exponentiation_tensor_bounds
import Proofs.sqrt_two_pow_convergence

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem multidimensional_tendsto_convergence (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : finite_gen_and_algebraic_trivial (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), gaussian_space_structure r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (onepoint_action 1 (fun k => (multi_index_state_construction (n j) j (b k).c).up (-(b k).h))
          (fun i => (multi_index_state_construction (n j) j (a i).c).up (a i).h) m).ex F 1) preserved_under_map_commutation_under_algebra_map
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy : (preserved_under_map_commutation_under_algebra_map : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h_vanishing_weight : vanishing_weight_condition (preserved_under_map_commutation_under_algebra_map : Filter ℕ) (symmetrized_configurations.lattice_element_symmetrized_configurations n e) := fun ξ => (symmetrized_configurations.is_lattice_homomorphism n e ξ).mono_left hhy
  have h_lift_preserves_pair := fun ξ ζ => (symmetrized_configurations.tendsto_exponential_of_distance F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := ultrafilter_limit_exists_indexed_norm_entropy_fiber_2 F preserved_under_map_commutation_under_algebra_map one_pos (symmetrized_configurations.lattice_element_symmetrized_configurations n e) (symmetrized_configurations.lattice_element_symmetrized_configurations n e) h_vanishing_weight h_vanishing_weight
    fun ξ ζ => ⟨_, (h_lift_preserves_pair ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ index_map_x β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.one_2 F ξ ζ) (h_lift_preserves_pair ξ ζ)⟩,
    fun b a m hb ha => symmetrized_configurations.tendsto_matrix_exponential_convergence F he hn hhy hr b a m hb ha⟩
  · refine symmetrized_configurations.holder_inequality_tag F n e hr m hθ (fun _ => symmetrized_configurations.is_convex_comb_tag_refl θ _) ?_
    rintro (_ | i)
    exacts [rfl, symmetrized_configurations.is_convex_comb_tag_refl θ _]
  · refine symmetrized_configurations.holder_inequality_tag F n e hr m hθ ?_ fun _ => symmetrized_configurations.is_convex_comb_tag_refl θ _
    rintro (_ | k)
    exacts [rfl, symmetrized_configurations.is_convex_comb_tag_refl θ _]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
