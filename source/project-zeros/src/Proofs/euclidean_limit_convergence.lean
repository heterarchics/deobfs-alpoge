module

public import Proofs.fiber_extension_refinement
public import Proofs.shifted_convolution_exponent
import Proofs.sqrt_two_pow_convergence

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open symmetrized_configurations

theorem flat_euclidean_limit_convergence (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : tagged_rmk (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), gaussian_convexity_structure r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ))
        (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (onepoint_action 1 (fun k => (multi_index_state_construction (n j) j (b k).c).up (-(b k).h))
          (fun i => (multi_index_state_construction (n j) j (a i).c).up (a i).h) m).ex F 1) ultrafilter_on_naturals
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hle : (ultrafilter_on_naturals : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have h_approx_cond_14 : vanishing_weight_condition (ultrafilter_on_naturals : Filter ℕ) (lattice_element_symmetrized_configurations n e) := fun c => (is_lattice_homomorphism n e c).mono_left hle
  obtain ⟨r, hr, hs⟩ := ultrafilter_limit_exists_indexed_norm_entropy_fiber_4 F ultrafilter_on_naturals one_pos (lattice_element_symmetrized_configurations n e) (lattice_element_symmetrized_configurations n e) h_approx_cond_14 h_approx_cond_14 fun c k =>
      ⟨_, ((tendsto_exponential_of_distance F he hn c k).eventually
        (eventually_le_nhds (lt_add_one _))).filter_mono hle⟩
  refine ⟨r, ⟨hs, fun b a m ξ index_map_x β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_, fun ξ ζ => ?_⟩,
    tendsto_matrix_exponential_convergence F he hn hle hr⟩
  · exact holder_inequality_tag F n e hr m hθ (fun k => is_convex_comb_tag_refl θ (b k))
      (by rintro (_ | i) <;> first | rfl | exact is_convex_comb_tag_refl θ _)
  · exact holder_inequality_tag F n e hr m hθ (by rintro (_ | k) <;> first | rfl | exact is_convex_comb_tag_refl θ _)
      fun i => is_convex_comb_tag_refl θ (a i)
  · exact tendsto_nhds_unique (asymptotic_convergence_condition.stab_one F hr ξ ζ) ((tendsto_exponential_of_distance F he hn ξ ζ).mono_left hle)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
