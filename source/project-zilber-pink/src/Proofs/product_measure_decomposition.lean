module
public import Proofs.convex_sum_rearrangement
public import Proofs.rational_approximation
import Proofs.admissible_set_convergence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (A : matroid_structure_entropy_decomposition_determinant_3) {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, saturation_set → Γ k}

theorem product_metric_sum_decomposition (hX : mutually_independent set_mapped_x) (a b f : κ → A.M.F)
    (ha : ∀ k, stabilizer_of_coloring (set_mapped_x k) (a k) ∧ (a k).step_mean = 0) (hb : ∀ k, stabilizer_of_coloring (set_mapped_x k) (b k) ∧ (b k).step_mean = 0)
    (hf : ∀ k, stabilizer_of_coloring (set_mapped_x k) (f k) ∧ (f k).step_mean = 0) (r : ℝ≥0) :
    (span_of_finset_pairwise Finset.univ a ⊞₂ r • span_of_finset_pairwise Finset.univ f) ⊞₂ (span_of_finset_pairwise Finset.univ b ⊞₂ r • span_of_finset_pairwise Finset.univ f) =
      span_of_finset_pairwise Finset.univ fun k => (a k ⊞₂ r • f k) ⊞₂ (b k ⊞₂ r • f k) := by
  have hrf : ∀ k, r • f k ∈ zero_valued_set A (set_mapped_x k) := fun k => (admissible_set_property A (set_mapped_x k)).smul r (f k) (hf k)
  have haf : ∀ k, a k ⊞₂ r • f k ∈ zero_valued_set A (set_mapped_x k) :=
    fun k => (admissible_set_property A (set_mapped_x k)).box (a k) (ha k) (r • f k) (hrf k)
  have hbf : ∀ k, b k ⊞₂ r • f k ∈ zero_valued_set A (set_mapped_x k) :=
    fun k => (admissible_set_property A (set_mapped_x k)).box (b k) (hb k) (r • f k) (hrf k)
  rw [scalar_mul_diameter, (product_dist_and_shift A hX (fun k => ha k) hrf).2, (product_dist_and_shift A hX (fun k => hb k) hrf).2,
    (product_dist_and_shift A hX haf hbf).2]

theorem product_metric_double_perturbation (hX : mutually_independent set_mapped_x) (s f : κ → A.M.F) (hs : ∀ k, stabilizer_of_coloring (set_mapped_x k) (s k) ∧ (s k).step_mean = 0)
    (hf : ∀ k, stabilizer_of_coloring (set_mapped_x k) (f k) ∧ (f k).step_mean = 0) (r : ℝ≥0) :
    span_of_finset_pairwise Finset.univ s ⊞₂ (2 * r) • span_of_finset_pairwise Finset.univ f = span_of_finset_pairwise Finset.univ fun k => s k ⊞₂ (2 * r) • f k := by
  have h2f : ∀ k, (2 * r) • f k ∈ zero_valued_set A (set_mapped_x k) :=
    fun k => (admissible_set_property A (set_mapped_x k)).smul (2 * r) (f k) (hf k)
  rw [scalar_mul_diameter, (product_dist_and_shift A hX (fun k => hs k) h2f).2]

theorem product_distance_squared (hX : mutually_independent set_mapped_x) (x x' : κ → A.M.F) (hx : ∀ k, stabilizer_of_coloring (set_mapped_x k) (x k) ∧ (x k).step_mean = 0)
    (hx' : ∀ k, stabilizer_of_coloring (set_mapped_x k) (x' k) ∧ (x' k).step_mean = 0) :
    dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (product_dist_and_shift A hX (fun k => hx k) (fun k => hx' k)).1

theorem product_of_local_spaces {Δ : κ → Type} {V : ∀ k, saturation_set → Δ k} (hV : mutually_independent V) (hL : ∀ k, Loc (V k)) :
    span_of_finset_pairwise Finset.univ (fun k => gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (V k)) = gamma_condition A.toadmissible_structure_entropy_decomposition_determinant (fun ω k => V k ω) := by
  rw [← scale_one_gives_second A.toadmissible_structure_entropy_decomposition_determinant hV hL]
  simp [convex_combination_probabilistic_independence_bounds_3]

end additive_combinatorics_sieve
