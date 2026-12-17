module

public import Proofs.prime_reduction_compatibility
public import Proofs.step_function_lattice_metric
public import Proofs.sup_convolution_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.adapted_step_submodule_bounds
open entropy_decomposition_determinant Filter Topology

def is_adapted (A : matroid_structure_entropy_decomposition_determinant_3) (y : A.M.F) : Prop := ∀ c, y.step c ∈ A.step_family

theorem canonical_is_adapted {A : matroid_structure_entropy_decomposition_determinant_3} {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.exact_normal_structure) : is_adapted A (A.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem is_adapted.translate_step {A : matroid_structure_entropy_decomposition_determinant_3} {y : A.M.F} (h : is_adapted A y) (c : ℝ) :
    is_adapted A (y.translate_step c) :=
  fun a => h (a - c)

theorem is_adapted.quantize_step {A : matroid_structure_entropy_decomposition_determinant_3} {y : A.M.F} (h : is_adapted A y) (δ θ : ℝ) (hδ : 0 < δ) :
    is_adapted A (y.quantize_step δ θ hδ) :=
  fun a => h _

theorem is_adapted.is_rat_trunc {A : matroid_structure_entropy_decomposition_determinant_3} {y : A.M.F} (h : is_adapted A y) (R : ℝ≥0) : is_adapted A (y.is_rat_trunc R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ A.step_family
  split_ifs
  · exact A.top_in
  · exact h a
  · exact A.bot_in

theorem finite_step_dense_approximation {A : matroid_structure_entropy_decomposition_determinant_3} (hm : lift_sum_formula (A.M.Sub Unit) = 1) {y : A.M.F} (h : is_adapted A y) {ε : ℝ}
    (hε : 0 < ε) : ∃ y' : A.M.F, (Set.range y'.step).Finite ∧ is_adapted A y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (step_function_structure_entropy_decomposition_determinant.shift_approximates_x (y.quantize_step (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.quantize_step (ε / 2) 0 hδ).is_rat_trunc n, step_function_structure_entropy_decomposition_determinant.has_finite_step_range y 0 hδ n, (h.quantize_step _ _ _).is_rat_trunc _, ?_⟩
  have h1 : dist y (y.quantize_step (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) hδ y
  calc dist y ((y.quantize_step (ε / 2) 0 hδ).is_rat_trunc n)
      ≤ dist y (y.quantize_step (ε / 2) 0 hδ) + dist (y.quantize_step (ε / 2) 0 hδ) ((y.quantize_step (ε / 2) 0 hδ).is_rat_trunc n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end additive_combinatorics_sieve.adapted_step_submodule_bounds
