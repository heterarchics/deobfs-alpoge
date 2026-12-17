module

public import Proofs.lipschitz_step_function_bounds
public import Proofs.pi_submodule_lift_lattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R}
open normed_smul_metric_space

private theorem bdd_below_dist_along_ray (V x y : M.F) : BddBelow (Set.range fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private theorem chain_comparability {L : Type*} [valued_complete_lattice L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]

namespace filtration_x
variable (C : M.filtration_x) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem distance_invariant_under_filtration_projection (x : M.F) : inner_product_form (C.step_chart_map x) (C.step_chart_map V) = inner_product_form x V :=
  C.map_eq_filtration_chain_constructions_3 x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]

private theorem inf_dist_le_proj_dist_conditional {x : M.F} {A : ℝ≥0} (hx : step_function_structure_entropy_decomposition_determinant.bounded_support_step x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.step_chart_map x) (C.step_chart_map y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (step_function_structure_entropy_decomposition_determinant.inf_dist_bounded_by_comp (Finset.univ.image g) (2 * A) V x y).trans ?_
  have morphism_evaluation_at_points := fun j a => chain_comparability (hg j)
    (step_function_structure_entropy_decomposition_determinant.step_comparability_under_comp (step_function_structure_entropy_decomposition_determinant.step_function_is_lipschitz_orthogonal_pair_lattice_steps_2 (Finset.univ.image g) (2 * A)) V (g j) a)
  have hX := fun j a => chain_comparability (hg j)
    (step_function_structure_entropy_decomposition_determinant.step_comparability_with_comp_offset _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize step_function_structure_entropy_decomposition_determinant.comp _ (step_function_structure_entropy_decomposition_determinant.step_function_is_lipschitz_orthogonal_pair_lattice_steps_2 (Finset.univ.image g) (2 * A)) V = Z at morphism_evaluation_at_points hX ⊢
  have iso : dist (C.step_chart_map (y ⊞₂ Z)) (C.step_chart_map (x ⊞₂ Z)) = dist (y ⊞₂ Z) (x ⊞₂ Z) :=
    step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_dist_preserving _ _ _ (C.map_eq_filtration_chain_constructions_3 _ hX)
  have box : ∀ z, C.step_chart_map (z ⊞₂ Z) = C.step_chart_map z ⊞₂ C.step_chart_map Z := fun z =>
    C.map_gen_x.smul_preserves_sup (C.map_eq_filtration_chain_constructions_3 z morphism_evaluation_at_points)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using shift_isometry _ (C.step_chart_map Z) _ (C.step_chart_map Z)

theorem inf_dist_le_proj_dist (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.step_chart_map x) (C.step_chart_map y) := by
  have lim : Tendsto (fun n : ℕ => dist (C.step_chart_map x) (C.step_chart_map y) + 2 * dist x (x.is_unit_dilation n)) atTop
      (𝓝 (dist (C.step_chart_map x) (C.step_chart_map y))) := by
    simpa using ((step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps x).const_mul 2).const_add (dist (C.step_chart_map x) (C.step_chart_map y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := inf_dist_le_proj_dist_conditional C hC (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support x n) y
  have h₂ : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x (x.is_unit_dilation n) ≤
      ⨅ t : ℝ≥0, dist (x.is_unit_dilation n ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have := shift_isometry x (t • V) (x.is_unit_dilation n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (bdd_below_dist_along_ray V x y) t, dist_triangle (x ⊞₂ t • V) (x.is_unit_dilation n ⊞₂ t • V) (y ⊞₂ t • V)]
  have h₃ : dist (C.step_chart_map x) (C.step_chart_map (x.is_unit_dilation n)) ≤ dist x (x.is_unit_dilation n) := by
    simpa [filtration_x.to_submodule_morphism_coe] using C.map_gen_x.projection_is_lipschitz_one.dist_le_mul x (x.is_unit_dilation n)
  linarith [dist_triangle_left (C.step_chart_map (x.is_unit_dilation n)) (C.step_chart_map y) (C.step_chart_map x)]
end filtration_x

theorem finite_step_decomposition_matroid_filtration_valuation {W : M.F} (hW : (Set.range W.step).Finite) : ∃ (C : M.filtration_x) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.step_chart_map W = C.stepFunction_of_vec v := by
  obtain ⟨n, β, mono, top, eq⟩ := step_function_structure_entropy_decomposition_determinant.step_range_finite_decomposition hW
  let c : Fin (n + 2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast : ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last : c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti : Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n + 1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    filtration_x.step_function_equals_transformed_vector _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))

theorem approx_by_chain_vector (V : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (C : M.filtration_x) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.step_chart_map V) (C.stepFunction_of_vec v) < ε := by
  obtain ⟨W, fin, steps, of_target⟩ := V.dense_finite_step_approximation hε
  obtain ⟨C, v, hC, e⟩ := finite_step_decomposition_matroid_filtration_valuation fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [filtration_x.to_submodule_morphism_coe] using C.map_gen_x.projection_is_lipschitz_one.dist_le_mul V W) of_target
end finite_strict_complete_distance

end entropy_decomposition_determinant
