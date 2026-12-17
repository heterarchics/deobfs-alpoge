module
public import Proofs.arithmetic_equidistribution_2
import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section

namespace bounded_height_framework.distance_completeness
open NumberField

namespace taylor_coefficient_norm_bounds
variable {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k} {q s : ℕ}

private def max_norm_of_taylor_coefficients (𝒜 : V.covering_data_divisor_valuation_covering_data q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.pointed_stalk_hom F) (w : surjective_valuation_structure F) (i : Fin (q + 1)) : ℝ :=
  (insert 1 (Finset.univ.image fun j => w.norm (P.extend_eval_to_K (𝒜.t i j)))).max'
    (Finset.insert_nonempty _ _)

private theorem norm_bound_at_index (𝒜 : V.covering_data_divisor_valuation_covering_data q s) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.pointed_stalk_hom F) (w : surjective_valuation_structure F) (i : Fin (q + 1)) (j : Fin s) :
    w.norm (P.extend_eval_to_K (𝒜.t i j)) ≤ max_norm_of_taylor_coefficients 𝒜 P w i := by
  unfold max_norm_of_taylor_coefficients
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)

private theorem norm_bound_uniform_taylor_coefficient_norm_bounds (𝒜 : V.covering_data_divisor_valuation_covering_data q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.pointed_stalk_hom F) (w : surjective_valuation_structure F) (i : Fin (q + 1)) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ j, w.norm (P.extend_eval_to_K (𝒜.t i j)) ≤ B) : max_norm_of_taylor_coefficients 𝒜 P w i ≤ B := by
  unfold max_norm_of_taylor_coefficients
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hB
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact h j

private theorem exists_cover_index (𝒜 : V.covering_data_divisor_valuation_covering_data q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.pointed_stalk_hom F) (w : surjective_valuation_structure F) : ∃ i, 𝒜.norm_dominance P w i := by
  classical
  obtain ⟨i₀, hi₀⟩ := 𝒜.covers P.pt
  obtain ⟨i, hi, exists_orthogonal_nilpotent_element⟩ := (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1).exists_min_image
    (max_norm_of_taylor_coefficients 𝒜 P w) ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB h j => ?_⟩
  exact (norm_bound_at_index 𝒜 P w i j).trans
    ((exists_orthogonal_nilpotent_element i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)).trans (norm_bound_uniform_taylor_coefficient_norm_bounds 𝒜 P w i' hB h))

end taylor_coefficient_norm_bounds

open taylor_coefficient_norm_bounds in
theorem main_result_10 : taylor_coefficient_norm_bounds := by
  intro atlas_chart log_bounded k _ _ V D
  obtain ⟨q, s, 𝒜, -, hf⟩ := atlas_chart k V Unit fun _ => D
  choose f hf using hf ()
  refine ⟨fun F _ _ _ P w => -Real.log (w.norm (P.extend_eval_to_K (f (exists_cover_index 𝒜 P w).choose))),
    ?_⟩
  exact log_bounded k V q s 𝒜 D f _ hf fun F _ _ _ P w =>
    ⟨_, (exists_cover_index 𝒜 P w).choose_spec, rfl⟩

end bounded_height_framework.distance_completeness
