module

public import Proofs.idempotent_decomposition
public import Proofs.submodule_seminorm_lattice

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.idempotent_annihilator
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} (G : orthogonal_idempotent_decomposition_spectral_decomposition_core M ι)

theorem indicator_empty_set_is_zero : G.probability_x ∅ = 0 := by
  simp [orthogonal_idempotent_decomposition_spectral_decomposition_core.probability_x]

theorem indicator_times_projection_in_set {s : Set ι} {i : ι} (h : i ∈ s) : G.probability_x s * G.π i = G.π i := by
  rw [← G.singleton_indicator_eq_pi i, G.applied_to_eigenvector, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem indicator_times_projection_not_in_set {s : Set ι} {i : ι} (h : i ∉ s) : G.probability_x s * G.π i = 0 := by
  rw [← G.singleton_indicator_eq_pi i, G.applied_to_eigenvector, Set.inter_singleton_eq_empty.2 h, indicator_empty_set_is_zero]

theorem idempotent_agrees_on_matching {f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.probability_x s = g * G.probability_x s := by
  simp only [orthogonal_idempotent_decomposition_spectral_decomposition_core.probability_x, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem vanishing_against_all_projections_implies_zero {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  have := idempotent_agrees_on_matching G (g := 0) (s := Set.univ) fun i _ => by rw [h, zero_mul]
  rwa [G.indicator_univ_2, mul_one, mul_one] at this

section shift
variable {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem indicator_absorption_under_mapping (hs : ∀ i ∈ s, φ i ∈ s') : G.probability_x s' * f * G.probability_x s = f * G.probability_x s := by
  exact idempotent_agrees_on_matching G fun i hi => by rw [mul_assoc, h, ← mul_assoc, indicator_times_projection_in_set G (hs i hi)]

theorem disjoint_support_product_zero (hs : ∀ i ∈ s, φ i ∉ s') : G.probability_x s' * f * G.probability_x s = 0 := by
  refine (idempotent_agrees_on_matching G (g := 0) fun i hi => ?_).trans (zero_mul _)
  rw [mul_assoc, h, ← mul_assoc, indicator_times_projection_not_in_set G (hs i hi), zero_mul, zero_mul]

theorem support_inclusion_inequality (hs : ∀ i ∈ s, φ i ∈ s') : (G.sub_2 s).sub_map_by_endomorphism f ≤ G.sub_2 s' := by
  refine (G.indicator_submodule_annihilator_map (fun i => by rw [← h, mul_assoc, G.idem]) s).trans
    (G.indicator_submodule_mono ?_)
  rintro _ ⟨i, hi, rfl⟩ _
  exact hs i hi

end shift

def annihilator_submodule_idempotent_annihilator (A B : M.Sub Unit) : Submodule K M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra where
  carrier := {f | A.sub_map_by_endomorphism f ≤ B}
  add_mem' {f g} hf hg := (Sub.sub_map_by_endomorphism_add_le f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.sub_map_by_endomorphism_zero A).trans_le bot_le
  smul_mem' c f hf := (Sub.submodule_map_smul_le_submodule_lattice_operations_2 c f A).trans hf

def sandwich_submodule (e' e : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Submodule K M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem membership_iff_triple_product_zero {e' e f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} : f ∈ sandwich_submodule e' e ↔ e' * f * e = 0 := by
  exact Iff.rfl

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.idempotent_annihilator
