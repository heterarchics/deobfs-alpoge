module

public import Proofs.orthogonal_idempotent_decomp_2
public import Proofs.submodule_map_lattice

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.idempotent_annihilator
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} (G : orthogonal_idempotent_decomposition_unitary_approximation_setup M ι)

theorem idempotent_empty_set_is_zero : G.probability_x ∅ = 0 := by simp [orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x]

theorem idempotent_times_pi_in_set {s : Set ι} {i : ι} (h : i ∈ s) : G.probability_x s * G.π i = G.π i := by
  rw [← G.indicator_singleton_x, G.indicator_mul_inter, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem idempotent_times_pi_not_in_set {s : Set ι} {i : ι} (h : i ∉ s) : G.probability_x s * G.π i = 0 := by
  rw [← G.indicator_singleton_x, G.indicator_mul_inter, Set.inter_singleton_eq_empty.2 h, idempotent_empty_set_is_zero G]

theorem idempotent_agrees_on_matching {f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.probability_x s = g * G.probability_x s := by
  simp only [orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem vanishing_on_all_pi_implies_zero {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  rw [← mul_one f, ← G.indicator_univ_2, idempotent_agrees_on_matching G (g := 0) fun i _ => by rw [h, zero_mul], zero_mul]

section shift
variable {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem equiv_pi_interaction (i : ι) : f * G.π i = G.π (φ i) * f * G.π i := by
  rw [← h, mul_assoc, G.idem]

theorem idempotent_product_nonzero_under_phi (hs : ∀ i ∈ s, φ i ∈ s') : G.probability_x s' * f * G.probability_x s = f * G.probability_x s :=
  idempotent_agrees_on_matching G fun i hi => by rw [mul_assoc, h, ← mul_assoc, idempotent_times_pi_in_set G (hs i hi)]

theorem idempotent_product_zero_under_phi (hs : ∀ i ∈ s, φ i ∉ s') : G.probability_x s' * f * G.probability_x s = 0 := by
  rw [idempotent_agrees_on_matching G (g := 0) fun i hi => by
    rw [mul_assoc, h, ← mul_assoc, idempotent_times_pi_not_in_set G (hs i hi), zero_mul, zero_mul], zero_mul]

theorem monotone_annihilator_subset (hs : ∀ i ∈ s, φ i ∈ s') : (G.sub_2 s).map_algEndo f ≤ G.sub_2 s' :=
  (G.mulLeft_le_supr_image (equiv_pi_interaction G h) s).trans (G.fixed_points_monotone fun _ ⟨i, hi, e⟩ _ => e ▸ hs i hi)

end shift

def annihilator_submodule_idempotent_annihilator (A B : M.Sub Unit) : Submodule K M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra where
  carrier := {f | A.map_algEndo f ≤ B}
  add_mem' {f g} hf hg := (Sub.map_algEndo_add_le f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.map_algEndo_zero A).trans_le bot_le
  smul_mem' c f hf := (Sub.sub_map_smul_le_submodule_lattice_operations_2 c f A).trans hf

def sandwich_submodule (e' e : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Submodule K M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem mem_sandwich_submodule_iff {e' e f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} : f ∈ sandwich_submodule e' e ↔ e' * f * e = 0 := .rfl

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.idempotent_annihilator
