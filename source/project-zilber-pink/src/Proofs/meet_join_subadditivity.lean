module
public import Proofs.equivariant_retraction_congruence
public import Proofs.step_function_convolution_3

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.monotone_retraction_generator

section Lattice
variable {L : Type*} [valued_complete_lattice L]

theorem equivalence_respects_pairing {n n' z z' : step_function_structure_entropy_decomposition_determinant L} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (k : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' z)
    (k' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' z') : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' n ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' n' := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence hn] at k k'
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence hz, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence hz]
  constructor <;> linarith [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.determinant_increases_distance hz n, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.determinant_increases_distance hz n', hermitian_trace_form_symmetric n z, hermitian_trace_form_symmetric n z', hermitian_trace_form_symmetric n' z, hermitian_trace_form_symmetric n' z']

theorem val_subadditive_on_join {S A B : L} (h : S = A ⊔ B) : val S ≤ val A + val B := by
  subst h
  linarith [valued_lattice.val_add_modular A B, valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 (A ⊓ B)]
end Lattice

variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

variable [Infinite K]

theorem meet_subadditivity (x : transfer_structure_embedding_tower_proportionality Λ M) {S A B : M.Sub Unit}
    (h : ∀ t, val (x.1 t ⊓ S) ≤ val (x.1 t ⊓ A) + val (x.1 t ⊓ B)) :
    val (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S) ≤ val (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A) + val (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ B) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  exact le_of_tendsto_of_tendsto' (transfer_structure_embedding_tower_proportionality.inf_tendsto x _) ((transfer_structure_embedding_tower_proportionality.inf_tendsto x _).add (transfer_structure_embedding_tower_proportionality.inf_tendsto x _)) h

namespace monotone_retraction_structure
variable {j : ℕ} {s : OnePoint K} {c : pair_with_step_bound M} {F F' : transfer_structure_embedding_tower_proportionality Λ M →o M.Sub Unit} (hF : monotone_retraction_structure j s c F)
include hF

theorem meet_join_decomposition_retraction_valuation_congruence (x : transfer_structure_embedding_tower_proportionality Λ M) {S A B : M.Sub Unit} (hA : A ≤ S) (hB : B ≤ S) (hAB : Disjoint A B)
    (threshold_k : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A) (finite_intersection_property : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' B) (h : ∀ t, x.1 t ⊓ S = x.1 t ⊓ A ⊔ x.1 t ⊓ B) :
    F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S) = F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A) ⊔ F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ B) := by
  have up : ∀ {T : M.Sub Unit}, T ≤ S → F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ T) ≤ F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S) := fun {T} hT => by
    have hc : transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ T ≤ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S := by rw [← inf_eq_left.2 hT, transfer_structure_embedding_tower_proportionality.preserves_meet]; exact inf_le_right
    exact F.monotone (inf_le_inf_left _ hc)
  have hP := hF.map_bounded_by_sub_unit threshold_k (x := x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A) inf_le_right
  have hQ := hF.map_bounded_by_sub_unit finite_intersection_property (x := x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ B) inf_le_right
  have bot := (hAB.mono hP hQ).eq_bot
  refine (valued_lattice.antisymmetry_of_val (sup_le (up hA) (up hB)) ?_).symm
  have mod := valued_lattice.val_add_modular (F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A)) (F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ B))
  rw [bot, valued_complete_lattice.val_bot, hF.val, hF.val] at mod
  linarith [hF.val (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S), meet_subadditivity x fun t => val_subadditive_on_join (h t)]

theorem relation_preservation_under_F {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z) (hz' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z')
    {x : transfer_structure_embedding_tower_proportionality Λ M} (hx : ∀ t, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (x.1 t)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (F x) := by
  have hk := equivalence_respects_pairing hn c.weight_inverse_exists hz hz'
  refine (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.equality_characterization hn (F x)).2 fun a ha => ?_
  have e := hF.meet_join_decomposition_retraction_valuation_congruence x le_top le_top (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.is_compl hn ha).disjoint (hk.1 a) (hk.2 (-a)) fun t => by
    rw [inf_top_eq]; exact (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.equality_characterization hn _).1 (hx t) a ha
  rw [transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top, inf_top_eq] at e
  have part : ∀ {T : M.Sub Unit}, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' T → F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ T) ≤ F x ⊓ T := fun hT =>
    le_inf (F.monotone inf_le_left) (hF.map_bounded_by_sub_unit hT inf_le_right)
  exact le_antisymm (e.le.trans (sup_le_sup (part (hk.1 a)) (part (hk.2 (-a))))) (sup_le inf_le_left inf_le_left)

end monotone_retraction_structure

end matrix_step_filtration_foundations.monotone_retraction_generator
end entropy_decomposition_determinant
