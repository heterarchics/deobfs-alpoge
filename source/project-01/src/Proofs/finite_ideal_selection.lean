import Proofs.valuation_subalgebra_property
import Proofs.good_point_field_iso
import Proofs.ideal_eval_preservation

noncomputable section

open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity ideal_saturation_main_theorems.effective_ideal_finiteness ideal_saturation_main_theorems.valuation_ring_ideal_equivalence transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

namespace ideal_saturation_main_theorems.G

theorem extended_hypothesis_implies_finite_ideal_selection : extended_hypothesis_structure → finite_ideal_selection := by
  intro _ N K _ 𝓘 T h
  classical
  have ex : ∀ J : Ideal (exponential_map_posdef N K), ∃ J', (∃ I ∈ 𝓘, equigeneric_ideals K I J) → J' ∈ 𝓘 ∧ equigeneric_ideals K J' J := fun J => by
    by_cases q : ∃ I ∈ 𝓘, equigeneric_ideals K I J
    · exact q.imp fun _ k _ => k
    · exact ⟨J, fun k => (q k).elim⟩
  choose c hc using ex
  refine ⟨T.image c, Finset.card_image_le, fun I m => ?_⟩
  obtain ⟨J, t, b⟩ := h I m
  obtain ⟨k, R₂, _, _, y, y', g, g'⟩ := hc J ⟨I, m, b⟩
  obtain ⟨R, _, _, x, x', f, f'⟩ := b
  obtain ⟨φ⟩ := B.basis_existence_decomposition.main_assembly f' g'
  rw [ideal_algebra_equivalence.ideal_map_algebra_map_id] at f g
  exact ⟨c J, Finset.mem_image_of_mem c t, k, R₂, _, _, _, y, ideal_algebra_equivalence.sigma_fst_is_type_fn φ f, g⟩

end ideal_saturation_main_theorems.G
