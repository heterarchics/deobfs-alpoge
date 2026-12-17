import Proofs.valuation_covering_conditions
import Proofs.valuation_comap_transfer_2

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_comap_integrality.W
open MvPolynomial IntermediateField Set Module derivation_approximation_framework
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem opaque_combinatorial_main_implication (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (main_result_59 : transcendence_main_conjectures.parametric_zariski_from_algebra) (main_assembly_complexity_bound : transcendence_main_conjectures.W.complex_base_case) : transcendence_main_conjectures.W.bounded_degree_valuation_property := by
  obtain ⟨c, cc, h⟩ := main_assembly_complexity_bound
  refine ⟨c, fun s => transcendence_main_conjectures.W.bounded_by_m.mono (cc s), fun s k _ _ scale_integer_matrix K _ _ ge n hn z D l u n0 f top ⟨P, P0, pivot_condition, transcendence_degree_inequalities⟩ ⟨le_E_j, u0, unit_determinant_in_group, atom_2⟩ _ => ?_⟩
  have := char_zero_extension dual_algebraic_closure_Q k
  have : Countable dual_algebraic_closure_Q := countable_field_embeddings.countable_algebraic_extension ℚ dual_algebraic_closure_Q
  have : Countable k := by
    obtain ⟨T, hT⟩ := id scale_integer_matrix
    have := countable_field_embeddings.adjoin_countable_set_is_countable (F := dual_algebraic_closure_Q) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := dual_algebraic_closure_Q) (E := k)).surjective.countable
  obtain ⟨e⟩ := countable_field_embeddings.pair_shift k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 k K f.fg ℂ
  have top' := adjoin_composition_surjective_valuation_comap_integrality j fr.1 top
  obtain ⟨D', f', -⟩ := (lifted_char_poly_eval ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (dvr_transcendence_basis_embedding.basis_2 fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => divisibility_power_monotone (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (dvr_transcendence_basis_embedding.swap_sum_components j f.tb f.dual f'.dual) z a
  refine h s L (to_function.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans pivot_condition, ?_⟩ ⟨le_E_j, (map_ne_zero j).2 u0, fun O d => ?_, fun b index_three => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [transcendence_degree_inequalities, map_zero])
  · exact (up (-1) l u (fun O d => (unit_determinant_in_group O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [valuation_ring_derivation_main_theorem k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (restrict_total_degree_finrank_bound j _ (main_result_assembly_valuation_subring_algebra_extension_invariance k K f.fg (Fin n) _ D f _).1).trans (atom_2 b index_three)
  · obtain ⟨g, degree_bound_s, hg⟩ := main_result_59 k K f.fg (Fin n) _ D f scale_integer_matrix l le_E_j ((Submodule.ne_bot_iff _).2 ⟨u, pred_intersection_iff.2 fun O d => (unit_determinant_in_group O d).mono (inv_le_one_of_one_le₀ (height_one_le_derivation_approximation_framework _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 degree_bound_s, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (height_monotone_in_family (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end transcendence_main_conjectures.valuation_comap_integrality.W
