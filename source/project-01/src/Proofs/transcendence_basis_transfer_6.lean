import Proofs.transcendence_witness
import Proofs.ring_hom_evaluation_commute
import Proofs.alg_dependence_transcendence

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.countable_field_embeddings
open MvPolynomial IntermediateField Set
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J (wronskian_2x2)
open derivation_frame_existence.primcodable_structure (scaled_val_at_bound local_solution_data_group_action_analytic_solution)

theorem transcendence_basis_transfer_under_embedding (coeffs_union_of_finset : transcendence_main_conjectures.range_and_degree_bound_property_transcendence_main_conjectures) (irreducibility_preservation_instance : transcendence_main_conjectures.irreducibility_preservation_and_prime_ideals) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) : transcendence_main_conjectures.transcendence_basis_transfer_transcendence_main_conjectures := by
  intro k K _ _ cl _ _ φ ι _ y s r η n m f top tb pb
  obtain ⟨a, η', q, χ, A, B, i, v, ha, hq, hη, tower_height_base_2, combined_param, tower_height_base, join_adjoin_refinement, z, q0, field_extension_valuation_closure, rho_image_in_ball, adjusted_quadratic_form, root_of_mapped_polynomial, e⟩ := pb
  obtain ⟨c1, c2⟩ := coeffs_union_of_finset k K φ ι y
  choose a₀ a_prime_decomposition using fun l => c1 n _ (ha l)
  choose q₀ eq using fun o => c1 n _ (hq o).1
  obtain rfl : a = φ ∘ algebraMap k K ∘ a₀ := funext fun l => (a_prime_decomposition l).symm
  obtain rfl : q = φ.comp (algebraMap k K) ∘ q₀ := funext fun o => (eq o).symm
  have pointwise_eq_of_set_family : ∀ {τ : Type} (w : τ → K), Sum.elim (φ ∘ algebraMap k K ∘ a₀) (φ ∘ w) = φ ∘ Sum.elim (algebraMap k K ∘ a₀) w := fun w => funext fun o => by
    cases o <;> rfl
  have sum_is_type_fn : ∀ {τ : Type} (w : τ → K) o, Sum.elim (algebraMap k K ∘ a₀) w o ∈ adjoin k (range w) := fun w =>
    Sum.rec (fun l => (adjoin k (range w)).algebraMap_mem (a₀ l)) fun j => subset_adjoin k _ (mem_range_self j)
  rw [pointwise_eq_of_set_family] at hq
  choose h_complexity_nn eη using fun o => derivation_frame_existence.primcodable_structure.ring_hom_commutes.surjective_onto_L φ (hq o).2
  obtain rfl : η' = φ ∘ h_complexity_nn := funext fun o => (eη o).symm
  obtain ⟨χ, -, rfl⟩ := (c2 _).1 n χ tower_height_base_2
  obtain ⟨A, -, rfl⟩ := (c2 _).1 n A combined_param
  obtain ⟨B, -, rfl⟩ := (c2 _).1 n B tower_height_base
  rw [pointwise_eq_of_set_family] at hη
  have top' : adjoin k (range h_complexity_nn) = ⊤ := top_le_iff.1 (top ▸ adjoin_le_iff.2 (range_subset_iff.2 fun o => ratio_in_adjoin_field ((derivation_frame_existence.primcodable_structure.ring_hom_commutes.isomorphic_extension_criterion φ).1 (hη o)) _ (sum_is_type_fn h_complexity_nn)))
  have norm_of_matrix_mul_vec : ∀ j, ∃ w, local_solution_data_group_action_analytic_solution n (Sum.elim (algebraMap k K ∘ a₀) (h_complexity_nn ∘ some)) (η (.inr j)) w ∧ ∀ c, v c j = φ (w (.inr c)) := fun j => by
    obtain ⟨v', h⟩ := root_of_mapped_polynomial j
    replace h : local_solution_data_group_action_analytic_solution n (φ ∘ Sum.elim (algebraMap k K ∘ a₀) (h_complexity_nn ∘ some)) (φ (η (.inr j))) (Sum.elim v' (v · j)) := pointwise_eq_of_set_family (h_complexity_nn ∘ some) ▸ h
    choose w hw using derivation_frame_existence.primcodable_structure.ring_hom_commutes.implies_surjectivity φ h
    rw [← funext hw] at h
    exact ⟨w, (derivation_frame_existence.primcodable_structure.ring_hom_commutes.exists_root_extending_independent_tuple φ).1 h, fun c => (hw (.inr c)).symm⟩
  choose w scaled_matrix_entry hw using norm_of_matrix_mul_vec
  have h_teichmuller_rep : IsTranscendenceBasis k (h_complexity_nn ∘ some) := transcendence_basis_from_adjoin tb fun j => algebraic_dependence_implies_algebraic_countable_field_embeddings (scaled_matrix_entry j) _ (sum_is_type_fn _)
  obtain ⟨D, G_composition, -⟩ := (main_result_6_2 k K (show (⊤ : IntermediateField k K).FG from top ▸ fg_adjoin_of_finite (finite_range η)) (Fin r) _ h_teichmuller_rep).1
  have moment_generating_function : (Matrix.of v).det = φ (wronskian_2x2 D (η ∘ .inr)) := by
    rw [wronskian_2x2, RingHom.map_det]
    congr 1
    ext c j
    refine (hw j c).trans (congrArg φ (derivation_on_dependent_element (scaled_matrix_entry j) (D c) (.inr c) (Sum.rec (fun l => ?_) fun b => ?_)))
    · exact ((D c).map_algebraMap (a₀ l)).trans (if_neg Sum.inr_ne_inl).symm
    · exact (G_composition.dual c b).trans (if_congr Sum.inr_injective.eq_iff.symm rfl rfl)
  rw [pderiv_map, algebra_map_preserves_evaluation] at field_extension_valuation_closure
  rw [algebra_map_preserves_evaluation] at q0 rho_image_in_ball
  rw [eval_comp_ring_hom] at z
  rw [eval_comp_ring_hom, eval_comp_ring_hom, moment_generating_function, Function.comp_apply, ← map_pow, ← map_mul, ← map_mul, ← map_mul] at e
  let _ : Algebra k ℂ := (φ.comp (algebraMap k K)).toAlgebra
  exact ⟨h_complexity_nn, q₀, χ, A, B, i, D, top', G_composition, ((irreducibility_preservation_instance k ℂ _).1 cl χ).1 join_adjoin_refinement, (map_eq_zero φ).1 z, (map_eq_zero _).1 q0, (map_ne_zero _).1 field_extension_valuation_closure, (map_ne_zero _).1 rho_image_in_ball,
    (map_eq_zero (φ.comp (algebraMap k K))).1 adjusted_quadratic_form, φ.injective e⟩
end transcendence_main_conjectures.countable_field_embeddings
