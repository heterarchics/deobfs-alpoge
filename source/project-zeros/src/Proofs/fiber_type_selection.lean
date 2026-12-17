module

public import Proofs.conditional_expectation_tail
public import Proofs.option_indexed_family
public import Proofs.filtration_error_terms
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.kernel_equivariance_local
public import Proofs.independent_family_props
public import Proofs.finset_sum_cone_lemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

abbrev fiber_type_construction (F : E.filtration_data_diophantine_approximation_main_10) : Fin F.S.r ⊕ Fin F.S.r → Type :=
  Sum.elim (fun j => vec_mod_q E.w.D (F.S.N j)) (fun _ => vec_mod_q E.w.D F.S.frame_determinant_bounded)

instance fiber_type_fintype_instance (F : E.filtration_data_diophantine_approximation_main_10) (α : Fin F.S.r ⊕ Fin F.S.r) : Fintype (fiber_type_construction F α) :=
  match α with
  | .inl j => inferInstanceAs (Fintype (vec_mod_q E.w.D (F.S.N j)))
  | .inr _ => inferInstanceAs (Fintype (vec_mod_q E.w.D F.S.frame_determinant_bounded))

def fiber_selection_map (F : E.filtration_data_diophantine_approximation_main_10) : ∀ α, product_finite_type → fiber_type_construction F α
  | .inl j => F.X.X' j
  | .inr i => fun ω => F.X.U ω i

theorem fiber_selection_satisfies_condition (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable fun ω α => fiber_selection_map F α ω := by
  have h3 := F.X.measurable_split_coordinates F.S.r le_rfl
  obtain ⟨hA, h_x_le_u, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h3
  obtain ⟨_, hU, _⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_x_le_u
  have h_bound_75 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.Indep.mono h_ae_linear (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)
  have h2 : uniform_random_variable (shifted_pair (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, hU, h_bound_75⟩
  have h := independent_family_measure.indep_equiv_map h2 (Equiv.sumPiEquivProdPi (fiber_type_construction F)).symm
  convert h using 1
  funext ω α
  cases α <;> rfl

theorem flat (hH : field_galois_approximation.uniform_nonempty_property L) : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    ∃ 𝒦 : Set E.w.W.M.F, convex_hull_like_set 𝒦 ∧ (∀ i < F.S.r, conditional_expectation_term F i ∈ 𝒦) ∧ F.sigma_weighted_sum ∈ 𝒦 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hU := fiber_selection_satisfies_condition F
  obtain ⟨weak_diff_bound, h_ae_linear⟩ := indep_pi_iff.1 hU
  have hL := h_ae_linear.1
  have hm' : 1 ≤ F.m' := F.m_ge_one.trans F.m_leq_D_n
  have hT : ∀ i : ℕ, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e i) := fun i =>
    option_indexed_families.energy_form_bound E ⟨hm', F.m_le_sc_n, F.m_le_z_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F i, F.good_sequence_properties⟩
  let x : Fin F.S.r ⊕ Fin F.S.r → E.w.W.M.F :=
    Sum.elim (fun j => kernel_quotient_path_construction E.w.W (F.X.X' j)) (fun i => E.ℛ.sieve_map_definition (F.e i) F.S.frame_determinant_bounded (fun ω => F.X.U ω i))
  have hx : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_coloring (fiber_selection_map F α) (x α) := by
    rintro (j | i)
    · exact ⟨loc_implies_of_construction (hL (Sum.inl j)), W_Z_satisfies_predicate (hL (Sum.inl j))⟩
    · exact ⟨E.ℛ.apply_satisfies (fun ω => F.X.U ω i) (hT i) F.good_sequence_properties (weak_diff_bound (Sum.inr i)),
        E.ℛ.fix (fun ω => F.X.U ω i) (hT i) F.good_sequence_properties (weak_diff_bound (Sum.inr i))⟩
  have : E.w.W.IsDense := Ext.is_dense_field_ext E.w.toExt
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := E.w.W) h_ae_linear hx
  refine ⟨𝒦, cone_indep_bounds, fun i hi => ?_, ?_⟩
  · unfold conditional_expectation_term
    rw [dif_pos hi]
    exact hmem (Sum.inr ⟨i, hi⟩)
  · unfold main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.sigma_weighted_sum
    exact cone_indep_bounds.finsum_mem_cone fun j _ => cone_indep_bounds.smul _ _ (hmem (Sum.inl j))

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction

end
