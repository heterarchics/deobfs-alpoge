module

public import Proofs.lattice_search_constructions
public import Proofs.lattice_pairing_reduction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds.partition_existence_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p}

theorem partition_existence (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S) :
    ∃ B : partition_block, B.Is (fun o => (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o, D.Y o)) ∧
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.residual_map (B.top w.W)) (S.residual_map (B.tag_negate w.W)) ∧
      ∀ v, D.field_access D.Y ⊞₂ D.field_access (fun o => (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o)) = S.residual_map (B.top w.W) := by
  classical
  have h_norm_le_t := D.theta_automorphic_forms.unit_interval_measure
  have hE : uniform_random_variable (shifted_pair (fun o => (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o)) D.theta_automorphic_forms.T₁) :=
    independent_family_measure.indep_equiv_map h_norm_le_t (Equiv.prodAssoc (vec_mod_q w.D N) witt_vector_root_data hp_decomp).symm
  obtain ⟨h_e_eq_zero, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have h_det_is_unit_2 : uniform_random_variable D.Y := D.theta_automorphic_forms.proper_action_2 (.inr ())
  have h_independence_3 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (fun o => (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o)) D.Y :=
    hind.mono (fun _ _ h => h) (D.theta_automorphic_forms.measurable_on_inr ())
  have hP : uniform_random_variable (shifted_pair (fun o => (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o)) D.Y) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_e_eq_zero, h_det_is_unit_2, h_independence_3⟩
  have hT : uniform_random_variable fun o => (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o, D.Y o) :=
    independent_family_measure.indep_equiv_map hP (Equiv.prodAssoc (vec_mod_q w.D N) witt_vector_root_data (vec_mod_q w.D (reindexed_Q (.inr ()))))
  obtain ⟨B, hB, -⟩ := uniform_random_variable.indep_implies_exists_basis hT (modular_update_probability.indep_trivial hT.1)
  refine ⟨B, hB, ?_, ?_⟩
  · simpa only [one_smul] using spectral_character_approximation.dense_embedding_data.scaled_top_bottom_pairing S B 1
  · intro v
    let e : vec_mod_q w.D (reindexed_Q (.inr ())) → (vec_mod_q w.D N × witt_vector_root_data) ≃ (vec_mod_q w.D N × witt_vector_root_data) := fun y =>
      (Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term 1) N (D.ul v * lift_vec_to_O (w.basis_poly_term 1) y))).prodCongr (Equiv.refl witt_vector_root_data)
    obtain ⟨deriv_u_eq_one, v_continuous_on⟩ := Indep.rel_update h_e_eq_zero h_independence_3 e
    have hV : (fun o => e (D.Y o) (D.theta_automorphic_forms.X o, D.theta_automorphic_forms.T₀ o)) = fun o => (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o) := by
      funext o
      simp [e, lattice_search_data.def_height_bounds_and_constructions_4, main_construction_data_additive_combinatorics_sieve.elementary_row_map, add_basis_repr_to_zmod]
    rw [hV] at deriv_u_eq_one v_continuous_on
    have h_intro_15 : uniform_random_variable (shifted_pair D.Y fun o => (D.def_height_bounds_and_constructions_4 v o, D.theta_automorphic_forms.T₀ o)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_det_is_unit_2, deriv_u_eq_one, v_continuous_on.symm⟩
    rw [← (spectral_character_approximation.dense_embedding_data.independent_pairing_decomposition S h_intro_15).1]
    show S.residual_map (kernel_quotient_path_construction w.tomasking_structure.W _) = S.residual_map (B.top w.W)
    rw [partition_block.Is.top hB]
    congr 1
    apply W_eq_of_mutual_equiv
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hX, h0, hY⟩ := h
      simp only [shifted_pair, Prod.mk.injEq]
      refine ⟨hY, ?_, h0⟩
      simp only [lattice_search_data.def_height_bounds_and_constructions_4, main_construction_data_additive_combinatorics_sieve.elementary_row_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map, add_basis_repr_to_zmod, hX, hY]
    · intro o o' h
      simp only [shifted_pair, Prod.mk.injEq] at h
      obtain ⟨hY, hX, h0⟩ := h
      refine Prod.ext ?_ (Prod.ext h0 hY)
      simp only [lattice_search_data.def_height_bounds_and_constructions_4, main_construction_data_additive_combinatorics_sieve.elementary_row_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map, add_basis_repr_to_zmod, hY] at hX
      exact (add_right_cancel hX : D.theta_automorphic_forms.X o = D.theta_automorphic_forms.X o')

end spectral_character_approximation.lattice_approximation_and_height_bounds.partition_existence_2
