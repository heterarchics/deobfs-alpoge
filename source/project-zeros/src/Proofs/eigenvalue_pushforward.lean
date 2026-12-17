module
public import Proofs.diophantine_approximation_estimates
import Proofs.residual_pairing_preservation
import Proofs.vojta_zmod_two_decomposition
import Proofs.kernel_equivariance_local
import Proofs.independent_family_props

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.eigenvalue_pushforward_identity_2

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {p : place_type_measure_minkowski_constructions L}

theorem eigenvalue_pushforward_identity (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C p) (v : C) :
    S.E.field_access S.E.Y ⊞₂ S.E.field_access (fun o => (S.E.def_height_bounds_and_constructions_4 v o, S.E.theta_automorphic_forms.T₀ o)) = w.field_map p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.theta_level_eq, ← S.Y_apply] at hB
  obtain ⟨hX, h_prob_bounds, h_indep_bound_11⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 S.E.theta_automorphic_forms.unit_interval_measure
  obtain ⟨valuation_subring_integral, -, indep_pair_bound_3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_prob_bounds
  have hE : uniform_random_variable (shifted_pair S.E.theta_automorphic_forms.X S.E.theta_automorphic_forms.T₀) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, valuation_subring_integral, h_indep_bound_11.mono (independent_family_measure.indep_self _) (independent_family_measure.indep_left _ _)⟩
  have h_indep_shifted_13 : Indep (shifted_pair S.E.theta_automorphic_forms.X S.E.theta_automorphic_forms.T₀) S.E.theta_automorphic_forms.T₁ := (Indep.associativity_x h_indep_bound_11 indep_pair_bound_3).1
  have h_winding_integral : Indep (shifted_pair S.E.theta_automorphic_forms.X S.E.theta_automorphic_forms.T₀) S.E.Y :=
    h_indep_shifted_13.mono (independent_family_measure.indep_self _) (S.E.theta_automorphic_forms.measurable_on_inr ())
  obtain ⟨-, h_approx_cond_14⟩ := Indep.rel_update hE h_winding_integral fun y =>
    Equiv.prodCongr (Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term 1) N (S.E.ul v * lift_vec_to_O (w.basis_poly_term 1) y))) (Equiv.refl witt_vector_root_data)
  have hind : Indep S.E.Y (shifted_pair (S.E.def_height_bounds_and_constructions_4 v) S.E.theta_automorphic_forms.T₀) := h_approx_cond_14.symm
  have h_lift_preserves_pair := (indep_pair_map_add_and_orthogonal (W := w.A.res p.1.P) hind).1
  have hc : kernel_quotient_path_construction (w.A.res p.1.P) (shifted_pair S.E.Y (shifted_pair (S.E.def_height_bounds_and_constructions_4 v) S.E.theta_automorphic_forms.T₀)) =
      kernel_quotient_path_construction (w.A.res p.1.P) fun o => (S.E.theta_automorphic_forms.X o, S.E.theta_automorphic_forms.T₀ o, S.E.Y o) := by
    apply W_eq_of_mutual_equiv
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [shifted_pair, lattice_search_data.def_height_bounds_and_constructions_4, main_construction_data_additive_combinatorics_sieve.elementary_row_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1, h2, h3]
    · intro o o' h
      simp only [shifted_pair, Prod.mk.injEq] at h
      obtain ⟨hY, maps_to_approx, hT⟩ := h
      simp only [lattice_search_data.def_height_bounds_and_constructions_4, main_construction_data_additive_combinatorics_sieve.elementary_row_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map, add_basis_repr_to_zmod, hY] at maps_to_approx
      simp only [add_left_inj] at maps_to_approx
      simp only [maps_to_approx, hT, hY]
  have hr : w.field_map p (S.B.top w.W) = kernel_quotient_path_construction (w.A.res p.1.P) fun o => (S.E.theta_automorphic_forms.X o, S.E.theta_automorphic_forms.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact projection_commutes_with_local_section w.tomasking_structure p hB.depends_on
  rw [hr, ← hc, h_lift_preserves_pair]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.eigenvalue_pushforward_identity_2
