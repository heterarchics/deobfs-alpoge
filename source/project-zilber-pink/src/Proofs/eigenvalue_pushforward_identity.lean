module
public import Proofs.diophantine_approximation_frame
import Proofs.residual_pairing_preservation
import Proofs.vojta_zmod_two_decomposition
import Proofs.kernel_equivariance_local
import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.eigenvalue_pushforward_identity_2

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}

theorem eigenvalue_pushforward_identity (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p) (v : C) :
    S.E.is_eisenstein_conjugate S.E.Y ⊞₂ S.E.is_eisenstein_conjugate (fun o => (S.E.def_height_bounds_and_constructions_4 v o, S.E.signed_divisors.T₀ o)) = w.field_map p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.theta_level_eq, ← S.Y_apply] at hB
  obtain ⟨hX, h_prob_bounds, h_indep_bound_5⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 S.E.signed_divisors.equiv_extension_preserves_injectivity
  obtain ⟨valuation_subring_integral, -, indep_pair_bound_3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_prob_bounds
  have hE : proper_analytic_action_data (pair_height_add S.E.signed_divisors.X S.E.signed_divisors.T₀) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, valuation_subring_integral, h_indep_bound_5.mono (independent_family_measure.Z_independent_of_itself _) (independent_family_measure.array_satisfies_property_with_shift _ _)⟩
  have h_indep_shifted_7 : Indep (pair_height_add S.E.signed_divisors.X S.E.signed_divisors.T₀) S.E.signed_divisors.T₁ := (Indep.shift_associativity h_indep_bound_5 indep_pair_bound_3).1
  have h_winding_integral : Indep (pair_height_add S.E.signed_divisors.X S.E.signed_divisors.T₀) S.E.Y :=
    h_indep_shifted_7.mono (independent_family_measure.Z_independent_of_itself _) (S.E.signed_divisors.measurable_on_inr ())
  obtain ⟨-, h_approx_cond_3⟩ := Indep.apply_equiv_x hE h_winding_integral fun y =>
    Equiv.prodCongr (Equiv.addRight (basis_repr_to_zmod (w.ext_galois_basis 1) N (S.E.ul v * inv_apply_2 (w.ext_galois_basis 1) y))) (Equiv.refl witt_vector_root_data)
  have hind : Indep S.E.Y (pair_height_add (S.E.def_height_bounds_and_constructions_4 v) S.E.signed_divisors.T₀) := h_approx_cond_3.symm
  have h_lift_preserves_pair := (indep_pair_map_add_and_orthogonal (W := w.A.res p.1.P) hind).1
  have hc : gamma_condition (w.A.res p.1.P) (pair_height_add S.E.Y (pair_height_add (S.E.def_height_bounds_and_constructions_4 v) S.E.signed_divisors.T₀)) =
      gamma_condition (w.A.res p.1.P) fun o => (S.E.signed_divisors.X o, S.E.signed_divisors.T₀ o, S.E.Y o) := by
    apply W_eq_of_mutual_equiv
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [pair_height_add, field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_4, main_construction_data_additive_combinatorics_sieve.elementary_row_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1, h2, h3]
    · intro o o' h
      simp only [pair_height_add, Prod.mk.injEq] at h
      obtain ⟨hY, maps_to_approx, hT⟩ := h
      simp only [field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_4, main_construction_data_additive_combinatorics_sieve.elementary_row_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map, add_basis_repr_to_zmod, hY] at maps_to_approx
      simp only [add_left_inj] at maps_to_approx
      simp only [maps_to_approx, hT, hY]
  have hr : w.field_map p (S.B.top w.W) = gamma_condition (w.A.res p.1.P) fun o => (S.E.signed_divisors.X o, S.E.signed_divisors.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact projection_commutes_with_local_section w.tomasking_structure p hB.unit_avoidance_subset
  rw [hr, ← hc, h_lift_preserves_pair]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.eigenvalue_pushforward_identity_2
