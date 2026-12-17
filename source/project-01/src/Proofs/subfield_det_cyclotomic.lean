module
public import Proofs.derivation_subfield_lift
public import Proofs.approximation_lift_bounds
public import Proofs.simultaneous_vanishing_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}

private def subalgebra_from_subfield_preimage (g M : ℕ) : Subalgebra ℚ (localized_ring_gaussian_theta_transformations g) where
  carrier := {F | algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F ∈ subfield_closure_from_range g M}
  mul_mem' {a b} ha hb := by
    change algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (a * b) ∈ subfield_closure_from_range g M
    rw [map_mul]
    exact mul_mem ha hb
  add_mem' {a b} ha hb := by
    change algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (a + b) ∈ subfield_closure_from_range g M
    rw [map_add]
    exact add_mem ha hb
  algebraMap_mem' q := by
    change algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (algebraMap ℚ (localized_ring_gaussian_theta_transformations g) q) ∈ subfield_closure_from_range g M
    rw [← IsScalarTower.algebraMap_apply, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q

private theorem det_in_subfield_simultaneous_vanishing_lift {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (L : Subfield K)
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ L) : A.det ∈ L := by
  set B : Matrix n n L := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have h : A = L.subtype.mapMatrix B := by
    ext i j
    rfl
  rw [h, ← RingHom.map_det]
  exact B.det.2

theorem cyclotomic_subalgebra_image_subset_closure_subfield (h : valid_params_simultaneous_vanishing_lift g M) :
    (cyclotomic_subalgebra_image g M : Set (fraction_ring_of_integral_domain g)) ⊆ subfield_closure_from_range g M := by
  obtain ⟨-, -, -, -, pred_trace, -, -, delta_bound_hypothesis, -⟩ := h
  obtain ⟨⟨f₀, hf₀⟩, -⟩ := exists_nonzero_frame_large_M delta_bound_hypothesis
  obtain ⟨D, -, h_eval_in_a_3, hchain⟩ := existence_of_dual_derivations_simultaneous_vanishing_lift pred_trace hf₀
  have hgen : ∀ o : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)), algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
      (o.elim (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M))
        (Sum.elim (theta_series_with_characteristic M) (Sum.elim (frame_polynomial_gaussian_theta_transformations M) (frame_determinant_element M)))) ∈ subfield_closure_from_range g M :=
    fun o => Subfield.subset_closure ⟨o, rfl⟩
  have hle : generated_subalgebra_closure g M ≤ subalgebra_from_subfield_preimage g M := by
    refine sInf_le ⟨hgen none, fun c => hgen (some (.inl c)), fun E => hgen (some (.inr (.inr E))), ?_⟩
    intro F hF f i
    set F' : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g := Function.update (fun s => theta_series_with_characteristic M (f s)) i F
    have hF' : ∀ s, algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (F' s) ∈ subfield_closure_from_range g M := by
      intro s
      by_cases hs : s = i
      · subst hs
        simp only [F', Function.update_self]
        exact hF
      · simpa [F', Function.update_of_ne hs] using hgen (some (.inl (f s)))
    show algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (residue_integral_transform F') ∈ subfield_closure_from_range g M
    rw [← derivation_matrix_determinant_identity_gaussian_theta_transformations]
    have h_matrix_def : (Matrix.of fun a j : extended_domain_as_option g =>
        scaled_partial_derivative_gaussian_theta_transformations a (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (F' j))) =
        (Matrix.of fun a k : extended_domain_as_option g => scaled_partial_derivative_gaussian_theta_transformations a (embed_into_ring_of_integers M (f₀ k))) *
          Matrix.of fun k j : extended_domain_as_option g => D k (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (F' j)) := by
      ext a j
      rw [Matrix.of_apply, hchain a _ (hF' j), Matrix.mul_apply]
      rfl
    rw [h_matrix_def, Matrix.det_mul]
    refine mul_mem ?_ (det_in_subfield_simultaneous_vanishing_lift _ _ fun k j => h_eval_in_a_3 k _ (hF' j))
    rw [show (Matrix.of fun a k : extended_domain_as_option g => scaled_partial_derivative_gaussian_theta_transformations a (embed_into_ring_of_integers M (f₀ k))) =
      Matrix.of fun a k => scaled_partial_derivative_gaussian_theta_transformations a (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (theta_series_with_characteristic M (f₀ k))) from rfl,
      derivation_matrix_determinant_identity_gaussian_theta_transformations]
    exact hgen (some (.inr (.inl f₀)))
  rintro _ ⟨F, hF, rfl⟩
  exact hle hF

theorem subfield_membership_holds : subfield_membership := by
  intro g M h x hx
  have hK : cyclotomic_subfield_closure g M ≤ subfield_closure_from_range g M :=
    Subfield.closure_le.mpr (cyclotomic_subalgebra_image_subset_closure_subfield h)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : subfield_closure_from_range g M ≤
      (Subfield.closure (Set.range fun o => global_target_map g M (.inl o))).comap (fraction_ring_lift_to_target g) := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    change fraction_ring_lift_to_target g (algebra_map_option_sum g M o) ∈ Subfield.closure (Set.range fun o => global_target_map g M (.inl o))
    rw [option_sum_eval_inl]
    exact Subfield.subset_closure ⟨o, rfl⟩
  exact map_commutes_homogeneous_component_linear_forms_and_integrality_conditions (hK hx)

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
