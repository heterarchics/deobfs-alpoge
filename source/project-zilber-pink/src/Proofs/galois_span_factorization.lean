import Proofs.uniform_growth_lower_bound
import Proofs.inverse_branch_analyticity
import Proofs.continuity_lie_algebra_maps
import Proofs.symplectic_bilinear_bounds
import Proofs.conjugate_transpose_identities
import Proofs.adjugate_matrix_idempotent
import Proofs.arc_relation_property
import Proofs.lie_algebra_ad_stability
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
open NormedSpace (exp)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g g' : sq_matrix D.n ℝ} {y : vec_2 D.n ℝ}

theorem galois_span : N.spectral_data_statement := N.conjugate_transpose_eigenvalue.jet_universe_contains_special_set arc_relation_property_instance eventual_algebraicity_holds
theorem map_ofReal_mul_local_invertibility_and_analytic_estimates (g g' : sq_matrix D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem map_ofReal_inverse (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← map_ofReal_mul_local_invertibility_and_analytic_estimates, e]; exact Matrix.map_one _ ofReal_zero ofReal_one
theorem map_ofReal_preserves (a : is_good_transform D g) : is_good_transform D (g.map ofReal) := by
  refine ⟨isUnit_det_of_right_inverse (map_ofReal_inverse (mul_nonsing_inv g a.1)), fun x => ?_⟩
  have h1 : ∀ v, g.map ofReal * ad D.L ℂ (unit_conjugate v) = ad D.L ℂ (g.map ofReal *ᵥ unit_conjugate v) * g.map ofReal := fun v => by
    rw [← mat_vec_mul_commutes_real_embedding, ad_complex_lifts_real, ad_complex_lifts_real, ← map_ofReal_mul_local_invertibility_and_analytic_estimates, ← map_ofReal_mul_local_invertibility_and_analytic_estimates, a.2]
  rw [show x = unit_conjugate (fun i => (x i).re) + I • unit_conjugate fun i => (x i).im from funext fun i => by simp [unit_conjugate, mul_comm I]]
  simp only [mulVec_add, mulVec_smul, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]
theorem map_ofReal_preserves_action (a : uniformly_expressible_family D g) (hy : y ∈ D.X) : is_fixed_point_condition D (g.map ofReal) y (g *ᵥ y) :=
  ⟨a.2 y hy, by rw [mat_vec_mul_commutes_real_embedding, sub_self, mulVec_zero]⟩
theorem positive_component_mul (h : uniformly_expressible_family D g) (h' : uniformly_expressible_family D g') : uniformly_expressible_family D (g * g') :=
  ⟨N.matrix_regularity_and_sqrt.unit_product h.1 h'.1, fun y hy => mulVec_mulVec y g g' ▸ h.2 _ (h'.2 y hy)⟩
theorem exists_inverse_pair_acting_on_y0 (hy : y ∈ D.X) : ∃ g g', uniformly_expressible_family D g ∧ uniformly_expressible_family D g' ∧ g * g' = 1 ∧ g *ᵥ D.y₀ = y := by
  obtain ⟨Y, -, -, e⟩ := (lie_algebra_property_instance _ D.L _ D.mem).2.2.2.2.2.1 y hy
  exact ⟨_, _, exp_ad_preserves_data_structure D Y, exp_ad_preserves_data_structure D (-Y), by rw [ad_negation_simultaneous_diagonalization_lie]; exact exp_delta_mul_exp_neg_delta _, e.symm⟩
theorem congruence_element_maps_to_group {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) : uniformly_expressible_family D (gl_int_to_matrix_R ℝ γ) :=
  ⟨⟨isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv γ).1, ad_int_equivariance h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩
theorem inverse_gamma_preserves_property {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) : uniformly_expressible_family D (gl_int_to_matrix_R ℝ γ⁻¹) :=
  inv_eq_right_inv (gl_int_to_matrix_R_inv (R := ℝ) γ).1 ▸ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_preserves_condition_galois_analytic_approximation (congruence_element_maps_to_group h)
theorem e2_conjugation_identity {G G' : sq_matrix D.n ℂ} (a : is_good_transform D G) (e : G * G' = 1) (Z : vec_2 D.n ℂ) : D.e2 (G *ᵥ Z) = G * (D.e2 Z * G') := by
  have e' := mul_eq_one_comm.1 e
  rw [data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.e2, parabolic_automorphism_structure.ad_linear_expansion a.2 e]
  simp only [sq, mul_add, add_mul, one_mul, e, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc G' G, e', one_mul]
theorem matrix_vector_entry_bound {n : ℕ} {M : sq_matrix n ℝ} {K : ℝ} (h : ∀ i j, |M i j| ≤ K) (v : vec_2 n ℝ) (i : Fin n) : |(M *ᵥ v) i| ≤ n * (K * ‖v‖) := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => |M i k * v k|) (K * ‖v‖) fun k _ => by
    rw [abs_mul]
    exact mul_le_mul (h i k) (norm_le_pi_norm v k) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Finset.abs_sum_le_sum_abs (fun k => M i k * v k) Finset.univ).trans this
theorem H_invariance_under_gamma {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {M : ℕ} (hb : D.Base M θ 𝒯) (hy : y ∈ D.X)
    {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : H.product_norm_ratio_sum D θ 𝒯 (multiplicative_action_instance γ y) = H.product_norm_ratio_sum D θ 𝒯 y := by
  obtain ⟨s, s0, e⟩ := (hb.sep y hy _ (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition h) hy)).2 ⟨γ, h, rfl⟩
  simp only [H.product_norm_ratio_sum, e, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

end almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
