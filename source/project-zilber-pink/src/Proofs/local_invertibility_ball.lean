import Proofs.galois_span_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem p_adic_norm_bound (a : D.cone_data_approximation_admissibility) {t : Fin a.m → ℝ} (t0 : ∀ j, 0 ≤ t j) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) {g g' : sq_matrix D.n ℝ} (submonoid_element_is_nonsingular : uniformly_expressible_family D g)
    (ra' : uniformly_expressible_family D g') (e : g' * g = 1) (ht : D.structure_morphism_data (a.cone_vector fun j => I * t j) x (g *ᵥ D.y₀)) (j : Fin a.m) :
    ∀ ζ ∈ ball (0 : ℂ) (t j), ∃ p, is_fixed_point_condition D (D.e2 (ζ • unit_conjugate (g' *ᵥ fun i => (a.N j i : ℝ)))) D.y₀ p := fun ζ hζ => by
  have property_N := eventual_algebraicity_holds
  obtain ⟨p, hp⟩ := a.pos (Pi.single j ζ + fun j => I * t j) (fun k => by
    rcases eq_or_ne k j with rfl | n
    · have := (abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
      rw [Pi.add_apply, Pi.single_eq_same, add_im, I_mul_im, ofReal_re]
      linarith [neg_abs_le ζ.im]
    · rw [Pi.add_apply, Pi.single_eq_of_ne n, zero_add, I_mul_im, ofReal_re]
      exact t0 k) x hx
  have hp1 : is_fixed_point_condition D (D.e2 (a.cone_vector (Pi.single j ζ)) * D.e2 (a.cone_vector fun j => I * t j)) x p := by
    rw [← (property_N D).2.1]; exact hp
  have hp2 := (hom_composition_action property_N hx (e2_is_unit property_N a _) ht (e2_is_unit property_N a _)).2 hp1
  have hp3 := (hom_composition_action property_N zero_mem_V (map_ofReal_preserves submonoid_element_is_nonsingular.1) (map_ofReal_preserves_action submonoid_element_is_nonsingular zero_mem_V) (e2_is_unit property_N a _)).1 hp2
  have nonneg_eight_m0 := (hom_composition_action property_N zero_mem_V (N.matrix_regularity_and_sqrt.unit_product (e2_is_unit property_N a _) (map_ofReal_preserves submonoid_element_is_nonsingular.1)) hp3 (map_ofReal_preserves ra'.1)).1 (map_ofReal_preserves_action ra' hp3.1)
  have integer_matrix_one : a.cone_vector (Pi.single j ζ) = ζ • unit_conjugate fun i => (a.N j i : ℝ) := by
    rw [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    exact congrArg _ (funext fun i => (ofReal_intCast _).symm)
  refine ⟨g' *ᵥ p, ?_⟩
  rw [mat_vec_mul_commutes_real_embedding, ← mulVec_smul, ← integer_matrix_one, e2_conjugation_identity (map_ofReal_preserves ra'.1) (map_ofReal_inverse e)]
  exact nonneg_eight_m0

end almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
