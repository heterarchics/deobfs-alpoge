import Proofs.lie_algebra_weight_decomposition
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix almost_complex_lattice_automorphic.L LieModule LieAlgebra
section extended_scheme_height_properties
variable {n : ℕ} (L : structure_alt_jac n)
end extended_scheme_height_properties
section Decomp
variable {n : ℕ} (L : structure_alt_jac n)
variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Decomp
section Roots
open LieAlgebra.IsKilling
variable {n : ℕ} {L : structure_alt_jac n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Roots
section eigenvalue_decomposition_main_claim
open Polynomial
variable {n : ℕ}
end eigenvalue_decomposition_main_claim
section Delta
open Polynomial
variable {n : ℕ} (δ : sq_matrix n ℚ)
end Delta
section bound_predicate
variable {n : ℕ}
end bound_predicate
section Setup
open Polynomial
variable {n : ℕ} (L : structure_alt_jac n) (δ : sq_matrix n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))
variable {L δ 𝔱}
end Setup
section good_family_preservation
open Polynomial
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end good_family_preservation
section structure_block_decomposition
open Polynomial
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end structure_block_decomposition
section Pos
open Complex
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pos
section Pair
open almost_complex_lattice_automorphic
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pair
section analytic_inequality_bounds
open almost_complex_lattice_automorphic
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end analytic_inequality_bounds
section Maps
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Maps
section derivation_extension_lattice_reduction
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end derivation_extension_lattice_reduction
section section_name_32
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {δ : sq_matrix n ℚ} {N : ℕ} {A : sq_matrix n ℤ}
end section_name_32
section Res
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {δ : sq_matrix n ℚ} {N : ℕ} {A : sq_matrix n ℤ}
end Res
section term_ocnsvl
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {δ : sq_matrix n ℚ} {N : ℕ} {A : sq_matrix n ℤ}
end term_ocnsvl
section fast_growing_structure
open almost_complex_lattice_automorphic
variable {n : ℕ} {L : structure_alt_jac n} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end fast_growing_structure
section matrix_entrywise_bounded_analytic
open almost_complex_lattice_automorphic Polynomial
variable {n : ℕ} {L : structure_alt_jac n} {δ : sq_matrix n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end matrix_entrywise_bounded_analytic
section Main
open almost_complex_lattice_automorphic Polynomial
theorem instance_resolution [fast_growing_bounds_algebraic.T.Sc] [fast_growing_bounds_algebraic.T.has_bound_predicate data_bundle_almost_complex_lattice_automorphic] [h_structure] : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.existence_of_reduction := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, center_eq_comap, h_admissible_4⟩, ⟨hhom, ⟨N, cone_hypothesis, h_clearable_product⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (transpose_relation D.L ℚ).det ≠ 0 := M_nonsingular D.mem
  have h_det_ne_zero_6 : (transpose_relation D.L ℂ).det ≠ 0 := M_nonsingular D.mem
  obtain ⟨valuation_bound_submodule_2, differentiability_of_matrix_determinant, A, -, hA, -⟩ := h_clearable_product
  have hs : finite_generation_bound.good_tuple_structure_polynomial_representation_and_determinant_solvers D.L δ 𝔱 := ⟨hk, hhom.1, differentiability_of_matrix_determinant, h_admissible_4, center_eq_comap, hsep, hreg, hn⟩
  have hxp : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := finite_generation_bound.span_implies h_admissible_4 hadm.2.2
  have hu : ∀ l ∈ finite_generation_bound.closure_transfer_across_spans δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := finite_generation_bound.left_eigenvector_exists δ hl
    exact finite_generation_bound.dim_of_span_image hs x hxp hfix cons_le_sum_pairs boolean_component_weight
  have hy : finite_generation_bound.good_element_structure_graded_factorization_step D.L δ 𝔱 := ⟨hs, h_det_ne_zero_6, hu⟩
  obtain ⟨r, hr0, r_le_bound, h_obtain_3⟩ := finite_generation_bound.lift_zmod_equidistribution_approximation hA valuation_bound_submodule_2 hsep hn hu
  have total_coeff_degree : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ finite_generation_bound.closure_transfer_across_spans δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => finite_generation_bound.root_in_adjoin_of_minpoly μ h
  have hst : ∀ i, (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map star =
      finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ (finite_generation_bound.star_pair_index δ i)) := by
    intro i
    rw [show (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map star =
      (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, finite_generation_bound.primitive_matrix_map hs _ (finite_generation_bound.lam_mem_conj_roots i),
      finite_generation_bound.lam_star_pair_eq_star hy]
    rfl
  refine ⟨finite_generation_bound.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos valuation_bound_submodule_2 hr0, finite_generation_bound.monotone_sub hy D.mem⟩, fun i => ?_, ?_⟩, total_coeff_degree, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((finite_generation_bound.closure_transfer_across_spans δ).card * (finite_generation_bound.closure_transfer_across_spans δ).card) := by exact_mod_cast r_le_bound
    have hd : (finite_generation_bound.closure_transfer_across_spans δ).card ≤ D.n := by rw [finite_generation_bound.roots_card_eq_minpoly_degree δ hsep]; exact     total_coeff_degree
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((finite_generation_bound.closure_transfer_across_spans δ).card * (finite_generation_bound.closure_transfer_across_spans δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨finite_generation_bound.primitive_root_in_adjoin _, fun p j => ?_, fun p j => finite_generation_bound.matrix_entry_in_subfield _ hK (finite_generation_bound.lam_mem_conj_roots i) p j, fun j => finite_generation_bound.z_entry_in_subfield _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_norm_bound_23 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_norm_bound_23.mul (h_obtain_3 _ (finite_generation_bound.lam_mem_conj_roots i) p j)
    · have hσ : σ (finite_generation_bound.lam δ i) ∈ finite_generation_bound.zero_block_matrix δ := by
        refine Finset.mem_erase.2 ⟨fun h => finite_generation_bound.lam_ne_one i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact finite_generation_bound.ring_hom_preserves_conj_roots σ.toRingHom (finite_generation_bound.lam_mem_conj_roots i)
      obtain ⟨j, hj⟩ := finite_generation_bound.lam_surjective hσ
      refine ⟨j, ?_⟩
      show (finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ i)).map σ = finite_generation_bound.linear_map_lift (finite_generation_bound.col_dot_symm δ) (finite_generation_bound.closure_transfer_across_spans δ) (finite_generation_bound.lam δ j)
      rw [finite_generation_bound.primitive_matrix_map hs σ (finite_generation_bound.lam_mem_conj_roots i), ← hj]
  · intro c a ha hz
    exact finite_generation_bound.to_onnf_abbrev (finite_generation_bound.R hy) D.mem (fun i => finite_generation_bound.star_pair_involution hy i) hst _ (fun i p j => finite_generation_bound.matrix_entry_in_subfield _ hK (finite_generation_bound.lam_mem_conj_roots i) p j) c a ha hz
  · intro χ hχ
    rw [finite_generation_bound.minpoly_rootset_eq_conjugate_multiset, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (finite_generation_bound.N_times_eigenvalue_integral hA hχ)
end Main
end almost_complex_lattice_automorphic.weight_decomposition_proximity
