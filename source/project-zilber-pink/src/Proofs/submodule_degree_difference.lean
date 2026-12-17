module
public import Proofs.vojta_integral_functional
public import Proofs.trunc_matrix_coeff_bound
public import Proofs.matrix_submodule_rank_2
public import Proofs.submodule_reduction
public import Proofs.index_sum_distributivity
public import Proofs.submodule_relation_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace submodule_degree_difference_bounds

theorem map_ring_hom_submodule_degree_difference_bounds {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι R) :
    (matrix_submodule_construction.matrix_injection t).map f = matrix_submodule_construction.matrix_injection (t.map f) := by
  ext i j
  rcases j with j | j
  · simp [matrix_submodule_construction.matrix_injection]
  · by_cases hij : i = j <;> simp [matrix_submodule_construction.matrix_injection, Matrix.one_apply, hij]

theorem sub_module_identity {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι K) (Λ : M.Sub κ) :
    finite_strict_complete_distance.theta_log_map (Λ.preimage_2 t) = finite_strict_complete_distance.theta_log_map ((⊤ : M.Sub ι).sum_submodule Λ) -
      finite_strict_complete_distance.theta_log_map (((⊤ : M.Sub ι).sum_submodule Λ).map (matrix_submodule_construction.matrix_injection t)) := by
  have h1 := finite_strict_complete_distance.rank_map_decomposition (matrix_submodule_construction.matrix_injection t) ((⊤ : M.Sub ι).sum_submodule Λ)
  have h2 := matrix_submodule_construction.rank_graph_full t Λ
  unfold matrix_submodule_construction.section_agrees_on_neighborhood at h2
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem degree_difference_bound (p : transcendental_witness L) {k : ℕ} (E : h.matrix_family_structure k) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k) (hE : E.matrix_family_local_compat p E')
    (e : ℕ) (hfin : (h.fromBlocks_2 p).delta_i (matrix_submodule_construction.matrix_injection (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e))
      ((⊤ : h.W.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R)) ≠ ∞) :
    finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e) ≤
      ((h.fromBlocks_2 p).delta_i (matrix_submodule_construction.matrix_injection (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e))
        ((⊤ : h.W.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R))).toReal := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.atom_collection e = (matrix_submodule_construction.lam E.z E.R).preimage_2 ((block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e).map (algebraMap (𝓞 L) L)) :=
    evaluation_via_mapped_construction (algebraMap (𝓞 L) L) E.tomatrix_step_function_data_structure E.parameterized_level_map E.cast E.one e
  have h2 : E'.atom_collection e = (matrix_submodule_construction.lam E'.z E'.R).preimage_2 ((block_matrix_construction_field_valuation_galois E.parameterized_level_map E'.R e).map p.1.ι) :=
    evaluation_via_mapped_construction p.1.ι E' E.parameterized_level_map hg E.one e
  have hΛ : matrix_submodule_construction.lam E'.z E.R = (h.res p).red (matrix_submodule_construction.lam E.z E.R) := by
    unfold matrix_submodule_construction.lam
    rw [reduction_data_field_valuation_galois.red_commutes_with_supr]
    congr 1
    funext i
    rw [hz]
    simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  rw [hR] at h2
  rw [hΛ] at h2
  set t := block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e
  set Λ := matrix_submodule_construction.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).sum_submodule Λ
  have hS : (⊤ : (h.A.res p.1.P).M.Sub (Fin e)).sum_submodule ((h.res p).red Λ) = (h.res p).red S := by
    rw [(h.res p).dual_map_preserves_submodule_join, reduction_data_field_valuation_galois.red_top_is_top_scaled_section_coefficient_bounds_3]
  have is_unit_preserved_under_ring_map : ((h.res p).red S).map ((matrix_submodule_construction.matrix_injection t).map p.1.ι) ≤
      (h.res p).red (S.map ((matrix_submodule_construction.matrix_injection t).map (algebraMap (𝓞 L) L))) :=
    (h.res p).image_map_matrix_compatibility _ S
  have hrel : (h.A.res p.1.P).M.rel ((h.res p).red (S.map ((matrix_submodule_construction.matrix_injection t).map (algebraMap (𝓞 L) L))))
      (((h.res p).red S).map ((matrix_submodule_construction.matrix_injection t).map p.1.ι)) ≤ (h.fromBlocks_2 p).delta_i (matrix_submodule_construction.matrix_injection t) S :=
    (h.res p).matrix_sub_property_2 _ S
  have a1 := sub_module_identity (t.map p.1.ι) ((h.res p).red Λ)
  have a2 := sub_module_identity (t.map (algebraMap (𝓞 L) L)) Λ
  rw [hS, ← map_ring_hom_submodule_degree_difference_bounds] at a1
  rw [← map_ring_hom_submodule_degree_difference_bounds] at a2
  have a3 := (h.res p).preserves_lattice_configuration_box_element S
  have a_le_t_minus_invR_times_J_with_Q := (h.res p).preserves_lattice_configuration_box_element (S.map ((matrix_submodule_construction.matrix_injection t).map (algebraMap (𝓞 L) L)))
  have ackermann_bound_by_A := finite_strict_complete_distance.rel_toReal_eq_rank_diff is_unit_preserved_under_ring_map
  have iterate_ack_four_le_ack_six := ENNReal.toReal_mono hfin hrel
  rw [h1, h2]
  linarith

theorem sum_degree_differences_bound (P : Nat.Primes) {k : ℕ} (E : h.matrix_family_structure k) (h_analytic_on_ball_2 : h.W.sub_module_closure_inductive (matrix_submodule_construction.lam E.z E.R))
    (s : Finset (transcendental_witness L)) (hs : ∀ p ∈ s, p.1.P = P) (e : ℕ) (g : transcendental_witness L → ℝ)
    (hg : ∀ p ∈ s, ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k, E.matrix_family_local_compat p E' ∧
      g p = finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)) :
    ∑ p ∈ s, g p ≤
      h.A.local_relative_measure P (matrix_submodule_construction.matrix_injection (at_4 h.ω (block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e)))
        (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule ⊤ (h.e (matrix_submodule_construction.branch_cover_hypotheses_bundle E.R) (matrix_submodule_construction.lam E.z E.R))) := by
  set t := block_matrix_construction_field_valuation_galois E.parameterized_level_map E.R e
  set Λ := matrix_submodule_construction.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).sum_submodule Λ
  have hW : h.A.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule (⊤ : h.A.M.Sub (Fin e × h.D)) (h.e (matrix_submodule_construction.branch_cover_hypotheses_bundle E.R) Λ)) :=
    matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type matroid_structure_entropy_decomposition_determinant_3.top_submodule_is_good (h.free_implies_ext_free _ h_analytic_on_ball_2)
  have hfin : h.A.local_relation_at_prime P (matrix_submodule_construction.matrix_injection (at_4 h.ω t))
      (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule ⊤ (h.e (matrix_submodule_construction.branch_cover_hypotheses_bundle E.R) Λ)) ≠ ∞ :=
    matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite P (h.deg.summable _ _ hW)
  have hA : h.A.local_relation_at_prime P (at_4 h.ω (matrix_submodule_construction.matrix_injection t)) (h.e _ S) =
      h.A.local_relation_at_prime P (matrix_submodule_construction.matrix_injection (at_4 h.ω t)) (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule ⊤ (h.e (matrix_submodule_construction.branch_cover_hypotheses_bundle E.R) Λ)) := by
    rw [index_distributivity_and_basis_change.e_top_sum_distributivity h.toExt Λ, index_distributivity_and_basis_change.basis_matrix_submatrix_compat]
    exact matroid_structure_entropy_decomposition_determinant_3.measure_submatrix_equiv_invariant P (Equiv.sumProdDistrib (Fin e) (matrix_submodule_construction.branch_cover_hypotheses_bundle E.R) h.D).symm
      (Equiv.refl _) _ _
  have hsum := h.quadratic_form_expansion_commutator_idempotent_and_matrix_bounds P s hs (matrix_submodule_construction.matrix_injection t) S
  rw [hA] at hsum
  have kernel_nonzero : ∀ p ∈ s, (h.fromBlocks_2 p).delta_i (matrix_submodule_construction.matrix_injection t) S ≠ ∞ := fun p hp =>
    ne_top_of_le_ne_top hfin ((Finset.single_le_sum (fun _ _ => zero_le) hp).trans hsum)
  rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, ((h.fromBlocks_2 p).delta_i (matrix_submodule_construction.matrix_injection t) S).toReal := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨E', h_k_exists_3, hgp⟩ := hg p hp
        rw [hgp]
        exact degree_difference_bound h p E E' h_k_exists_3 e (kernel_nonzero p hp)
    _ = (∑ p ∈ s, (h.fromBlocks_2 p).delta_i (matrix_submodule_construction.matrix_injection t) S).toReal := (ENNReal.toReal_sum kernel_nonzero).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hsum

end submodule_degree_difference_bounds

end additive_combinatorics_sieve.Field
