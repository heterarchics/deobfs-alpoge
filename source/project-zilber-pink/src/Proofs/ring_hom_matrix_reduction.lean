import Proofs.reduction_valuation_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace ring_hom_reduction_properties

section Over
variable {A₀ : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] (B : structure_tate_data A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem map_commutes_with_construction_ring_hom_reduction_properties (π : Pair F) (t : Matrix κ ι ℤ) : (matrix_map_int_to_ring (𝓞 F) t).map π.lift_zmod_equidistribution_approximation = matrix_map_int_to_ring (algebraic_closure_zmod π.1) t := by
  ext i j
  simp [matrix_map_int_to_ring]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem ring_hom_map_matrix_id (t : Matrix κ ι ℤ) : quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring (𝓞 F) t) = matrix_map_int_to_ring F t := by
  ext i j
  simp [matrix_map_int_to_ring, quotient_alg_hom_cyclotomic_quotient_ring_construction]

theorem red_map_le_of_sub_le (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (matrix_map_int_to_ring _ t) ≤ B.red π (S.map (matrix_map_int_to_ring F t)) := by
  simpa only [map_commutes_with_construction_ring_hom_reduction_properties, ring_hom_map_matrix_id] using B.tate_data_axiom π (matrix_map_int_to_ring (𝓞 F) t) S

theorem red_top_is_top_ring_hom_reduction_properties (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 le_top (by rw [B.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_top_formula, finite_strict_complete_distance.rank_top_formula, B.mass, (A₀.res π.1).mass])

omit [Fintype ι] [Fintype κ] in
private theorem ring_hom_map_of_single_entry (R : Type) [CommRing R] (f : κ → ι) : matrix_map_int_to_ring R (indicator_matrix_entropy_decomposition_determinant_3 ℤ f) = indicator_matrix_entropy_decomposition_determinant_3 R f :=
  indicator_matrix_map_ring_hom (Int.castRingHom R) f

omit [Fintype ι] [Fintype κ] in
private theorem ring_hom_map_of_single_entry_transpose (R : Type) [CommRing R] (f : κ → ι) :
    matrix_map_int_to_ring R (indicator_matrix_entropy_decomposition_determinant_3 ℤ f).transpose = (indicator_matrix_entropy_decomposition_determinant_3 R f).transpose := by
  rw [← ring_hom_map_of_single_entry R]
  rfl

private theorem diag_inf_eq_finset_inf {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (U : ι → M.Sub Unit) :
    matrix_step_filtration_foundations.singletons_iInf U = Finset.univ.inf fun j => (U j).preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

open matroid_structure_entropy_decomposition_determinant_4.Sub in
theorem red_commutes_with_supr (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (matrix_step_filtration_foundations.singletons_iInf U) = matrix_step_filtration_foundations.singletons_iInf fun j => B.red π (U j) := by
  classical
  rw [diag_inf_eq_finset_inf, diag_inf_eq_finset_inf]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_preimage_le_of_partition _ _ (sum_singleton_indicator_eq_one _ ι) fun j => ?_)
  · rw [← ring_hom_map_of_single_entry]
    exact map_le_comap_iff.1 ((red_map_le_of_sub_le B π (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (map_le_comap_iff.2 (ring_hom_map_of_single_entry F _ ▸ Finset.inf_le hj))))
  · rw [← ring_hom_map_of_single_entry_transpose]
    exact (red_map_le_of_sub_le B π (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (ring_hom_map_of_single_entry_transpose F _ ▸ map_const_le_inf_preimage U j))

theorem red_lam_commute {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (matrix_submodule_construction.lam z R) = matrix_submodule_construction.lam (fun v => B.field_map π (z v)) R := by
  rw [matrix_submodule_construction.lam, matrix_submodule_construction.lam, red_commutes_with_supr]
  rfl
end Over

variable (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k)

theorem top_bind_lam_satisfies_correspondence (e : ℕ) : A.B.sub_module_closure_inductive ((⊤ : A.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R)) :=
  matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top _) (by
    rw [matrix_submodule_construction.lam, diag_inf_eq_finset_inf]
    exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.finset_inf_mem _ fun i _ => ((E.fin i.1).2 _).comap _)

theorem degree_difference_equals_relation_real (π : A.e7_structure) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res π.1).M k) (h : E.matrix_family_local_compat π E') (e : ℕ) :
    finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R)).map
          (matrix_map_int_to_ring A.F (matrix_submodule_construction.matrix_injection (matrix_submodule_construction.co E.parameterized_level_map E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R))).map
          (matrix_map_int_to_ring _ (matrix_submodule_construction.matrix_injection (matrix_submodule_construction.co E.parameterized_level_map E.R e))))).toReal := by
  have hΓ := matrix_submodule_construction.decomposition_eval_eq_infimum E.tomatrix_step_function_data_structure E.cast E.one e
  have h_step_infimum_3 : E'.atom_collection e = (A.B.red π (matrix_submodule_construction.lam E.z E.R)).preimage_2 (matrix_map_int_to_ring _ (matrix_submodule_construction.co E.parameterized_level_map E.R e)) := by
    rw [matrix_submodule_construction.decomposition_eval_eq_infimum E' h.1 E.one, red_lam_commute, h.2.2, funext h.2.1]
  have g₁ := matrix_submodule_construction.rank_graph_full (matrix_map_int_to_ring A.F (matrix_submodule_construction.co E.parameterized_level_map E.R e)) (matrix_submodule_construction.lam E.z E.R)
  have g₂ := matrix_submodule_construction.rank_graph_full (matrix_map_int_to_ring (algebraic_closure_zmod π.1) (matrix_submodule_construction.co E.parameterized_level_map E.R e))
    (A.B.red π (matrix_submodule_construction.lam E.z E.R))
  unfold matrix_submodule_construction.section_agrees_on_neighborhood at g₁ g₂
  rw [← matrix_submodule_construction.map_commutes_with_adjugate] at g₁ g₂
  have below := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring A.F (matrix_submodule_construction.matrix_injection (matrix_submodule_construction.co E.parameterized_level_map E.R e)))
    ((⊤ : A.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R))
  have above := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring (algebraic_closure_zmod π.1) (matrix_submodule_construction.matrix_injection (matrix_submodule_construction.co E.parameterized_level_map E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).sum_submodule (A.B.red π (matrix_submodule_construction.lam E.z E.R)) := by
    rw [A.B.dual_map_preserves_submodule_join, red_top_is_top_ring_hom_reduction_properties]
  rw [finite_strict_complete_distance.rel_toReal_eq_rank_diff (red_map_le_of_sub_le A.B π _ _), A.B.preserves_lattice_configuration_box_element, hΓ, h_step_infimum_3, ← g₁, ← g₂]
  rw [A.B.preserves_lattice_configuration_box_element] at above
  rw [sum] at above
  rw [sum]
  linarith

end ring_hom_reduction_properties

open ring_hom_reduction_properties in
theorem main_valuation_sum_bound_result : ring_hom_reduction_properties := by
  intro A k E P s E' e h
  have reindex_valuation := fun τ (hτ : τ ∈ s) => degree_difference_equals_relation_real A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((reindex_valuation τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.image_map_matrix_compatibility P s (matrix_submodule_construction.matrix_injection (matrix_submodule_construction.co E.parameterized_level_map E.R e))
    ((⊤ : A.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R))
  rw [← structure_tate_data.local_relation_at_prime] at bound
  have fin : A.B.local_relation_at_prime P (matrix_submodule_construction.matrix_injection (matrix_submodule_construction.co E.parameterized_level_map E.R e))
      ((⊤ : A.M.Sub (Fin e)).sum_submodule (matrix_submodule_construction.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (matrix_submodule_construction.matrix_injection (matrix_submodule_construction.co E.parameterized_level_map E.R e)) _ (top_bind_lam_satisfies_correspondence A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => finite_strict_complete_distance.rel_C_L_finite _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl reindex_valuation, masking_structure.dim]
  exact real

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
