module
public import Proofs.homogeneous_system_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial Module

variable {K : Type} [Field K] {q N : ℕ}

private theorem degree_map_injective : Function.Injective (bounded_composition_main_development.to_finsupp (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  simpa [bounded_composition_main_development.to_finsupp] using DFunLike.congr_fun h i

private theorem degree_map_equals_N (μ : bounded_composition_main_development q N) : μ.to_finsupp.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [bounded_composition_main_development.to_finsupp] using μ.2

private def coeff_linear_map_main_development : MvPolynomial (Fin q) K →ₗ[K] (bounded_composition_main_development q N → K) :=
  LinearMap.pi fun μ => lcoeff K μ.to_finsupp

private theorem coeff_linear_map_apply (g : MvPolynomial (Fin q) K) (μ : bounded_composition_main_development q N) :
    coeff_linear_map_main_development g μ = g.coeff μ.to_finsupp := rfl

private theorem zmodq_module_extension (c : bounded_composition_main_development q N → K) :
    ∃ g : MvPolynomial (Fin q) K, g.IsHomogeneous N ∧ coeff_linear_map_main_development g = c := by
  classical
  refine ⟨∑ μ, monomial μ.to_finsupp (c μ), ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun μ _ => isHomogeneous_monomial _ (degree_map_equals_N μ)
  · funext ν
    simp only [coeff_linear_map_apply, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      rw [ite_eq_right_iff]
      exact fun h => absurd (degree_map_injective h) hμ
    · simp

private theorem span_of_coefficients_is_top {β : Type} (e : β → MvPolynomial (Fin q) K)
    (he : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) :
    Submodule.span K (Set.range fun b => coeff_linear_map_main_development (N := N) (e b)) = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨g, hg, rfl⟩ := zmodq_module_extension c
  have := Submodule.mem_map_of_mem (f := coeff_linear_map_main_development (N := N)) (he g hg)
  rwa [Submodule.map_span, ← Set.range_comp] at this

theorem homogeneous_spanning_set_has_nonsingular_submatrix_main_development_2 : homogeneous_spanning_set_has_nonsingular_submatrix_main_development_3 := by
  intro K _ q N β e _ he
  classical
  obtain ⟨s, hs, h_deformation, hli⟩ := exists_linearIndependent K (Set.range fun b => coeff_linear_map_main_development (N := N) (e b))
  have : Finite s := hli.finite
  let _ := Fintype.ofFinite s
  have hcard : Fintype.card (bounded_composition_main_development q N) = Fintype.card s := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, h_deformation, span_of_coefficients_is_top e he, finrank_top, Module.finrank_fintype_fun_eq_card] at h
    exact h
  let σ := Fintype.equivOfCardEq hcard
  choose if_then_pick generic_point_eq using fun k => hs (σ k).2
  refine ⟨if_then_pick, ?_⟩
  have hcols : LinearIndependent K (mv_polynomial_coefficient_matrix (e ∘ if_then_pick)).col := by
    have hcol : (mv_polynomial_coefficient_matrix (e ∘ if_then_pick)).col = Subtype.val ∘ σ := by
      funext k μ
      rw [Function.comp_apply, ← generic_point_eq k]
      rfl
    rw [hcol]
    exact hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
