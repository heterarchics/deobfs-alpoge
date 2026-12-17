import Proofs.adjugate_height_bound_2

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound

open MvPolynomial Module

namespace coefficient_extraction_linear_map

def coeff_linear_map_main_development (F : Type) [Field F] (q D : ℕ) : MvPolynomial (Fin q) F →ₗ[F] (antidiagonal_finsupp q D → F) :=
  LinearMap.pi fun ν => lcoeff F ν.1

theorem mem_degree_set_implies_degree_eq {q D : ℕ} {ν : Fin q →₀ ℕ} (h : ν ∈ antidiagonal_finsupp q D) : ν.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finset.Nat.mem_antidiagonalTuple] at ht
  rw [Finsupp.degree_eq_sum]
  simpa using ht

theorem span_coeff_image_is_top {F : Type} [Field F] {q D : ℕ} {β : Type} (e : β → MvPolynomial (Fin q) F)
    (h_deformation : ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) :
    Submodule.span F (Set.range (coeff_linear_map_main_development F q D ∘ e)) = ⊤ := by
  rw [Set.range_comp, Submodule.span_image, eq_top_iff, ← (Pi.basisFun F (antidiagonal_finsupp q D)).span_eq,
    Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  refine ⟨monomial ν.1 1, h_deformation _ (isHomogeneous_monomial _ (mem_degree_set_implies_degree_eq ν.2)), ?_⟩
  ext ν'
  change (monomial ν.1 (1 : F)).coeff ν'.1 = Pi.basisFun F (antidiagonal_finsupp q D) ν ν'
  rw [coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
  split_ifs with complex_sign_to_zmod2 hsub hsub
  · rfl
  · exact absurd (Subtype.ext complex_sign_to_zmod2.symm) hsub
  · exact absurd (congrArg Subtype.val hsub).symm complex_sign_to_zmod2
  · rfl

end coefficient_extraction_linear_map

open coefficient_extraction_linear_map in
theorem nonsingular_coefficient_matrix_from_spanning : coefficient_extraction_linear_map := by
  intro F _ q D β e _ h_deformation
  obtain ⟨κ, a, -, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' F (coeff_linear_map_main_development F q D ∘ e)
  have htop : Submodule.span F (Set.range ((coeff_linear_map_main_development F q D ∘ e) ∘ a)) = ⊤ :=
    homogeneous_submodule_as_span.trans (span_coeff_image_is_top e h_deformation)
  let σ := (Pi.basisFun F (antidiagonal_finsupp q D)).indexEquiv (Basis.mk hli htop.ge)
  refine ⟨a ∘ σ, ?_⟩
  have hrows : LinearIndependent F (Matrix.of fun μ ν : antidiagonal_finsupp q D => (e ((a ∘ σ) μ)).coeff ν).row :=
    hli.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hrows
  exact hrows

end bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound
