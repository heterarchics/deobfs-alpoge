import Proofs.abelian_variety_nullstellensatz

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial valuation_height_bounds_3.derivation_height_main

namespace implies_opaque_from_opaque

variable {K : setup_hypotheses_bundle} {A : proper_integral_group_scheme K}

theorem map_ne_zero_2 {m : ℕ} (c : A.chart_data_matrix_quadratic_forms m) : m ≠ 0 := by
  rintro rfl
  let x : Spec (.of hypothesis_bundle_discriminant_height_main) := ⟨⊥, Ideal.isPrime_bot⟩
  have h : (1 : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)).left.base x ∈ (⊤ : A.X.left.Opens) := trivial
  rw [← c.cover] at h
  obtain ⟨j, -⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  exact j.elim0

theorem existence_of_polynomial_model (model_bounded_2 : power_annihilation) (presentation : property_jacobian_ideal) {r : ℕ} (c : A.chart_data_matrix_quadratic_forms (r + 1)) :
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data)
      (f : Additive (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) ≃+ G.pointed_stalk_hom hypothesis_bundle_discriminant_height_main), abelian_function_data ρ ∧ ω.basis_decomposition_data ∧
      ω.ring_like_structure_on_relation ∧ (∀ b, ω.Λ b = ∅) ∧ ∀ P x, (f (.ofMul P)).compatibility_condition_extension_data_boundedness x ↔ c.unit_ratio_condition P x := by
  obtain ⟨n, ρ, T, e, hρ, local_deriv_bound, he⟩ := model_bounded_2 K A r c
  obtain ⟨ω, G, span, closed, hΛ, hG⟩ := presentation K r (Fin n) ρ hρ T local_deriv_bound
  obtain ⟨e', coroot_commutes_with_other_e⟩ := hG hypothesis_bundle_discriminant_height_main
  exact ⟨n, ρ, ω, G, e.trans e', hρ, span, closed, hΛ, fun P x => (coroot_commutes_with_other_e _ x).trans (he P x)⟩

variable {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : gluing_data_structure_derivation_height_main ρ} {G : ω.group_structure_data}

theorem membership_iff_range_subset {c : A.chart_data_matrix_quadratic_forms (r + 1)} {f : Additive (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) ≃+ G.pointed_stalk_hom hypothesis_bundle_discriminant_height_main}
    (hf : ∀ P x, (f (.ofMul P)).compatibility_condition_extension_data_boundedness x ↔ c.unit_ratio_condition P x) {X : Set A.X.left} {n' : ℕ}
    {σ : Fin n' → MvPolynomial (Fin (r + 1)) K}
    (hσ : ∀ P y, c.unit_ratio_condition P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0))
    (P : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) : (f (.ofMul P)).is_pull_family σ ↔ Set.range P.left ⊆ X :=
  (hσ P _ ((hf P _).1 ⟨(f (.ofMul P)).1.rep_nonzero, (f (.ofMul P)).1.mk_rep⟩)).symm

theorem omega_vanishing (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.restricted_log_height_good_points_derivations z = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro h
  obtain ⟨o, ho⟩ := Finite.exists_max fun j => v.valuation F (z j)
  obtain ⟨j, hj⟩ := h o (hΛ o)
  exact absurd (ho j) (not_le.2 hj)

def preimage_indices {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N) : Subgroup M :=
  Subgroup.toAddSubgroup.symm (H.comap f.toAddMonoidHom)

theorem mem_preimage_iff_x {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N)
    (b : M) : b ∈ preimage_indices f H ↔ f (.ofMul b) ∈ H :=
  Iff.rfl

end implies_opaque_from_opaque

open implies_opaque_from_opaque in
theorem main_module_result : implies_opaque_from_opaque := by
  intro model_bounded_2 cut presentation off_cosets_with_iff_root K _ A m c X hX
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (map_ne_zero_2 c)
  obtain ⟨n', σ, h_total_coeff_4, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := existence_of_polynomial_model model_bounded_2 presentation c
  obtain ⟨A₀, B₀, h⟩ := off_cosets_with_iff_root K r (Fin n) (Fin n') ρ hρ ω G span closed σ h_total_coeff_4
  refine ⟨B₀, fun F _ exp_upper_bound P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion exp_upper_bound).toRingHom.toAlgebra
  haveI : IsScalarTower K F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F hypothesis_bundle_discriminant_height_main z (f (.ofMul P)) ((hf P _).2 hz) ((membership_iff_range_subset hf hσ P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimage_indices f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimage_iff_x, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← membership_iff_range_subset hf hσ, ofMul_mul, map_add]
      exact hb _ ((mem_preimage_iff_x f H b).1 hb')
  · exact .inr (by simpa [omega_vanishing hΛ] using hz')

end abelian_variety_computability
