module
public import Proofs.minor_divisibility_lifting

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  {π : framed_variety_data F B} {𝒟 : base_changed_data_type F B T}

private theorem mem_submodule_iff_range_of_map (hT : base_change_condition_prop F B T) (h_lambda_decay : π.canonical_base_change_spec 𝒟) {m : ℕ}
    (hm : F.order ≤ m) (z : T ⊗[B] normalized_weyl_element B F.coord) :
    z ∈ 𝒟.degree_submodule m ↔ z ∈ LinearMap.range (base_change_linear_map F B T m) := by
  obtain ⟨-, -, -, eventually_near_zero, degree_bound_eq_2, -⟩ := h_lambda_decay
  change (∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.adjoin_subalgebra c) ↔ _
  simp only [eventually_near_zero, degree_bound_eq_2]
  exact (hT.2.2.2.2 m hm).2 z

private def linear_equiv_submodule_of_map (hT : base_change_condition_prop F B T) (h_lambda_decay : π.canonical_base_change_spec 𝒟) {m : ℕ}
    (hm : F.order ≤ m) : T ⊗[B] span_power B F.coord m ≃ₗ[T] 𝒟.degree_submodule m :=
  (LinearEquiv.ofInjective _ (hT.2.2.2.2 m hm).1).trans
    (LinearEquiv.ofEq _ _ (SetLike.ext fun z => (mem_submodule_iff_range_of_map hT h_lambda_decay hm z).symm))

private theorem prod_beta_mem_submodule (hT : base_change_condition_prop F B T) (h_lambda_decay : π.canonical_base_change_spec 𝒟)
    (β : Fin F.order → F.base_type) :
    ∏ i, (base_change_pole_unit F B T (β i) : T ⊗[B] normalized_weyl_element B F.coord) ∈ 𝒟.degree_submodule F.order := by
  refine (mem_submodule_iff_range_of_map hT h_lambda_decay le_rfl _).2
    ⟨1 ⊗ₜ ⟨finsupp_single_sum F.coord β, finsupp_single_sum_in_chart_scheme_span _ _ _⟩, ?_⟩
  rw [LinearMap.baseChange_tmul]
  simp only [base_change_pole_unit, tensor_right_unit, Units.coe_map, ← map_prod]
  congr 1
  ext
  simp [graded_component_map_valuation_ring_division_transfer, finsupp_single_sum, ratio_is_unit, Finset.prod_div_distrib]

variable (π 𝒟) in
private def cod_restrict_scaled_sum (E : Fin g → F.base_type_2) (j : Fin g) :
    𝒟.triple_from_pair →ₗ[T] 𝒟.degree_submodule (F.order + 2) :=
  LinearMap.codRestrict _ ((↑(π.h_minor_is_unit.map (algebraMap B T)).unit⁻¹ : T) •
    ∑ i, algebraMap B T (π.iterate_residue E j i) • (LinearMap.proj i ∘ₗ 𝒟.triple_from_pair.subtype)) fun ω => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (ω.2 i (Set.mem_univ i)))

theorem existence_of_measure_on_discriminant : existence_of_measure := by
  intro R K _ _ _ g F B T _ _ _ _ _ π 𝒟 hT h_lambda_decay
  let e := linear_equiv_submodule_of_map hT h_lambda_decay (Nat.le_add_right F.order 2)
  refine ⟨⟨fun β => ⟨_, prod_beta_mem_submodule hT h_lambda_decay β⟩, fun q =>
    linear_map_tensor_base_change B T (π.form q.2.2) ∘ₗ e.symm.toLinearMap ∘ₗ cod_restrict_scaled_sum π 𝒟 q.1 q.2.1⟩,
    fun β => rfl, fun E j l ω t ht => ?_⟩
  change linear_map_tensor_base_change B T (π.form l) (e.symm (cod_restrict_scaled_sum π 𝒟 E j ω)) = _
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  ext
  change _ = base_change_linear_map F B T _ t
  simp only [cod_restrict_scaled_sum, LinearMap.codRestrict_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  rw [← ht, smul_smul, IsUnit.val_inv_mul, one_smul]

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
