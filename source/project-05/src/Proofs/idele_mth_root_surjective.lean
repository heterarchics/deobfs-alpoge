import Proofs.poly_root_number_field
import Proofs.monomial_localization_covering

namespace abelian_variety_computability.torque_structure.root_existence_number_field

open CategoryTheory AlgebraicGeometry MonObj valuation_height_bounds_4.derivation_height_main proper_integral_group_scheme over_category_monomial

theorem surjective_map_on_group {K : intermediate_field_Q_abelian_variety_classification} (G : torque_structure K) :
    Function.Surjective (over_monomial_proj G integral_log_derivative) := by
  intro P
  obtain ⟨s, hs, h⟩ := ring_hom_factorization_derivation_valuation_restriction_tools_dup P
  obtain ⟨f, bilinear_form_sub_left, hf⟩ : ∃ f ∈ s, f ≠ 0 := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    rw [Ideal.span_eq_bot.2 kernel_nonzero] at hs
    exact bot_ne_top hs
  obtain ⟨Q, hQ⟩ := h f bilinear_form_sub_left
  have hle : Submonoid.powers f ≤ IsUnit.submonoid integral_log_derivative :=
    (Submonoid.powers_le (P := IsUnit.submonoid integral_log_derivative)).2 (IsUnit.mk0 f hf)
  let e : integral_log_derivative ≃ₐ[integral_log_derivative] Localization.Away f := IsLocalization.atUnits _ _ hle
  let g : Localization.Away f →ₐ[K] integral_log_derivative := (e.symm : Localization.Away f →ₐ[integral_log_derivative] integral_log_derivative).restrictScalars K
  have hg : g.comp (IsScalarTower.toAlgHom K integral_log_derivative (Localization.Away f)) = AlgHom.id K integral_log_derivative := by
    ext x
    change e.symm (algebraMap integral_log_derivative (Localization.Away f) x) = x
    exact e.symm.commutes x
  refine ⟨algebra_hom_induces_spec_map g ≫ Q, ?_⟩
  change (algebra_hom_induces_spec_map g ≫ Q) ≫ G.proj.hom.hom = P
  have fiber_product_construction := spec_map_comp_arithmetic_geometry_torsors_and_heights (IsScalarTower.toAlgHom K integral_log_derivative (Localization.Away f)) g
  rw [hg, spec_map_id_eq_id] at fiber_product_construction
  rw [Category.assoc, hQ, ← Category.assoc]
  exact (congrArg (· ≫ P) fiber_product_construction).symm.trans (Category.id_comp P)

theorem exists_mth_root_in_units {t m : ℕ} (hm : m ≠ 0) (u : Fin t → integral_log_derivativeˣ) : ∃ v, v ^ m = u := by
  have key (a : integral_log_derivativeˣ) : ∃ b : integral_log_derivativeˣ, b ^ m = a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : integral_log_derivative) (Nat.pos_of_ne_zero hm)
    have norm_nonneg_z : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm] at hz
      exact a.ne_zero hz.symm
    exact ⟨Units.mk0 z norm_nonneg_z, Units.ext (by simpa using hz)⟩
  choose b hb using key
  exact ⟨fun j => b (u j), funext fun j => by simpa using hb (u j)⟩

theorem exists_mth_root_in_idele_group (finite_level_property_holds : finite_level_property) (model_bounded_2 : power_annihilation) (presentation : elimination_data_jacobi_presentation)
    (main_result_97 : closed_set_homogeneous_vanishing) (divisibility_closure_existence : divisibility_closure_condition) (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (G : torque_structure K)
    (m : ℕ) (hm : m ≠ 0) (P : G.pointed_stalk_hom) : ∃ Q, Q ^ m = P := by
  obtain ⟨x, hx⟩ := existence_of_mth_root_in_number_field finite_level_property_holds model_bounded_2 presentation main_result_97 divisibility_closure_existence K G.base m hm
    (over_monomial_proj G integral_log_derivative P)
  obtain ⟨P₀, rfl⟩ := surjective_map_on_group G x
  obtain ⟨u, hu⟩ := (G.exact (algebraMap K integral_log_derivative) (P * (P₀ ^ m)⁻¹)).1 (by
    change over_monomial_proj G integral_log_derivative (P * (P₀ ^ m)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, hx, mul_inv_cancel])
  obtain ⟨v, rfl⟩ := exists_mth_root_in_units hm u
  refine ⟨P₀ * G.normalized_weyl_element _ v, ?_⟩
  rw [mul_pow, ← map_pow, hu, mul_comm, inv_mul_cancel_right]

end abelian_variety_computability.torque_structure.root_existence_number_field
