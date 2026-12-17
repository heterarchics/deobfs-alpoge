import Proofs.gauge_data_framework
import Proofs.coefficient_lifting_bounds
set_option autoImplicit false

noncomputable section
namespace ideal_saturation_main_theorems.C
open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B Set Module

theorem gauge_data_implies_height_bound : structure_gauge_data → height_bound_from_form_property := by
  intro o
  obtain ⟨q, int_to_rat_coe, hq⟩ := o.chain_step_5
  refine ⟨_, analytic_prop_bundle.morphism_composition_predicate_morphism_family_closure o.closure_under_arithmetic_2 int_to_rat_coe, ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨fg_implies_finite_span, R₀, _, _, x₀, h_flat_case, -, holds_commutation_under_algebra_map, -⟩ ⟨e, -, χ, a, f, chi_zero_eq_y, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := analytic_prop_bundle.reduction_map_lift_addMonoidHom (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, root_adjoin_bound, chart_distance_bound⟩ := analytic_prop_bundle.hensel_lemma_uniqueness o.bounded_coeff_char hχ
  have reduction_map_nonvanishing_coefficient := NumberField.of_module_finite K L
  obtain ⟨⟨R, _, _, j, li⟩, up⟩ := (o.valuation_divisibility_axioms N d K R₀ J G x₀ fg_implies_finite_span.1 h_flat_case).2.2.2 L (algebraMap K L)
  obtain ⟨image_preserves_family, -⟩ := up R j holds_commutation_under_algebra_map li
  obtain ⟨g₁, -, -, g₂⟩ := (o.gen N K J G).2.2.2 L (algebraMap K L)
  have height_fintype_bind_le := g₂ n d 0 0 fg_implies_finite_span
  have mm : ∀ (M : ℕ) (P : exponential_map_posdef M K), map (algebraMap K ℂ) P = map (algebraMap L ℂ) (map (algebraMap K L) P) := fun M P => by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  have local_pairing_log : span_2 (algebraMap K ℂ) G = span_2 (algebraMap L ℂ) (span_2 (algebraMap K L) G) := funext fun i => mm N (G i)
  have ev : ∀ (M : ℕ) (P : exponential_map_posdef M L) (u : Fin M → ℂ), eval u (map (algebraMap L ℂ) P) = aeval u P := fun M P u => eval_map _ u P
  rw [local_pairing_log] at h h'
  rw [mm] at h
  simp only [ev] at h h'
  have on : is_pull_family (gen (span_2 (algebraMap K L) G)) (algebraMap L R) (j ∘ x₀) := (o.valuation_divisibility_axioms N d L R J _ _ height_fintype_bind_le.1 image_preserves_family).1.1
  obtain ⟨t, t₁, t₂⟩ := analytic_prop_bundle.rational_point_extension (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) image_preserves_family.1.1 image_preserves_family.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((analytic_prop_bundle.vanishing_lifting o.toauxiliary_data_spectral_sl2_analytic height_fintype_bind_le.2.1 H).2 u)) (fun H m u z => (analytic_prop_bundle.vanishing_lifting o.toauxiliary_data_spectral_sl2_analytic height_fintype_bind_le.2.1 H).1 ((image_preserves_family.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  refine ⟨L, R, inferInstance, reduction_map_nonvanishing_coefficient, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, image_preserves_family.2⟩, t₁, fun z => chi_zero_eq_y (by rw [z, map_zero]), t₂,
    (root_adjoin_bound.trans ((by omega : k ≤ s + 2).trans (Nat.le_mul_of_pos_right _ pos))).trans (Nat.le_add_right _ _),
    fun α => analytic_prop_bundle.le_of_le_default (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (chart_distance_bound α))⟩
  · exact ((finrank_mul_finrank ℚ K L).ge.trans (Nat.mul_le_mul (by omega) dg)).trans (Nat.le_add_right _ _)
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact image_preserves_family.1.2 H m u
end ideal_saturation_main_theorems.C
