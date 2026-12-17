import Proofs.specialization_height_bounds_2
import Proofs.nat_power_inequalities
import Proofs.coefficient_lifting_bounds
set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B ideal_saturation_main_theorems.C Set Module

namespace ideal_saturation_main_theorems.L

theorem structure_gauge_implies_specialization_height_bound : structure_gauge_data → specialization_height_bound_specialization_height_bounds := by
  intro o
  obtain ⟨q, int_to_rat_coe, hq⟩ := o.chain_step_5
  have ad := fun {f g} a b => ((o.closure_under_arithmetic_2 f g).2 a b).1
  refine ⟨fun s => (s + 2) * (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) + q (s + 1) * s + (q (s + 1) + (s + 1 + 1)),
    ad (C.analytic_prop_bundle.morphism_composition_predicate_morphism_family_closure o.closure_under_arithmetic_2 int_to_rat_coe) (ad (int_to_rat_coe.comp Computable.succ) (Computable.succ.comp Computable.succ)), ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨fg_implies_finite_span, R₀, _, _, x₀, h_flat_case, -, holds_commutation_under_algebra_map, -⟩ ⟨e, -, χ, a, f, chi_zero_eq_y, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := C.analytic_prop_bundle.reduction_map_lift_addMonoidHom (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, root_adjoin_bound, chart_distance_bound⟩ := C.analytic_prop_bundle.hensel_lemma_uniqueness o.bounded_coeff_char hχ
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
  obtain ⟨t, t₁, t₂⟩ := C.analytic_prop_bundle.rational_point_extension (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) image_preserves_family.1.1 image_preserves_family.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((C.analytic_prop_bundle.vanishing_lifting o.toauxiliary_data_spectral_sl2_analytic height_fintype_bind_le.2.1 H).2 u)) (fun H m u z => (C.analytic_prop_bundle.vanishing_lifting o.toauxiliary_data_spectral_sl2_analytic height_fintype_bind_le.2.1 H).1 ((image_preserves_family.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  beta_reduce
  generalize (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) = E at pos dg ⊢
  have exponential_bound_k_bounded_field_degree_framework : E ≤ (s + 2) * E := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨L, R, inferInstance, reduction_map_nonvanishing_coefficient, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, image_preserves_family.2⟩, t₁,
    fun z => chi_zero_eq_y (by rw [z, map_zero]), t₂, root_adjoin_bound.trans ((poly_p.cons_bit r2 k).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun α => (C.analytic_prop_bundle.le_of_le_default (A := 0) (s := s + finrank ℚ K) (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (chart_distance_bound α))).trans
      (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans b))⟩
  · exact (finrank_mul_finrank ℚ K L).ge.trans ((poly_p.sigma_fst_U (poly_p.threshold_count _) (dg.trans (poly_p.cons_bit r2 E))).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact image_preserves_family.1.2 H m u
  · rw [zero_add]
    exact_mod_cast (poly_p.sigma_fst_U (poly_p.cons_bit r2 _) (poly_p.ad r2 (poly_p.cons_bit r2 s) (poly_p.threshold_count _))).trans (Nat.pow_le_pow_right (by omega) (by omega))

end ideal_saturation_main_theorems.L
