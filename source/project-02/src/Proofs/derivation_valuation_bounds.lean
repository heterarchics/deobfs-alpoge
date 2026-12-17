import Proofs.valuation_approximation_hierarchy
import Proofs.curve_integral_extension
import Proofs.derivation_valuation_bounds_3

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module IntermediateField CategoryTheory AlgebraicGeometry WithZero
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data ultraproduct_valuation_hierarchy valuation_subring_transfer

namespace derivation_valuation_bounds_3

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [transcendence_cone_data K L]

theorem log2_le_level (d : Derivation K L L) (P : place_type_measure_minkowski_constructions K L) (v : L) : P.1 (d v / v) ≤ P.1 (d P.u / P.u) := by
  by_cases v0 : v = 0
  · simp [v0]
  obtain ⟨u1, -, u0⟩ := P.valuation_uniformizer_properties
  obtain ⟨w, n, hw, rfl⟩ : ∃ (w : L) (n : ℤ), P.1 w = 1 ∧ v = w * P.u ^ n := by
    refine ⟨v / P.u ^ P.to_fin_conversion v, P.to_fin_conversion v, ?_, (div_mul_cancel₀ _ (zpow_ne_zero _ u0)).symm⟩
    rw [map_div₀, map_zpow₀, u1, P.v_factors_through_W v0, ← exp_zsmul]
    simp
  have kronecker_delta_index : w ≠ 0 := left_ne_zero_of_mul v0
  have e : d (w * P.u ^ n) / (w * P.u ^ n) = algebraMap K L n * (d P.u / P.u) + d w / w := by
    rw [d.leibniz, d.leibniz_zpow, zpow_sub_one₀ u0]
    simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
    field_simp
  rw [e]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul]
    exact mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree P _)
  · rw [map_div₀, hw, div_one, map_div₀, le_div_iff₀ ((P.1.pos_iff).2 u0)]
    exact (mul_le_of_le_one_right' (valuation_unit_strictly_less_than_one P).le).trans (derivation_val_bound_by_generator d P hw.le)

theorem sequence_selector_def {d : Derivation K L L} (hd : d ≠ 0) (P : place_type_measure_minkowski_constructions K L) {κ a : L} (drop_first_var_aeval : κ / a ≠ 0)
    (m : a ∈ P.1.valuationSubring)
    (h₁ : ∀ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) ≤ P.1.valuationSubring.valuation κ)
    (h₂ : ∃ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) = P.1.valuationSubring.valuation κ) :
    (∀ v, P.1 v ≤ 1 → P.1 (d v) ≤ P.1 (κ / a)) ∧ (P.1 a < 1 → ∀ v, P.1 (d v / v) ≤ P.1 (κ / a)) ∧
      (¬ P.1 a < 1 → ∀ τ, P.to_fin_conversion τ = 1 → P.1 (d τ) = P.1 (κ / a)) := by
  have q := P.1.isEquiv_valuation_valuationSubring
  obtain ⟨f, hf, e⟩ := h₂
  have eval2_hom_from_base : P.1 κ = P.1 (d P.u) :=
    le_antisymm (((q _ _).2 e.ge).trans (derivation_val_bound_by_generator d P hf)) ((q _ _).2 (h₁ _ (valuation_unit_strictly_less_than_one P).le))
  have pa : 0 < P.1 a := (P.1.pos_iff).2 (div_ne_zero_iff.1 drop_first_var_aeval).2
  have m' : P.1 a ≤ 1 := m
  rw [map_div₀, eval2_hom_from_base]
  refine ⟨fun v frame_derivative_formula => ?_, fun c v => (log2_le_level d P v).trans ?_, fun c τ hτ => ?_⟩
  · rw [le_div_iff₀ pa]
    exact (mul_le_of_le_one_right' m').trans (derivation_val_bound_by_generator d P frame_derivative_formula)
  · rw [map_div₀]
    refine div_le_div_of_nonneg_left zero_le pa ?_
    rw [P.valuation_uniformizer_properties.1, P.v_factors_through_W (div_ne_zero_iff.1 drop_first_var_aeval).2, exp_le_exp, neg_le_neg_iff]
    exact (P.valuation_of_over_prime_positive (div_ne_zero_iff.1 drop_first_var_aeval).2).2 c
  · rw [m'.antisymm (not_lt.1 c), div_one, (derivation_of_unit_nonzero_val hd P hτ).2]

end

theorem split {F E : Type} (K : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field K]
    [IsAlgClosed K] [Algebra F K] [Algebra.IsAlgebraic F K] {P : Pair F} {m : ℕ} (σ : P.matrix_split_data E m) :
    Nonempty (P.matrix_split_data K m) := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have : IsScalarTower F E K := .of_algebraMap_eq fun a => (ψ.commutes a).symm
  have : Algebra.IsAlgebraic E K := .tower_top (K := F) E
  obtain ⟨C, p, -, e, hp, -, -, -, he, -⟩ := exists_admissible_extension (E' := K) σ.C
  exact ⟨pullback_configuration_along_morphism σ e hp he⟩

end derivation_valuation_bounds_3
open derivation_valuation_bounds_3

theorem implies_valuation_approximation_hierarchy_3 (h : prop_level_12_extending_prop_level_11) : valuation_approximation_hierarchy.number_field_setup := by
  intro Φ m F K _ _ _ _ _ _ P w hw
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hm, ⟨τ⟩⟩ : m = P.frame_degree ∧ Nonempty (P.matrix_split_data K m) := by
    obtain ⟨E, _, _, _, σ, -⟩ := hw
    exact ⟨(pair_swap_equiv F P E).1 m σ, split K σ⟩
  obtain ⟨C, p, x, y, hp, hx, inj, hy⟩ := τ
  have : transcendence_cone_data K C.field := ⟨(pole_instance.valuation_local_props K C).1⟩
  obtain ⟨t, i, hi, morphism_evaluation_at_points, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.good_config_one_point_action Φ m F K P w C p x hw hp hx
  obtain ⟨d, hd⟩ := height_monotonicity_and_roots.hahn_derivative_as_derivation C
  have off : x.sequence_term ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  have on : ∀ j, (y j).sequence_term ∈ p ⁻¹' P.Δ := fun j => hy.ge ⟨j, rfl⟩
  obtain ⟨S, hq, hS⟩ := h.derivation_bound_4 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (morphism_evaluation_at_points ▸ e))
  obtain ⟨π, πi, hπ⟩ := exists_valuation_strict_on_ideal C
  obtain ⟨ι, h1, h2, h3⟩ := main_construction.field_morphism_lift F K P.C C p hp
  obtain ⟨r₁, r₂⟩ := h.derivation_coefficient_conditions Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (hπ x) ha hb
  have q := fun Q : place_type_measure_minkowski_constructions K C.field => Q.1.isEquiv_valuation_valuationSubring
  refine ⟨C.field, inferInstance, inferInstance, inferInstance, ι, π x, fun j => π (y j), d, S, E, inferInstance,
    inferInstance, σ, a, b, ⟨h1, h2, ?_, hm, ⟨?_, πi.comp inj⟩, fun f => ?_, fun f hf j => ?_⟩,
    hq ▸ (implies_conclusion_h_statement pole_instance _ K ⟨C, t, i, hi⟩).1.2.1, ⟨fun Q v frame_derivative_formula => ?_, fun j v => ?_⟩, fun τ hτ => ?_,
    r₁, r₂, rfl⟩
  · rw [v_rank_eq_g h.closure (feasible_set_def K C).2.2.1, ((pole_instance.base_change_compatibility_condition_holds F K P.C).2 C p hp).1]
  · rintro ⟨j, e⟩
    exact off (πi e ▸ on j)
  · rw [← hx, ← (h3 _ f).1, ← hπ]
    exact Iff.rfl
  · exact (q _).lt_one_iff_lt_one.2 (((main_construction.chi_norm_sq_vanishes K C _ _ (hπ (y j))).1 _).1 ((h3 _ f).2.2 (hf _ (on j))))
  · obtain ⟨-, e, he⟩ := pole_instance.valuation_local_props K C
    obtain ⟨z, hz⟩ := e.surjective ⟨Q.1.valuationSubring, valuation_unit_bound_valuation_derivation_degree Q⟩
    obtain ⟨κ, α, m₁, s, h₁, h₂, -⟩ := hS z Q.1.valuationSubring (by rw [← (he z).1, hz])
    exact (h.val_subring_equiv K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((sequence_selector_def hd Q s.1 m₁ h₁ h₂).1 v frame_derivative_formula))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ (y j))
    exact (h.val_subring_equiv K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((sequence_selector_def hd _ s.1 m₁ h₁ h₂).2.1
      ((q _).lt_one_iff_lt_one.2 (h₄.2 (morphism_evaluation_at_points.ge (on j)))) v))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ x)
    have e := (sequence_selector_def hd _ s.1 m₁ h₁ h₂).2.2 (fun c => off (morphism_evaluation_at_points.le (h₄.1 ((q _).lt_one_iff_lt_one.1 c)))) τ hτ
    refine ⟨(derivation_of_unit_nonzero_val hd _ hτ).1, ?_⟩
    rw [le_antisymm ((q _ _ _).1 e.le) ((q _ _ _).1 e.ge)]
    exact s.2

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
