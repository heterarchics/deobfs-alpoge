import Proofs.transcendental_approximation_2
import Proofs.valuation_subring_scheme
import Proofs.valuation_ring_nonunits

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity

open Module NumberField smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry IsLocalRing Scheme CategoryTheory main_theorem_namespace_level main_arithmetic_geometry_results

theorem phi_div_theta_m_in_B {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} [IsDiscreteValuationRing O]
    {d : Derivation F K K} {B θ} (S : affine_chart_data_scheme_theoretic_main O d B θ) {m : ℕ} {φ : K} (h1 : is_wth_power_form d m φ)
    (h2 : ∀ W, Scheme.weighted_homogeneous_support_condition O W → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m) : φ / θ ^ m ∈ B := by
  obtain ⟨c, c0, hc⟩ := S.normal (φ / θ ^ m) fun W hW h_wronskian_vanish => by
    obtain ⟨z, hz, a, ha, rfl⟩ := h1 W hW
    rw [mul_div_assoc, ← div_pow]
    exact mul_mem ha (pow_mem (S.loc W hW h_wronskian_vanish z hz) m)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.associated_pow_irreducible c0 hπ
  have h3 : algebraMap O K π ^ n * (φ / θ ^ m) ∈ B := by
    rw [← map_pow, ← hw, ← Algebra.smul_def, mul_comm, mul_smul]
    exact B.smul_mem hc _
  clear hw
  have := S.fin
  have := S.fraction_ring_representation
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have pi_ne_zero_3 : algebraMap O K π ≠ 0 := fun h => hπ.ne_zero (Subtype.ext ((_root_.map_eq_zero (algebraMap F K)).1 h))
  induction n with
  | zero => simpa using h3
  | succ n ih =>
  refine ih (by_contra fun h => ?_)
  obtain ⟨K', W, k, -, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero⟩ := tensor_valuation_subring.ring localization_dvr B.val.toRingHom Subtype.val_injective
    (ϖ := algebraMap O B π) (h := ⟨_, h3⟩) (fun h => pi_ne_zero_3 (congrArg Subtype.val h))
    (by simpa [hπ.maximalIdeal_eq, Ideal.map_span] using valuation_algebraic_dependence.radical_of_tensor_ideal O B S.red)
    (fun h4 => by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 h4
      refine h ((congrArg (· ∈ B) (mul_left_cancel₀ pi_ne_zero_3 ?_)).mp b.2)
      rw [← mul_assoc, ← pow_succ']
      exact (congrArg Subtype.val hb).symm)
    (θ⁻¹ • d) (fun b => ⟨⟨_, S.upper_range_set_is_closed _ b.2⟩, (div_eq_inv_mul _ _).symm⟩)
    (mul_eq_zero_of_right _ (d.map_algebraMap π))
  have top : ∀ z, z ∈ K' := fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    exact div_mem (k a) (k b)
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring K, ∀ z, z ∈ V ↔ ⟨z, top z⟩ ∈ W :=
    ⟨W.comap ((RingHom.id K).codRestrict K' top), fun _ => .rfl⟩
  have v1 : ∀ a : O, algebraMap O K a ∈ V := fun a => (hV _).2 (period_matrix_col0 (algebraMap O B a))
  have v2 : algebraMap O K π ∈ V.nonunits := V.mem_nonunits_iff_or.2 (.inr fun h =>
    (W.mem_nonunits_iff_or.1 between_points_inequality).resolve_left (fun h => pi_ne_zero_3 (congrArg Subtype.val h)) ((hV _).1 h))
  obtain ⟨c, c1, u, rfl⟩ := h2 V fun a => ⟨fun ha => by_contra fun h => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hπ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
      (a := ⟨a⁻¹, (O.mem_or_inv_mem a).resolve_left h⟩)).1 (O.inv_mem_nonunits_iff.2 (.inr h))))
    have := mul_mem_nonunits_of_mem_of_nonunits ha (mul_mem_nonunits_of_mem_of_nonunits (v1 b) v2)
    rw [← map_mul, hb] at this
    replace this : algebraMap F K a * algebraMap F K a⁻¹ ∈ V.nonunits := this
    rw [← map_mul, mul_inv_cancel₀ fun e : a = 0 => h (e ▸ O.zero_mem), map_one] at this
    exact one_not_nonunit this, fun ha => v1 ⟨a, ha⟩⟩
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := torsion_setup_w_four_eq_zero u (top u)
  have h4 : c * (d u / u) ^ m / θ ^ m ∈ V := by
    rw [mul_div_assoc, ← div_pow, div_right_comm, div_eq_inv_mul _ θ]
    exact mul_mem c1 (pow_mem ((hV _).2 (Subtype.ext y2 (a1 := y) (a2 := ⟨_, top _⟩) ▸ parameter_y_at_least_one)) m)
  have h5 := mul_mem_nonunits_of_mem_of_nonunits (mul_mem (pow_mem (v1 π) n) h4) v2
  rw [mul_right_comm, ← pow_succ] at h5
  refine (V.mem_nonunits_iff_or.1 h5).elim (fun e => h ?_) fun e => e ((hV _).2 weight_vector_root_height_bounds_3_3)
  rw [(mul_eq_zero.1 e).resolve_left (pow_ne_zero _ pi_ne_zero_3), mul_zero]
  exact zero_mem _

theorem main_result_from_hK (hK : scheme_data_bundle) : transcendental_approximation_main := by
  rintro F _ _ C v O ν 𝒳 _ t i hO frame_derivative_formula ⟨log_height_div, all_evals_vanish_4, theta_in_nonunits, -⟩
  have := (valuation_subring_dvr F O hO).1
  obtain ⟨e, he, hPa⟩ := scheme_valuation_derivation_chain hK valuation_subring_dvr (scheme_main_implication_scheme_theoretic_main_3 hK) (scheme_implication_theorem hK) dvr_generic_point (scheme_section_main_result hK) F C O 𝒳 t i hO all_evals_vanish_4 theta_in_nonunits
  refine ⟨e, he, fun U ω x hch hx => ?_⟩
  obtain ⟨d, d1, d2, d3, -, two_le_W3_two_pow_2⟩ := differential_form_properties hK F C _ hx
  choose B θ hB exponential_size_bound product_le_exponential card_le_two_pow_threshold using fun y => hPa d (fun h => by simp [h] at d1) (U y) _ (hch y).2
  obtain ⟨L, hL⟩ := derivation_lifts_to_linear_map_on_function_field e he d
  have choose_integral_root : ∀ y, IsAffineOpen (U y) ∧ genericPoint 𝒳 ∈ U y := fun y => have ⟨_, _, g, h, _⟩ := (hch y).2; ⟨h, g⟩
  have sec : ∀ y f, e f ∈ B y ↔ f ∈ degree_submodule (U y) := fun y b => by
    rw [← SetLike.mem_coe, exponential_size_bound, e.injective.mem_set_image]
  have hD : ∀ y, D (Base t) _ x = e.symm (θ y)⁻¹ • ω y := fun y => by
    have := (hB y).fraction_ring_representation
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, index_three, h⟩ := IsFractionRing.div_surjective (A := B y) (e x)
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    replace index_three : e b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := C.field) index_three
    obtain rfl : a = x * b := e.injective (((div_eq_iff index_three).1 h).trans (map_mul e x b).symm)
    have h1 := card_le_two_pow_threshold y _ ((sec y _).1 ha)
    rw [Derivation.leibniz, card_le_two_pow_threshold y b ((sec y _).1 hb), ← eq_sub_iff_add_eq', smul_smul, ← sub_smul] at h1
    refine smul_right_injective _ ((_root_.map_ne_zero e).1 index_three) (h1.trans
      ((congrArg (· • ω y) (e.injective ?_)).trans (mul_smul _ _ _)))
    simp only [map_sub, map_mul, RingEquiv.apply_symm_apply, Derivation.leibniz, d1, smul_eq_mul]
    ring
  refine ⟨_, fun y => ⟨fun h => ?_, hD y⟩, fun m s => ?_⟩
  · simpa [hL, d1, h] using congrArg L (hD y)
  simp only [← sec, map_mul, map_pow, RingEquiv.apply_symm_apply, inv_pow, ← div_eq_mul_inv, d3]
  refine ⟨fun h y => phi_div_theta_m_in_B (hB y) h.1 fun W hW => two_le_W3_two_pow_2 m _ v h.2 W fun a => (hW a).trans (frame_derivative_formula a),
    fun h => ⟨fun W hW => ?_, fun W hW => ?_⟩⟩
  · obtain ⟨y, h1, h2⟩ := sequence_term hK t e W fun a => he a ▸ hW a
    have h3 : (B y : Set C.field) ⊆ W := exponential_size_bound _ ▸ (h2 _ (choose_integral_root y)).2 (hch y).1
    obtain ⟨b, hb, hu⟩ := product_le_exponential y y (hch y).1 (formally_smooth_from_pullback_and_stalk_condition theta_in_nonunits y fun a => by
      rcases eq_or_ne (section_ring_hom t a) 0 with h | h
      · simp [h]
      refine ((h1 _ ⟨_, stalk_map_algebra_map_compat t y a⟩).2.1 ?_).2.2
      rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not, map_eq_zero, he, ← map_inv₀]
      exact ⟨h, hW _⟩)
    have h4 := (h1 _ hu.2.2).1
    rw [map_inv₀, RingEquiv.apply_symm_apply] at h4
    have h5 := div_ne_zero_iff.1 ((_root_.map_ne_zero _).1 hu.1)
    refine ⟨e b, h3 ((sec y b).2 hb), _, mul_mem (h3 (h y)) (pow_mem h4 m), ?_⟩
    rw [mul_assoc, ← mul_pow, inv_div, div_mul_cancel₀ _ h5.1, div_mul_cancel₀ _ (pow_ne_zero m h5.2)]
  · obtain ⟨y, -, h2⟩ := sequence_term hK t e W fun a => he a ▸ (hW a).2 ((frame_derivative_formula a).1 a.2)
    have h3 : (B y : Set C.field) ⊆ W := exponential_size_bound _ ▸ (h2 _ (choose_integral_root y)).2 (hch y).1
    obtain ⟨c, hc, u, hu⟩ := (hB y).log W h3
    refine ⟨_, mul_mem (h3 (h y)) (pow_mem hc m), u, ?_⟩
    rw [d2 u, smul_smul, differential_form_properties.kaehler_differential_smul_height_kahler_differential_bounds, smul_smul, mul_assoc, ← mul_pow, ← div_eq_inv_mul, ← hu,
      div_mul_cancel₀ _ (pow_ne_zero m (hB y).ne)]

end bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity
