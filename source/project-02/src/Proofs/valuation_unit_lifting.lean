import Proofs.congruence_ring_hom

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

namespace valuation_scaling_congruence

theorem shifted_zp_admissible {L : Type} [Field L] {O : ValuationSubring L} {k n₁ n₂ : ℕ} {A α : Fin n₁ → L} {B β : Fin n₂ → L}
    {γ γ' ν : L} (h0 : γ' ≠ 0) (e : O.valuation γ' = O.valuation γ) (hA : ∀ i, A i = γ ^ k * ν * α i)
    (hB : ∀ j, B j = ν * β j) (hα : (∀ i, α i ∈ O) ∧ ∃ i, O.valuation (α i) = 1)
    (hβ : (∀ j, β j ∈ O) ∧ ∃ j, O.valuation (β j) = 1) : sequence_growth_bounds O k A B γ' := by
  obtain ⟨m, i, hi⟩ := hα
  obtain ⟨m', j, hj⟩ := hβ
  refine ⟨h0, i, j, fun i' => ?_, fun j' => ?_, ?_⟩
  · rw [hA, hA, map_mul _ _ (α i), map_mul _ _ (α i'), hi]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m i')) _
  · rw [hB, hB, map_mul, map_mul, hj]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m' j')) _
  · rw [hA, hB, map_mul, map_mul, map_mul, map_pow, hi, hj, e, mul_assoc]

theorem membership_iff_integrality {Y : Scheme.{0}} [IsIntegral Y] {z : Y} {O : ValuationSubring Y.functionField}
    (hO : O.toSubring = stalk_image_subring z) {f : Y.functionField} : regular_and_invertible z f ↔ O.valuation f = 1 := by
  have m : ∀ g, g ∈ stalk_image_subring z ↔ O.valuation g ≤ 1 := fun g => by rw [← hO, O.valuation_le_one_iff]; rfl
  rw [regular_and_invertible, m, m, map_inv₀]
  refine ⟨fun h => h.2.1.antisymm ((inv_le_one₀ ((Valuation.pos_iff _).2 h.1)).1 h.2.2), fun h => ⟨?_, h.le, ?_⟩⟩
  · rintro rfl
    simp at h
  · rw [h, inv_one]

variable {Φ : presentation_data_field_extension_valuation} {K : Type} [Field K] [CharZero K] (φ : Φ.pullback_context K) {z : φ.C.X}
  {O : ValuationSubring φ.C.field} {d : Derivation K φ.C.field φ.C.field}

omit [CharZero K] in
theorem restrict_embedding_to_smaller_subalgebra (hO : O.toSubring = stalk_image_subring z) {f : Φ.K} (hf : f ∈ stalk_image_subring (φ.i z)) :
    ∃ f', stalk_eval_at_point φ.q f f' ∧ f' ∈ O ∧ (O.valuation f' = 1 ↔ regular_and_invertible (φ.i z) f) := by
  obtain ⟨f', h1, h2, h3, -⟩ := (pole_instance.iterative_approx_estimates φ.C.X Φ.X φ.i).2 z f hf
  exact ⟨f', h1, show f' ∈ O.toSubring from hO ▸ h2, (membership_iff_integrality hO).symm.trans h3⟩

omit [CharZero K] in
theorem exists_integrality_preserving_scaling (hO : O.toSubring = stalk_image_subring z) {n : ℕ} {s : Fin n → Φ.K} {u : Φ.K}
    (h : base_change_fiber_data (φ.i z) s u) : ∃ α : Fin n → φ.C.field, (∀ i, stalk_eval_at_point φ.q (u * s i) (α i)) ∧ (∀ i, α i ∈ O) ∧
      ∃ i, O.valuation (α i) = 1 := by
  choose α h1 h2 h3 using fun i => restrict_embedding_to_smaller_subalgebra φ hO (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨α, h1, h2, i, (h3 i).2 hi⟩

def spectrum_parameters (d : Derivation K φ.C.field φ.C.field) (l : φ.C.field) : Prop := l ≠ 0 ∧
  (∀ f e f' e', Φ.power_condition (Φ.c (derivative_region φ.q)) f e → stalk_eval_at_point φ.q f f' → stalk_eval_at_point φ.q e e' → d f' = e' * l) ∧ ∀ z : φ.C.X, ∃ κ ≠ 0,
    stalk_eval_at_point φ.q (Φ.c (φ.i z) / Φ.c (derivative_region φ.q)) κ ∧ (∀ f ∈ stalk_image_subring z, ∃ e ∈ stalk_image_subring z, d f = e * (κ * l)) ∧
      ∃ f ∈ stalk_image_subring z, ∃ e, regular_and_invertible z e ∧ d f = e * (κ * l)

theorem unique_threshold_index (hd : d ≠ 0) : ∃ l, spectrum_parameters φ d l := by
  obtain ⟨ϑ, h_threshold_pos⟩ := pole_instance.stalk_derivations _ K φ
  have key : ∀ f e : φ.C.field, D K φ.C.field f = e • ϑ → d f = e * d.liftKaehlerDifferential ϑ := fun f e h => by
    rw [← d.liftKaehlerDifferential_comp_D, h, map_smul, smul_eq_mul]
  refine ⟨d.liftKaehlerDifferential ϑ, fun relative_measure_of_cell_submodule => hd ?_, fun f e f' e' h1 h2 h3 => key _ _ (h_threshold_pos.2 f e f' e' h1 h2 h3),
    fun z => ?_⟩
  · obtain ⟨-, e, he⟩ := pole_instance.valuation_local_props K φ.C
    obtain ⟨z, hz⟩ := e.surjective ⟨⊤, fun _ => trivial⟩
    obtain ⟨κ, -, -, h, -⟩ := pole_instance.wit_polynomial_condition_2 _ K φ ϑ h_threshold_pos z
    ext f
    obtain ⟨e', -, h'⟩ := h f (by rw [← (he z).1, hz]; trivial)
    rw [key _ _ h', relative_measure_of_cell_submodule, mul_zero, Derivation.zero_apply]
  · obtain ⟨κ, drop_first_var_aeval, hκ, h, f, hf, e, he, h'⟩ := pole_instance.wit_polynomial_condition_2 _ K φ ϑ h_threshold_pos z
    refine ⟨κ, drop_first_var_aeval, hκ, fun g hg => ?_, f, hf, e, he, by rw [key _ _ h', mul_assoc]⟩
    obtain ⟨e', m, h''⟩ := h g hg
    exact ⟨e', m, by rw [key _ _ h'', mul_assoc]⟩

omit [CharZero K] in
theorem sqrt_2 (h : φ.i z ∉ Set.range Φ.z) : derivative_region φ.q ∉ Set.range Φ.z := fun m => by
  rw [(pole_instance.iterative_approx_estimates φ.C.X Φ.X φ.i).1] at m
  exact h (((genericPoint_specializes z).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range m)

omit [CharZero K] in
theorem lift_to_extended_index (x : φ.C.pointed_stalk_hom) : φ.q ≫ Φ.π = spec (algebraMap K φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
  rw [Category.assoc, Category.assoc, φ.isPullback.w, ← Category.assoc, ← Category.assoc x.1, x.2, Category.id_comp,
    (pole_instance.curve_over_field_axiom_2 K φ.C).1]

omit [CharZero K] in
theorem row_update_pair {l f₀ : φ.C.field} (hl : spectrum_parameters φ d l) (h₀ : stalk_eval_at_point φ.q (Φ.f (derivative_region φ.q)) f₀) (n₀ : f₀ ≠ 0)
    {u₀ u f g s r : Φ.K} {α β f' a b : φ.C.field} (hα : stalk_eval_at_point φ.q (u₀ * s) α)
    (hβ : stalk_eval_at_point φ.q (u₀ * Φ.log_of_bounded (derivative_region φ.q) ^ Φ.k * r) β) (hg : D (Base Φ.π) Φ.K f = g • Φ.θ) (hf : stalk_eval_at_point φ.q f f')
    (ha : stalk_eval_at_point φ.q (u * s) a) (hb : stalk_eval_at_point φ.q (u * g ^ Φ.k * r) b) : (l / f₀) ^ Φ.k * α * b = d f' ^ Φ.k * a * β := by
  obtain ⟨e, m, he⟩ := (pole_instance.sieve_main_bounds_3 _ (derivative_region φ.q)).2.2.2 f (mem_3 hf)
  obtain ⟨e', coroot_commutes_with_other_e⟩ := ex m
  obtain rfl : g = e * Φ.c (derivative_region φ.q) := smul_left_injective Φ.K Φ.ne (hg.symm.trans he)
  have n := ((nonzero_iff h₀).1 n₀).1
  have key := unique_2 (mul hα hb) (mul (pow (mul coroot_commutes_with_other_e h₀) Φ.k) (mul ha hβ)) (by
    simp only [geometric_setup_structure.log_of_bounded, mul_pow, div_pow]
    field_simp)
  rw [hl.2.1 f e f' e' he hf coroot_commutes_with_other_e, mul_assoc, key]
  simp only [mul_pow, div_pow]
  field_simp

omit [CharZero K] in
theorem size (hO : O.toSubring = stalk_image_subring z) {l f₀ κ a γ : φ.C.field} (h₀ : stalk_eval_at_point φ.q (Φ.f (derivative_region φ.q)) f₀)
    (n₀ : f₀ ≠ 0) (hκ : stalk_eval_at_point φ.q (Φ.c (φ.i z) / Φ.c (derivative_region φ.q)) κ) (drop_first_var_aeval : κ ≠ 0) (ha : stalk_eval_at_point φ.q (Φ.f (φ.i z)) a)
    (a0 : a ≠ 0) {u₀ : Φ.K} {α₀ : Fin Φ.ν → φ.C.field} {β₀ : Fin Φ.ν' → φ.C.field}
    (hα₀ : ∀ i, stalk_eval_at_point φ.q (u₀ * Φ.s i) (α₀ i)) {i₀ : Fin Φ.ν} (hi₀ : α₀ i₀ ≠ 0)
    (hβ₀ : ∀ j, stalk_eval_at_point φ.q (u₀ * Φ.log_of_bounded (derivative_region φ.q) ^ Φ.k * Φ.r j) (β₀ j)) (g_at_base : γ ≠ 0)
    (hγ : O.valuation γ = O.valuation (κ * l / a)) : sequence_growth_bounds O Φ.k (fun i => (l / f₀) ^ Φ.k * α₀ i) β₀ γ := by
  obtain ⟨u, hs, hr⟩ := Φ.presentation (φ.i z)
  obtain ⟨α, hα, mα⟩ := exists_integrality_preserving_scaling φ hO hs
  obtain ⟨β, hβ, atom_beta_pair⟩ := exists_integrality_preserving_scaling φ hO hr
  have e₁ : ∀ i, α i * α₀ i₀ = α i₀ * α₀ i := fun i => unique_2 (mul (hα i) (hα₀ i₀)) (mul (hα i₀) (hα₀ i)) (by ring)
  have n₁ := ((nonzero_iff h₀).1 n₀).1
  have n₂ := ((nonzero_iff ha).1 a0).1
  have n₃ := (pole_instance.sieve_main_bounds_3 Φ.togeometric_setup_field_extension_valuation (derivative_region φ.q)).1
  have e₂ : ∀ j, β j * α₀ i₀ * a ^ Φ.k = α i₀ * β₀ j * (κ * f₀) ^ Φ.k := fun j =>
    unique_2 (mul (mul (hβ j) (hα₀ i₀)) (pow ha _)) (mul (mul (hα i₀) (hβ₀ j)) (pow (mul hκ h₀) _)) (by
      simp only [geometric_setup_structure.log_of_bounded, mul_pow, div_pow]
      field_simp)
  have n₄ : α i₀ ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := mα.2
    have := e₁ i
    rw [e, zero_mul, mul_eq_zero, or_iff_left hi₀] at this
    simp [this] at hi
  refine shifted_zp_admissible (ν := α₀ i₀ * a ^ Φ.k / (α i₀ * (κ * f₀) ^ Φ.k)) g_at_base hγ (fun i => ?_) (fun j => ?_) mα atom_beta_pair
  · rw [eq_div_of_mul_eq hi₀ (e₁ i)]
    simp only [mul_pow, div_pow]
    field_simp
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n₄ (pow_ne_zero _ (mul_ne_zero drop_first_var_aeval n₀)))]
    linear_combination (e₂ j).symm

theorem eqn_poly (Φ : presentation_data_field_extension_valuation) (y : Φ.X) : ∃ g : Φ.K, regular_and_invertible y (g / Φ.f y) ∧
    (regular_and_invertible y g ∨ ∃ e e', Φ.power_condition (Φ.c y) g (e * e') ∧ regular_and_invertible y e ∧ regular_and_invertible y e') := by
  have E := opaque_property_implies pole_instance
  obtain ⟨ν, U, P, a, hU, h⟩ := scaled_tuple_construction pole_instance E (modular_form_implication_main pole_instance (formally_unramified_nonvanishing_from_modular_forms pole_instance) E)
    Φ.togeometric_setup_structure
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show y ∈ ⨆ j, U j from hU ▸ trivial)
  obtain ⟨-, le, h1, h2⟩ := h j
  refine ⟨_, h1 y hj, h2.imp (fun h => h y hj) fun h => ⟨_, _, ?_, h y hj, (P j).unit y (le hj)⟩⟩
  have := (P j).slope (a j)
  rw [geometric_setup_field_extension_valuation.power_condition] at this ⊢
  rw [this, mul_assoc, div_mul_cancel₀ _ (pole_instance.sieve_main_bounds_3 Φ.togeometric_setup_field_extension_valuation y).1]

end valuation_scaling_congruence
open valuation_scaling_congruence

theorem trivial_implication_ultraproduct_valuation_hierarchy (_h : level10_prop_structure) : derivation_valuation_bound_existence := by
  intro Φ K _ _ φ x d hd hx
  obtain ⟨l, hl⟩ := unique_threshold_index φ hd
  obtain ⟨co, -, E⟩ := opaque_property_implies pole_instance Φ.togeometric_setup_structure
  have gen := (pole_instance.iterative_approx_estimates φ.C.X Φ.X φ.i).1
  obtain ⟨f₀, h₀⟩ := ex (q := φ.q) (E _).1
  have n₀ := (nonzero_iff h₀).2 ((E _).2.2 (sqrt_2 φ hx))
  obtain ⟨u₀, hs, hr⟩ := Φ.presentation (derivative_region φ.q)
  obtain ⟨α₀, hα₀, i₀, hi₀⟩ := build_frame hs
  obtain ⟨β₀, hβ₀, j₀, sieve_bound⟩ := build_frame hr
  refine ⟨⟨φ.q, x.1 ≫ φ.i, fun i => (l / f₀) ^ Φ.k * α₀ i, β₀, lift_to_extended_index φ x, gen ▸ (pole_instance.smooth_point_condition_2 _ K φ).1 _, sqrt_2 φ hx,
    Function.ne_iff.2 ⟨i₀, mul_ne_zero (pow_ne_zero _ (div_ne_zero hl.1 n₀)) hi₀⟩, Function.ne_iff.2 ⟨j₀, sieve_bound⟩,
    fun u f g f' a b i j => row_update_pair φ hl h₀ n₀ (hα₀ i) (hβ₀ j)⟩, rfl, fun z O hO => ?_⟩
  have h_aeval_in_o : ∀ f, f ∈ stalk_image_subring z ↔ f ∈ O := fun f => by rw [← hO]; rfl
  obtain ⟨κ, drop_first_var_aeval, hκ, h₁, f, hf, e, he, h₂⟩ := hl.2.2 z
  obtain ⟨a, ha, upper_half_digit, twisted_action_on_triple⟩ := restrict_embedding_to_smaller_subalgebra φ hO (E (φ.i z)).1
  have sp : derivative_region φ.q ⤳ φ.i z := gen ▸ (genericPoint_specializes z).map φ.i.continuous
  have curry_pair : regular_and_invertible (derivative_region φ.q) (Φ.f (φ.i z) / Φ.f (derivative_region φ.q)) := ((co (φ.i z)).filter_mono sp).self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul ((nonzero_iff (mul ha (one_inv_x h₀ n₀))).2 (div_eq_mul_inv (G := Φ.K) _ _ ▸ curry_pair))
  obtain ⟨g, hg, hg'⟩ := eqn_poly Φ (φ.i z)
  obtain ⟨w, hw, complement_wrt_subalgebra_sup, adjusted_weight⟩ := restrict_embedding_to_smaller_subalgebra φ hO hg.2.1
  have period_matrix_col0 := adjusted_weight.2 hg
  have kronecker_delta_index : w ≠ 0 := fun e => by simp [e] at period_matrix_col0
  have eg : g / Φ.f (φ.i z) * Φ.f (φ.i z) = g := div_mul_cancel₀ _ ((nonzero_iff ha).1 a0).1
  have injective_power_product_identity : stalk_eval_at_point φ.q g (w * a) := eg ▸ mul hw ha
  have q_coeff_base : O.valuation (w * a) = O.valuation a := by rw [map_mul, period_matrix_col0, one_mul]
  refine ⟨κ * l, w * a, mul_mem complement_wrt_subalgebra_sup upper_half_digit, size φ hO h₀ n₀ hκ drop_first_var_aeval ha a0 hα₀ hi₀ hβ₀
    (div_ne_zero (mul_ne_zero drop_first_var_aeval hl.1) (mul_ne_zero kronecker_delta_index a0)) (by rw [map_div₀, map_div₀, q_coeff_base]), fun f hf => ?_,
    ⟨f, (h_aeval_in_o f).1 hf, by rw [h₂, map_mul, (membership_iff_integrality hO).1 he, one_mul]⟩, fun lt => ?_, ?_⟩
  · obtain ⟨e, m, h⟩ := h₁ f ((h_aeval_in_o f).2 hf)
    rw [h, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((h_aeval_in_o e).1 m))
  · rcases hg' with u | ⟨e₁, e₂, s, u₁, sum_problem_instance_parameters⟩
    · obtain ⟨g', v, -, case_split_complex_function⟩ := restrict_embedding_to_smaller_subalgebra φ hO u.2.1
      exact absurd (unique_2 injective_power_product_identity v rfl ▸ case_split_complex_function.2 u) lt.ne
    · obtain ⟨ε₁, v₁, -, x₁⟩ := restrict_embedding_to_smaller_subalgebra φ hO u₁.2.1
      obtain ⟨ε₂, v₂, -, x₂⟩ := restrict_embedding_to_smaller_subalgebra φ hO sum_problem_instance_parameters.2.1
      rw [hl.2.1 g _ _ _ ?_ injective_power_product_identity (mul (mul v₁ v₂) hκ), mul_assoc, map_mul, map_mul, x₁.2 u₁, x₂.2 sum_problem_instance_parameters, one_mul, one_mul]
      rw [geometric_setup_field_extension_valuation.power_condition] at s ⊢
      rw [s, mul_assoc (e₁ * e₂), div_mul_cancel₀ _ (pole_instance.sieve_main_bounds_3 Φ.togeometric_setup_field_extension_valuation _).1]
  · rw [q_coeff_base, ((O.valuation_le_one_iff _).2 upper_half_digit).lt_iff_ne, Ne, twisted_action_on_triple, (E _).2, not_not]

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
