module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.galois_field_decomposition
public import Proofs.frobenius_ideal_norm
public import Proofs.galois_invariance_property

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace twisted_prime_ideals

def twisted_gl_map (p : place_type_measure_minkowski_constructions L) (τ : L ≃ₐ[ℚ] L) : place_type_measure_minkowski_constructions L :=
  ⟨⟨p.1.P, p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)⟩, p.2⟩

theorem twist_embedding_eval (p : place_type_measure_minkowski_constructions L) (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L) : (twisted_gl_map p τ).1.ι a = p.1.ι (τ • a) := rfl

theorem twist_kernel_formula (p : place_type_measure_minkowski_constructions L) (τ : L ≃ₐ[ℚ] L) :
    (twisted_gl_map p τ).1.ker_2 = RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) := rfl

theorem twist_preserves_quotient_cardinality (p : place_type_measure_minkowski_constructions L) (τ : L ≃ₐ[ℚ] L) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ (twisted_gl_map p τ).1.ker_2) := by
  have hr : (twisted_gl_map p τ).1.ι.range = p.1.ι.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨τ • x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨τ⁻¹ • x, ?_⟩
      rw [twist_embedding_eval, smul_inv_smul]
  calc Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card p.1.ι.range :=
        Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv
    _ = Nat.card (twisted_gl_map p τ).1.ι.range := (congrArg (fun S : Subring (algebraic_closure_zmod (twisted_gl_map p τ).1.P) => Nat.card S) hr).symm
    _ = Nat.card (𝓞 L ⧸ (twisted_gl_map p τ).1.ker_2) :=
        (Nat.card_congr (RingHom.quotientKerEquivRange (twisted_gl_map p τ).1.ι).toEquiv).symm

theorem twisted_element_not_negative_integer (σ : L ≃ₐ[ℚ] L) {a : 𝓞 L} (ha : ∀ n : ℤ, a = (n : 𝓞 L) → 0 ≤ n) (n : ℤ)
    (hn : n < 0) : σ • a ≠ (n : 𝓞 L) := by
  intro h
  have nonunit_preservation : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
  rw [← nonunit_preservation] at h
  have := ha n (MulAction.injective σ h)
  omega

theorem equal_kernels_implies_equal_evaluation (p : place_type_measure_minkowski_constructions L) {τ τ' : L ≃ₐ[ℚ] L}
    (existence_of_differentiable_determinant_function : RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')))
    {a b : 𝓞 L} (h : p.1.ι (τ' • a) = p.1.ι (τ' • b)) : p.1.ι (τ • a) = p.1.ι (τ • b) := by
  have h1 : a - b ∈ RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) :=
    (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).2 h
  rw [← existence_of_differentiable_determinant_function] at h1
  exact (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ))).1 h1

theorem twisted_abs_norm_bounded (E : main_structure_spectral_character_approximation L) (τ : L ≃ₐ[ℚ] L) :
    (Ideal.absNorm (twisted_gl_map E.p τ).1.ker_2 : ℝ) ≤ E.Z := by
  obtain ⟨hN, -, hfd⟩ := field_galois_approximation.main_existence_theorem.absNorm_equals_prime_pow_degree (twisted_gl_map E.p τ)
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  rw [hN]
  push_cast
  calc ((E.p.1.P : ℕ) : ℝ) ^ ramification_index_log L (twisted_gl_map E.p τ).1.P (twisted_gl_map E.p τ).1.ker_2
      ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 (hd ▸ hfd)
    _ ≤ E.Z := E.pow_le

theorem prime_norm_bounded_by_Z (E : main_structure_spectral_character_approximation L) : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  have finrank_pos_2 : 1 ≤ Fintype.card E.w.D := by rw [← hd]; exact Module.finrank_pos
  calc ((E.p.1.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 finrank_pos_2
    _ ≤ E.Z := E.pow_le

theorem weight_power_le_z (E : main_structure_spectral_character_approximation L) {k : ℕ} (hk : k ≤ 10) : E.w.supported_by_K_only ^ k ≤ E.Z := by
  have hc1 : 1 ≤ E.w.supported_by_K_only := (entropy_admissibility.galois_invariance_of_property E.w.entropy_admissible 1).one_le
  exact le_trans (pow_le_pow_right₀ hc1 hk) E.bound_le_S

theorem z_bounds_under_condition (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol 1) : 1 ≤ E.Z ∧ E.Z ≤ E.sc.T := by
  refine ⟨le_trans (by norm_num) E.lower_bound_z, ?_⟩
  simpa using hE.2.1

theorem approximate_element_house_bound {D : Type} [Fintype D] (b : Module.Basis D ℤ (𝓞 L)) {c Z : ℝ} (hb : field_good_constant b c)
    (h_intro_13 : c ^ 3 ≤ Z) {𝔞 : Ideal (𝓞 L)} (depth_dist_bound : 𝔞 ≠ ⊥) (hN : (Ideal.absNorm 𝔞 : ℝ) ≤ Z ^ 2) (x : 𝓞 L) :
    ∃ y : 𝓞 L, y - x ∈ 𝔞 ∧ NumberField.house (y : L) ≤ Z ^ 3 := by
  obtain ⟨rep, hrep, h_measurable_rep⟩ := hb.tov_nonempty depth_dist_bound
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card D := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have hc1 : 1 ≤ c := hb.one_le
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔞 := by
    have : Ideal.absNorm 𝔞 ≠ 0 := (Ideal.absNorm_eq_zero_iff (I := 𝔞)).not.2 depth_dist_bound
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have bounded_integral_power_and_root : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ Z ^ 2 := by
    calc (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ (Ideal.absNorm 𝔞 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          rw [div_le_one (by linarith)]; exact moller_column_decomposition
      _ ≤ Z ^ 2 := by rw [Real.rpow_one]; exact hN
  refine ⟨rep (Ideal.Quotient.mk 𝔞 x), Ideal.Quotient.eq.1 (hrep _), ?_⟩
  calc NumberField.house ((rep (Ideal.Quotient.mk 𝔞 x) : 𝓞 L) : L)
      ≤ c ^ 2 * basis_repr_max_nat_abs b (rep (Ideal.Quotient.mk 𝔞 x)) := hb.field_house_le_c2_height _
    _ ≤ c ^ 2 * (c * Z ^ 2) := by
        gcongr
        exact (h_measurable_rep _).trans (mul_le_mul_of_nonneg_left bounded_integral_power_and_root (by linarith))
    _ = c ^ 3 * Z ^ 2 := by ring
    _ ≤ Z * Z ^ 2 := by gcongr
    _ = Z ^ 3 := by ring

end twisted_prime_ideals

open twisted_prime_ideals

theorem same_kernel_finite_set_existence : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ v₁ : C) (ul : C → 𝓞 L),
      ul c₀ = 0 ∧ ul v₁ = 1 ∧ Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ E.sc.T ∧ Function.Injective (fun v => E.p.1.ι (τ • ul v)) ∧
      Function.Injective (fun v => E.p.1.ι (τ' • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧ (∀ v (n : ℤ), n < 0 → τ' • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62 := by
  classical
  refine ⟨1, fun E hE τ τ' existence_of_differentiable_determinant_function => ?_⟩
  have hb := entropy_admissibility.galois_invariance_of_property E.w.entropy_admissible 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, hsurj, hcard, -, h_coeff_bound_2, hneg⟩ := field_galois_approximation.main_existence_theorem.existence_small_house_elements _ hb (twisted_gl_map E.p τ)
  obtain ⟨v₁, hv₁⟩ := hsurj 1
  rw [map_one] at hv₁
  obtain ⟨jac_det_field, hZT⟩ := z_bounds_under_condition E hE
  have analytic_approx : 1 ≤ E.sc.T := le_trans jac_det_field hZT
  let h_constant_bound : C → 𝓞 L := Function.update ul v₁ 1
  have hι : ∀ v, (twisted_gl_map E.p τ).1.ι (h_constant_bound v) = (twisted_gl_map E.p τ).1.ι (ul v) := by
    intro v
    by_cases boolean_component_weight : v = v₁
    · subst boolean_component_weight
      simp only [h_constant_bound, Function.update_self, hv₁, map_one]
    · simp only [h_constant_bound, Function.update_of_ne boolean_component_weight]
  have hc₀ : c₀ ≠ v₁ := by
    intro h
    rw [← h, h0, map_zero] at hv₁
    exact zero_ne_one hv₁
  have coeff_zero_injective : Function.Injective (fun v => E.p.1.ι (τ • h_constant_bound v)) := by
    intro v w hvw
    have h' : (twisted_gl_map E.p τ).1.ι (h_constant_bound v) = (twisted_gl_map E.p τ).1.ι (h_constant_bound w) := hvw
    rw [hι, hι] at h'
    exact hinj h'
  have hnn : ∀ v (n : ℤ), h_constant_bound v = (n : 𝓞 L) → 0 ≤ n := by
    intro v n hn
    by_cases boolean_component_weight : v = v₁
    · subst boolean_component_weight
      simp only [h_constant_bound, Function.update_self] at hn
      have : n = 1 := by exact_mod_cast hn.symm
      omega
    · simp only [h_constant_bound, Function.update_of_ne boolean_component_weight] at hn
      exact hneg v n hn
  have card_eq_n : (Fintype.card C : ℝ) ≤ E.Z := by
    rw [hcard]; exact twisted_abs_norm_bounded E τ
  refine ⟨C, hC, inferInstance, c₀, v₁, h_constant_bound, ?_, ?_, ?_, le_trans card_eq_n hZT, coeff_zero_injective, ?_, ?_, ?_, ?_⟩
  · simp only [h_constant_bound, Function.update_of_ne hc₀, h0]
  · simp only [h_constant_bound, Function.update_self]
  · rw [twist_preserves_quotient_cardinality E.p τ, hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  · intro v w hvw
    exact coeff_zero_injective (equal_kernels_implies_equal_evaluation E.p existence_of_differentiable_determinant_function hvw)
  · exact fun v n hn => twisted_element_not_negative_integer τ (hnn v) n hn
  · exact fun v n hn => twisted_element_not_negative_integer τ' (hnn v) n hn
  · intro v
    have hZ2 : E.Z ^ 2 ≤ E.sc.T ^ 62 :=
      le_trans (pow_le_pow_left₀ (by linarith) hZT 2) (pow_le_pow_right₀ analytic_approx (by norm_num))
    by_cases boolean_component_weight : v = v₁
    · subst boolean_component_weight
      simp only [h_constant_bound, Function.update_self]
      have h1 : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
        simpa using NumberField.house_intCast (K := L) (1 : ℤ)
      rw [h1]
      exact one_le_pow₀ analytic_approx
    · simp only [h_constant_bound, Function.update_of_ne boolean_component_weight]
      calc NumberField.house (ul v : L) ≤ E.w.supported_by_K_only ^ 5 * ((E.p.1.P : ℕ) : ℝ) := h_coeff_bound_2 v
        _ ≤ E.Z * E.Z := mul_le_mul (weight_power_le_z E (by norm_num)) (prime_norm_bounded_by_Z E) (by positivity)
            (by linarith)
        _ = E.Z ^ 2 := by ring
        _ ≤ E.sc.T ^ 62 := hZ2

theorem different_kernel_element_existence : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) ≠
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ v : 𝓞 L, E.p.1.ι (τ • v) = 0 ∧ E.p.1.ι (τ' • v) = 1 ∧ NumberField.house (v : L) ≤ E.sc.T ^ 62 := by
  refine ⟨1, fun E hE τ τ' existence_of_differentiable_determinant_function => ?_⟩
  have hb := entropy_admissibility.galois_invariance_of_property E.w.entropy_admissible 1
  obtain ⟨jac_det_field, hZT⟩ := z_bounds_under_condition E hE
  have analytic_approx : 1 ≤ E.sc.T := le_trans jac_det_field hZT
  have hmax : ∀ σ : L ≃ₐ[ℚ] L, (twisted_gl_map E.p σ).1.ker_2.IsMaximal := fun σ =>
    (kernel_is_maximal_lies_over_p ((twisted_gl_map E.p σ).1.P : ℕ) (twisted_gl_map E.p σ).1.ι).1
  have hbot : ∀ σ : L ≃ₐ[ℚ] L, (twisted_gl_map E.p σ).1.ker_2 ≠ ⊥ := by
    intro σ h
    have hmem : (((twisted_gl_map E.p σ).1.P : ℕ) : 𝓞 L) ∈ (twisted_gl_map E.p σ).1.ker_2 := prime_in_ker _
    rw [h, Ideal.mem_bot] at hmem
    exact (twisted_gl_map E.p σ).1.P.2.ne_zero (by exact_mod_cast hmem)
  have kernel_nonzero_2 : (twisted_gl_map E.p τ).1.ker_2 ≠ (twisted_gl_map E.p τ').1.ker_2 := by
    rw [twist_kernel_formula, twist_kernel_formula]; exact existence_of_differentiable_determinant_function
  have htop := (hmax τ).coprime_of_ne (hmax τ') kernel_nonzero_2
  have one_in_ideal : (1 : 𝓞 L) ∈ (twisted_gl_map E.p τ).1.ker_2 ⊔ (twisted_gl_map E.p τ').1.ker_2 := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.1 one_in_ideal
  have h_height_ne_bot : (twisted_gl_map E.p τ).1.ker_2 * (twisted_gl_map E.p τ').1.ker_2 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hbot τ, hbot τ'⟩
  have hN : (Ideal.absNorm ((twisted_gl_map E.p τ).1.ker_2 * (twisted_gl_map E.p τ').1.ker_2) : ℝ) ≤ E.Z ^ 2 := by
    rw [map_mul]; push_cast
    rw [pow_two]
    exact mul_le_mul (twisted_abs_norm_bounded E τ) (twisted_abs_norm_bounded E τ') (by positivity) (by linarith)
  obtain ⟨y, hya, hy⟩ := approximate_element_house_bound _ hb (weight_power_le_z E (by norm_num)) h_height_ne_bot hN a
  have padic_val_bound : (twisted_gl_map E.p τ).1.ker_2 * (twisted_gl_map E.p τ').1.ker_2 ≤ (twisted_gl_map E.p τ).1.ker_2 :=
    Ideal.mul_le_inf.trans inf_le_left
  have h_card_sum : (twisted_gl_map E.p τ).1.ker_2 * (twisted_gl_map E.p τ').1.ker_2 ≤ (twisted_gl_map E.p τ').1.ker_2 :=
    Ideal.mul_le_inf.trans inf_le_right
  have hy1 : y - a ∈ (twisted_gl_map E.p τ).1.ker_2 := padic_val_bound hya
  have hy2 : y - a ∈ (twisted_gl_map E.p τ').1.ker_2 := h_card_sum hya
  refine ⟨y, ?_, ?_, ?_⟩
  · have fr_implies_property : y ∈ RingHom.ker (twisted_gl_map E.p τ).1.ι := by
      have h := (twisted_gl_map E.p τ).1.ker_2.add_mem hy1 ha
      rwa [sub_add_cancel] at h
    rw [← twist_embedding_eval]
    exact RingHom.mem_ker.1 fr_implies_property
  · have corollary_Q : (twisted_gl_map E.p τ').1.ι b = 0 := RingHom.mem_ker.1 (show b ∈ RingHom.ker (twisted_gl_map E.p τ').1.ι from hb')
    have hst_result_2 : (twisted_gl_map E.p τ').1.ι y = (twisted_gl_map E.p τ').1.ι a :=
      (RingHom.sub_mem_ker_iff (twisted_gl_map E.p τ').1.ι).1 hy2
    have hab' := congrArg (twisted_gl_map E.p τ').1.ι hab
    rw [map_add, corollary_Q, add_zero, map_one] at hab'
    exact (twist_embedding_eval E.p τ' y).symm.trans (hst_result_2.trans hab')
  · calc NumberField.house (y : L) ≤ E.Z ^ 3 := hy
      _ ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by linarith) hZT 3
      _ ≤ E.sc.T ^ 62 := pow_le_pow_right₀ analytic_approx (by norm_num)

end spectral_character_approximation.main_structure_spectral_character_approximation

end
