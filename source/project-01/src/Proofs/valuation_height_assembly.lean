module
public import Proofs.valuation_weight_link
public import Proofs.derivation_valuation_ring
public import Proofs.transcendence_basis_lift
public import Proofs.height_one_compatibility
public import Proofs.fractional_ideal_valuation_count
public import Proofs.height_one_prime_lift
public import Proofs.kahler_differential_span_3

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

namespace valuation_height_one_bounds

theorem ratio_bounded_by_two {n z P Q E r_log_bound : ℝ} (hE : 0 < E) (hQ : 0 < Q) (hP : 0 ≤ P) (hlg : 0 ≤ r_log_bound)
    (h : E * n ≤ -z) : n * P / Q * r_log_bound ≤ -(z * P / (E * Q)) * r_log_bound := by
  have e1 : n * P / Q = (E * n) * P / (E * Q) := by
    field_simp
  rw [e1, show -(z * P / (E * Q)) = (-z) * P / (E * Q) by ring]
  gcongr

theorem finset_sum_coe_ereal {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem morphism_nonzero {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ω : ⋀[K]^g Ω[K⁄L]} {I : FractionalIdeal (𝓞 L)⁰ L} (hI : (I : Set L) = integral_form_conductor_set L (𝓞 L) ω) :
    ω ≠ 0 := by
  rintro rfl
  have huniv : ∀ b : L, b ∈ I := by
    intro b
    have hb : b ∈ (I : Set L) := by
      rw [hI]
      intro O _ _
      rw [smul_zero]
      exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
    exact hb
  obtain ⟨a, ha, hint⟩ := I.isFractional
  have ha0 : algebraMap (𝓞 L) L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 (nonZeroDivisors.ne_zero ha)
  apply RingOfIntegers.not_isField L
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {r} hr => ?_⟩
  have hr0 : algebraMap (𝓞 L) L r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hr
  obtain ⟨t, ht⟩ := hint ((algebraMap (𝓞 L) L (a * r))⁻¹) (huniv _)
  refine ⟨t, IsFractionRing.injective (𝓞 L) L ?_⟩
  rw [map_mul, ht, Algebra.smul_def, map_mul, map_one]
  field_simp

theorem valuation_bound_from_height {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) {L₁ K₁ L₄ field_data_2 : Type} [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁]
    [Algebra L₁ K₁] [Algebra K K₁] [Field L₄] [NumberField L₄] [Field field_data_2] [Algebra L L₄] [Algebra L₁ L₄]
    [Algebra L₄ field_data_2] [Algebra K field_data_2] [Algebra K₁ field_data_2] [Algebra L₁ field_data_2] [IsScalarTower L L₁ L₄]
    [IsScalarTower L₁ L₄ field_data_2] [IsScalarTower L₁ K₁ field_data_2] [IsScalarTower K K₁ field_data_2]
    (h_det_bound : kaehler_differential_exterior_power_span_valuation_height_one_bounds_2) (complex_sign_to_zmod2 : valuation_subring_fractional_approximation_valuation_height_one_bounds_3)
    (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (I : FractionalIdeal (𝓞 L₁)⁰ L₁) (O₁ : Subalgebra (𝓞 L₁) K₁) (compatible_point : Subalgebra (𝓞 L₄) field_data_2) (T : Fin g → K₁)
    (hw₁ : compatible_valuations w w₁) (hw₄ : compatible_valuations w₁ w₄) (hT : smooth_frame_structure w₁ O₁ T)
    (hT₄ : smooth_frame_structure w₄ compatible_point (algebraMap K₁ field_data_2 ∘ T)) (hsub : ∀ x ∈ O₁, algebraMap K₁ field_data_2 x ∈ compatible_point)
    (h_base_case : ∀ c : L₁, c ≠ 0 → differential_form_generated_by L₁ O₁ (algebraMap L₁ K₁ c • m.canonical_kahler_generator L₁ K₁) →
      FractionalIdeal.count L₁ w₁ I ≤ valuation_log_gaussian_theta_transformations w₁ c)
    (kernel_nonzero : m.canonical_kahler_generator L₄ field_data_2 ≠ 0) :
    ∀ t ∈ m.height_value_set w w₄ (valuation_subring_of_field_extension compatible_point hT₄.smooth.1), local_weight_for_ideal w w₁ I ≤ t := by
  classical
  choose A hA using fun j : Fin g =>
    derivation_adjoin_decomposition (L := L₁) (O₁ : Set K₁) hT.smooth.1 T hT.span (algebraMap K K₁ (m.coord j : K))
  have h_open_preimage : m.canonical_kahler_generator L₁ K₁ = (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti K₁ g (fun i => KaehlerDifferential.D L₁ K₁ (T i)) := by
    unfold transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator
    simp_rw [hA]
    rw [exterior_power_matrix_det, smul_smul]
  have h_kahler_diff : ∀ j, KaehlerDifferential.D L₄ field_data_2 (algebraMap K field_data_2 (m.coord j : K)) =
      ∑ i, algebraMap K₁ field_data_2 (A j i) • KaehlerDifferential.D L₄ field_data_2 (algebraMap K₁ field_data_2 (T i)) := by
    intro j
    rw [IsScalarTower.algebraMap_apply K K₁ field_data_2]
    exact kaehler_differential_base_change_valuation_height_one_bounds T _ (A j) (hA j)
  have h_kahler_gen_2 : m.canonical_kahler_generator L₄ field_data_2 = algebraMap K₁ field_data_2 (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti field_data_2 g (fun i => KaehlerDifferential.D L₄ field_data_2 ((algebraMap K₁ field_data_2 ∘ T) i)) := by
    unfold transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator
    simp_rw [h_kahler_diff]
    rw [exterior_power_matrix_det, smul_smul, IsScalarTower.algebraMap_apply K K₁ field_data_2 (m.coeff : K), map_mul,
      RingHom.map_det]
    rfl
  set h₁ := algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det with h1_def
  set W := exteriorPower.ιMulti field_data_2 g (fun i => KaehlerDifferential.D L₄ field_data_2 ((algebraMap K₁ field_data_2 ∘ T) i))
  have hW : W ≠ 0 := fun h => kernel_nonzero (by rw [h_kahler_gen_2, h, smul_zero])
  have hh₁ : algebraMap K₁ field_data_2 h₁ ≠ 0 := fun h => kernel_nonzero (by rw [h_kahler_gen_2, h, zero_smul])
  have h1_ne_zero : h₁ ≠ 0 := fun h => hh₁ (by rw [h, map_zero])
  rintro t ⟨c, hc0, h_c_eq, rfl⟩
  have h_sign_zmod := complex_sign_to_zmod2 L₄ field_data_2 w₄ compatible_point hT₄.smooth hT₄.above
  obtain ⟨a, ha, heq⟩ := h_det_bound L₄ field_data_2 g (valuation_subring_of_field_extension compatible_point hT₄.smooth.1) (algebraMap K₁ field_data_2 ∘ T) hT₄.span
    (fun y hy => by
      obtain ⟨c', hc', h1, h2⟩ := h_sign_zmod y hy
      exact ⟨c', (map_ne_zero _).2 hc', h1, h2⟩) (algebraMap L₄ field_data_2 c) _ h_c_eq
  have hψ : algebraMap K₁ field_data_2 h₁ = algebraMap L₄ field_data_2 c * a := by
    have h0 : (algebraMap K₁ field_data_2 h₁ - algebraMap L₄ field_data_2 c * a) • W = 0 := by
      rw [sub_smul, mul_smul, ← heq, ← h_kahler_gen_2, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hW)
  obtain ⟨c₀, hc₀, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := complex_sign_to_zmod2 L₁ K₁ w₁ O₁ hT.smooth hT.above h₁ h1_ne_zero
  have hreg : differential_form_generated_by L₁ O₁ (algebraMap L₁ K₁ c₀⁻¹ • m.canonical_kahler_generator L₁ K₁) := by
    refine ⟨1, fun _ => h₁ / algebraMap L₁ K₁ c₀, fun _ => T, fun _ => ⟨integral_valued_implies_bounded_denominator, hT.mem⟩, ?_⟩
    rw [h_open_preimage, smul_smul, Fin.sum_univ_one, map_inv₀, div_eq_mul_inv, mul_comm]
  have h_factorization_13 := h_base_case c₀⁻¹ (inv_ne_zero hc₀) hreg
  rw [weight_inv] at h_factorization_13
  have corollary_Q : algebraMap L₁ L₄ c₀ ≠ 0 := (map_ne_zero _).2 hc₀
  have hmem : algebraMap L₄ field_data_2 (algebraMap L₁ L₄ c₀ / c) ∈ compatible_point := by
    have h2 := mul_mem (hsub _ norm_inv_two_rat_le_one) ha
    convert h2 using 1
    have h_c_sq_bound : algebraMap L₄ field_data_2 c ≠ 0 := (map_ne_zero _).2 hc0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hψ
      exact hh₁ hψ
    rw [map_div₀, ← IsScalarTower.algebraMap_apply L₁ L₄ field_data_2, IsScalarTower.algebraMap_apply L₁ K₁ field_data_2,
      map_div₀ (algebraMap K₁ field_data_2), hψ]
    field_simp
  have ratio_le_sum_cross := (hT₄.above _).1 hmem
  rw [valuation_le_one_iff_weight_nonneg _ (div_ne_zero corollary_Q hc0), div_eq_mul_inv, normalized_valuation_mul _ corollary_Q (inv_ne_zero hc0),
    weight_inv] at ratio_le_sum_cross
  obtain ⟨e, he, hmul⟩ := weight_scaling_under_compatible hw₄
  rw [hmul c₀ hc₀] at ratio_le_sum_cross
  have valuation_bound_submodule := abs_norm_ne_zero w
  have hP := abs_norm_weight_positive w
  have hQ : 0 < valuation_log_gaussian_theta_transformations w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) :=
    (valuation_lt_one_iff_weight_pos _ ((map_ne_zero _).2 valuation_bound_submodule)).1 ((hw₁ _).2 ((valuation_lt_one_iff_weight_pos w valuation_bound_submodule).2 hP))
  have nonvanishing_log_representation : 0 ≤ Real.log (Ideal.absNorm w.asIdeal) := by
    have hn : Ideal.absNorm w.asIdeal ≠ 0 := fun h => valuation_bound_submodule (by simp [h])
    exact Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
  have hz : e * FractionalIdeal.count L₁ w₁ I ≤ -valuation_log_gaussian_theta_transformations w₄ c := by nlinarith
  have h_coord : (e : ℝ) * FractionalIdeal.count L₁ w₁ I ≤ -(valuation_log_gaussian_theta_transformations w₄ c : ℝ) := by exact_mod_cast hz
  unfold local_weight_for_ideal local_height_contribution_gaussian_theta_transformations
  rw [IsScalarTower.algebraMap_apply L L₁ L₄, hmul _ ((map_ne_zero _).2 valuation_bound_submodule)]
  rw [Int.cast_mul]
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hQR : (0 : ℝ) < valuation_log_gaussian_theta_transformations w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) := by exact_mod_cast hQ
  have hPR : (0 : ℝ) < valuation_log_gaussian_theta_transformations w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast hP
  exact ratio_bounded_by_two heR hQR hPR.le nonvanishing_log_representation h_coord


theorem integral_power_in_subalgebra {L : Type} [Field L] [NumberField L] {L₄ field_data_2 : Type} [Field L₄]
    [NumberField L₄] [Field field_data_2] [Algebra L L₄] [Algebra L₄ field_data_2]
    (complex_sign_to_zmod2 : valuation_subring_fractional_approximation_valuation_height_one_bounds_3) (w : HeightOneSpectrum (𝓞 L)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (compatible_point : Subalgebra (𝓞 L₄) field_data_2) (hw₄ : compatible_valuations w w₄) (eval_homogeneous_scaling_integral_nullstellensatz : is_adic_ring_condition L₄ compatible_point)
    (h_valuation_iff : ∀ c : L₄, algebraMap L₄ field_data_2 c ∈ compatible_point ↔ w₄.valuation L₄ c ≤ 1) :
    ∀ x : field_data_2, ∃ k : ℕ, algebraMap L₄ field_data_2 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x ∈ compatible_point := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  obtain ⟨c, hc, hxc, -⟩ := complex_sign_to_zmod2 L₄ field_data_2 w₄ compatible_point eval_homogeneous_scaling_integral_nullstellensatz h_valuation_iff x hx
  obtain ⟨e, he, hmul⟩ := weight_scaling_under_compatible hw₄
  have valuation_bound_submodule := abs_norm_ne_zero w
  have ideal_power_membership : algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ≠ 0 := (map_ne_zero _).2 valuation_bound_submodule
  have hpo : 0 < valuation_log_gaussian_theta_transformations w₄ (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L)) := by
    rw [hmul _ valuation_bound_submodule]
    exact mul_pos he (abs_norm_weight_positive w)
  refine ⟨(-valuation_log_gaussian_theta_transformations w₄ c).toNat, ?_⟩
  set k := (-valuation_log_gaussian_theta_transformations w₄ c).toNat
  have hc' : algebraMap L₄ field_data_2 c ≠ 0 := (map_ne_zero _).2 hc
  have key : algebraMap L₄ field_data_2 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x =
      algebraMap L₄ field_data_2 (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ^ k * c) * (x / algebraMap L₄ field_data_2 c) := by
    rw [map_pow, map_mul]
    field_simp
  rw [key]
  refine mul_mem ?_ hxc
  rw [h_valuation_iff, valuation_le_one_iff_weight_nonneg _ (mul_ne_zero (pow_ne_zero _ ideal_power_membership) hc),
    normalized_valuation_mul _ (pow_ne_zero _ ideal_power_membership) hc, ← zpow_natCast, weight_zpow]
  have hk : -valuation_log_gaussian_theta_transformations w₄ c ≤ (k : ℤ) := Int.self_le_toNat _
  nlinarith

theorem main_theorem_assembly_valuation_height_one_bounds (homogeneous_poly_norm_bound_variety_ideal_tools : formally_smooth_valuation_extension) (hres : height_compatibility_under_extension_gaussian_theta_transformations_2) (independent_on_Z : local_height_lower_bound_via_extension)
    (hch : transcendence_basis_valuation_bound_valuation_height_one_bounds_3) (complex_sign_to_zmod2 : valuation_subring_fractional_approximation_valuation_height_one_bounds_3) (hsum : height_one_summable_bound_valuation_height_one_bounds_3) (hnorm : ideal_norm_height_one_decomposition)
    (hcomp : transcendence_basis_lift) (h_witness_46 : height_one_compatibility_tower) (h_base_case : differential_form_valuation_count_bound) (h_det_bound : kaehler_differential_exterior_power_span_valuation_height_one_bounds_2) :
    height_to_conductor_bound := by
  intro g L K _ _ _ _ m H halg hreg hstab
  obtain ⟨L₁, _, _, a, aeval_homogeneous_scaling_independence_valuation⟩ := hstab
  letI : Algebra L L₁ := a.toAlgebra
  obtain ⟨K₁, _, _, _, hK₁, product_valuation_bound_relation_valuation_construction⟩ := hcomp L K L₁ g (fun j => (m.coord j : K)) halg m.isTranscendenceBasis
  obtain ⟨I, hI0, s_param, h_bounded_growth_3⟩ := aeval_homogeneous_scaling_independence_valuation L₁ K₁ (RingHom.id L₁) hK₁
  obtain ⟨if_then_pick, generic_point_eq, hfin, hle⟩ := hnorm L L₁ I hI0
  have hloc : ∀ w, ((local_weight_for_ideal w (if_then_pick w) I : ℝ) : EReal) ≤ m.global_height_at_place w := by
    intro w
    apply independent_on_Z g L K m w
    intro L₃ _ _ _ K₃ _ _ _ _ _ _ w₃ hinj hadj hw₃
    obtain ⟨L₄, field_data_2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w₄, one_minus_s_sq, im_lower_bound_relaxation, h_alg_map_in_e, hc1⟩ :=
      h_witness_46 L K L₁ K₁ L₃ K₃ w (if_then_pick w) w₃ halg hK₁ hinj hadj (generic_point_eq w) hw₃
    obtain ⟨O₁, h_t1_prop_2, h_open_dense, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := h_base_case L₁ K₁ g (m.canonical_kahler_generator L₁ K₁) I hI0 s_param (if_then_pick w)
    obtain ⟨T, hT⟩ := hch L₁ K₁ g (if_then_pick w) O₁ _ product_valuation_bound_relation_valuation_construction h_t1_prop_2 h_open_dense
    obtain ⟨compatible_point, hT₄, hsub⟩ := homogeneous_poly_norm_bound_variety_ideal_tools L₁ K₁ g (if_then_pick w) O₁ T hT L₄ field_data_2 w₄ hc1 one_minus_s_sq
    have commuting_square_compat : commuting_square_compatible ((algebraMap L₁ L₄).comp a) (algebraMap L K) (algebraMap L₄ field_data_2) (algebraMap K field_data_2) := by
      rwa [show (algebraMap L₁ L₄).comp a = algebraMap L L₄ from (IsScalarTower.algebraMap_eq L L₁ L₄).symm]
    obtain ⟨h_homogeneous_exists, -, h_form_val, -⟩ := aeval_homogeneous_scaling_independence_valuation L₄ field_data_2 (algebraMap L₁ L₄) commuting_square_compat
    have kernel_nonzero := morphism_nonzero h_form_val
    obtain ⟨h_valuations_compat, h_result_7⟩ := hres g L K m w _ L₃ L₄ K₃ field_data_2 w₃ w₄ (valuation_subring_of_field_extension compatible_point hT₄.smooth.1) im_lower_bound_relaxation hT₄.above
      (valuation_bound_from_height m h_det_bound complex_sign_to_zmod2 w (if_then_pick w) w₄ I O₁ compatible_point T (generic_point_eq w) one_minus_s_sq hT hT₄ hsub homogeneous_poly_eval_bound_galois_valuation_analytic_structure kernel_nonzero)
    refine ⟨_, h_valuations_compat, ?_, h_result_7⟩
    have hw₄ : compatible_valuations w w₄ := fun c => by rw [IsScalarTower.algebraMap_apply L L₃ L₄, im_lower_bound_relaxation, hw₃]
    intro x
    obtain ⟨k, hk⟩ := integral_power_in_subalgebra complex_sign_to_zmod2 w w₄ compatible_point hw₄ hT₄.smooth hT₄.above (algebraMap K₃ field_data_2 x)
    refine ⟨k, ?_⟩
    rw [ValuationSubring.mem_comap, map_mul, IsScalarTower.algebraMap_apply L L₃ K₃,
      ← IsScalarTower.algebraMap_apply L₃ K₃ field_data_2, IsScalarTower.algebraMap_apply L₃ L₄ field_data_2,
      ← IsScalarTower.algebraMap_apply L L₃ L₄]
    exact hk
  have hS := hsum g L K m _ hfin hloc
  have gauss_theta_result : ∀ s, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s) =
      ((Real.log (m.embedding_weight_integral s).toReal / 2 : ℝ) : EReal) := by
    intro s
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
    congr 1
    ring
  have sum_swap_2 : ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s) =
      ((∑ s : L →+* ℂ, Real.log (m.embedding_weight_integral s).toReal / 2 : ℝ) : EReal) := by
    simp_rw [gauss_theta_result]
    exact (finset_sum_coe_ereal _ _).symm
  unfold transcendence_basis_data_gaussian_theta_transformations.adjusted_height
  rw [sum_swap_2]
  set A := ∑ s : L →+* ℂ, Real.log (m.embedding_weight_integral s).toReal / 2
  set S := ∑ᶠ w, local_weight_for_ideal w (if_then_pick w) I
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hd₁ : (0 : ℝ) < finrank ℚ L₁ := by exact_mod_cast Module.finrank_pos
  have finrank_eq_3 : -(S + A) ≤ finrank ℚ L * H := by
    have h2 := mul_le_mul_of_nonneg_left h_bounded_growth_3 hd.le
    have e1 : (finrank ℚ L : ℝ) * -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L₁ + A / finrank ℚ L) =
        -((finrank ℚ L : ℝ) / finrank ℚ L₁ * Real.log (FractionalIdeal.absNorm I)) - A := by
      field_simp
      ring
    linarith
  calc -(m.total_height_sum + (A : EReal)) ≤ -((S : EReal) + A) := EReal.neg_le_neg_iff.2 (add_le_add_left hS _)
    _ = ((-(S + A) : ℝ) : EReal) := by rw [EReal.coe_neg, EReal.coe_add]
    _ ≤ _ := EReal.coe_le_coe_iff.2 finrank_eq_3

end valuation_height_one_bounds

open valuation_height_one_bounds in
public theorem public_main_result_smooth_frame_approximation_height_bounds : valuation_height_one_bounds := fun homogeneous_poly_norm_bound_variety_ideal_tools hres independent_on_Z =>
  main_theorem_assembly_valuation_height_one_bounds homogeneous_poly_norm_bound_variety_ideal_tools hres independent_on_Z transcendence_basis_valuation_bound_valuation_height_one_bounds_2 valuation_subring_fractional_approximation_valuation_height_one_bounds_2 height_one_summable_bound_valuation_height_one_bounds_2 ideal_norm_height_one_decomposition_instance
    transcendence_basis_lift_main height_one_compatibility_tower_result differential_form_valuation_count_base_case kaehler_differential_exterior_power_span_valuation_height_one_bounds_3

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
