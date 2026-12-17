import Mathlib
import Proofs.normalized_log_height_2
import Proofs.adic_height_inequality
import Proofs.log_height_invariance
import Proofs.height_one_spectrum_transfer
import Proofs.adic_valuation_spectrum

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace elliptic_torsion_conjecture.G.valuation_conversion_and_ramification

open NumberField IsDedekindDomain WithZeroMulInt

noncomputable section

theorem toNNReal_congr_base {b b' : NNReal} (h : b = b') (hb : b ≠ 0) (hb' : b' ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hb m = toNNReal hb' m := by
  subst h; rfl

theorem toNNReal_pow_2 {b : NNReal} (hb : b ≠ 0) {f : ℕ} (hf : f ≠ 0) (hbf : b ^ f ≠ 0)
    (m : WithZero (Multiplicative ℤ)) : toNNReal hbf m = toNNReal hb m ^ f := by
  by_cases hm : m = 0
  · rw [toNNReal_pos_apply hbf hm, toNNReal_pos_apply hb hm, zero_pow hf]
  · rw [toNNReal_neg_apply hbf hm, toNNReal_neg_apply hb hm, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]

section section_name_67

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem ramification_norm_relation (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] :
    0 < v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal ∧
    (Ideal.absNorm w.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ v.asIdeal.inertiaDeg' w.asIdeal ∧
    ∀ x : E, Core.adic_abv_on_spectrum w (algebraMap E F x) =
      Core.adic_abv_on_spectrum v x ^ (v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal) := by
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  have hN : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDeg' w.asIdeal :=
    Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  have hf : v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 := by
    intro h0
    have h1 := HeightOneSpectrum.one_lt_absNorm w
    rw [hN, h0, pow_zero] at h1
    exact lt_irrefl _ h1
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero he hf), by exact_mod_cast hN, fun x => ?_⟩
  have h_n_inl : (Ideal.absNorm w.asIdeal : NNReal) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    exact_mod_cast hN
  show (NumberField.HeightOneSpectrum.adicAbv F w (algebraMap E F x)) =
    (NumberField.HeightOneSpectrum.adicAbv E v x) ^ _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NumberField.HeightOneSpectrum.adicAbv_def,
    ← HeightOneSpectrum.valuation_liesOver F v w x, map_pow]
  have key : ∀ m : WithZero (Multiplicative ℤ), toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) m =
      toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) m ^ v.asIdeal.inertiaDeg' w.asIdeal := by
    intro m
    have hbf : (Ideal.absNorm v.asIdeal : NNReal) ^ v.asIdeal.inertiaDeg' w.asIdeal ≠ 0 :=
      h_n_inl ▸ NumberField.HeightOneSpectrum.absNorm_ne_zero w
    rw [toNNReal_congr_base h_n_inl _ hbf]
    exact toNNReal_pow_2 (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hf hbf m
  rw [key]
  push_cast
  rw [← pow_mul, mul_comm]

end section_name_67


theorem toNNReal_eq_base_pow_log {b : NNReal} (hb : b ≠ 0) {x : WithZero (Multiplicative ℤ)}
    (hx : x ≠ 0) : toNNReal hb x = b ^ WithZero.log x := by
  rw [toNNReal_neg_apply hb hx]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rfl

open Classical in
def valuation_to_addValuation {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    WithTop ℤ :=
  if x = 0 then ⊤ else ((-WithZero.log (v x) : ℤ) : WithTop ℤ)

theorem addValuation_nonzero {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x ≠ 0) : valuation_to_addValuation v x = ((-WithZero.log (v x) : ℤ) : WithTop ℤ) := by
  simp [valuation_to_addValuation, hx]

theorem addValuation_zero {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K}
    (hx : x = 0) : valuation_to_addValuation v x = ⊤ := by
  simp [valuation_to_addValuation, hx]

def multiplicative_to_additive_valuation {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) :
    AddValuation K (WithTop ℤ) :=
  AddValuation.of (valuation_to_addValuation v) (addValuation_zero v rfl) (by simp [valuation_to_addValuation])
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [addValuation_zero]
      by_cases hy : y = 0
      · subst hy; simp [addValuation_zero]
      by_cases hxy : x + y = 0
      · rw [addValuation_zero v hxy]; exact le_top
      have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
      have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
      have v_sum_ne_zero : v (x + y) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxy
      rw [addValuation_nonzero v hx, addValuation_nonzero v hy, addValuation_nonzero v hxy]
      have hm := v.map_add x y
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v y) := (WithZero.log_le_log v_sum_ne_zero hvy).mpr hm
        exact min_le_of_right_le (WithTop.coe_le_coe.mpr (neg_le_neg h1))
      · rw [max_eq_left h] at hm
        have h1 : WithZero.log (v (x + y)) ≤ WithZero.log (v x) := (WithZero.log_le_log v_sum_ne_zero hvx).mpr hm
        exact min_le_of_left_le (WithTop.coe_le_coe.mpr (neg_le_neg h1)))
    (by
      intro x y
      by_cases hx : x = 0
      · subst hx; simp [addValuation_zero]
      by_cases hy : y = 0
      · subst hy; simp [addValuation_zero]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      rw [addValuation_nonzero v hx, addValuation_nonzero v hy, addValuation_nonzero v hxy, v.map_mul,
        WithZero.log_mul ((Valuation.ne_zero_iff v).mpr hx) ((Valuation.ne_zero_iff v).mpr hy),
        neg_add, WithTop.coe_add])

theorem valuation_int_val_eq_normalized_val {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) (x : K) :
    multiplicative_to_additive_valuation v x = valuation_to_addValuation v x := rfl

section h_section_16

variable {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra E F]

theorem height_one_val_lt_one_iff_mem_ideal (v : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    Core.adic_abv_on_spectrum v (algebraMap (𝓞 E) E r) < 1 ↔ r ∈ v.asIdeal := by
  show (NumberField.HeightOneSpectrum.adicAbv E v) _ < 1 ↔ _
  unfold NumberField.HeightOneSpectrum.adicAbv
  exact HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) r

theorem lies_over_from_valuation_power_relation (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ)
    (hc : 0 < c) (h : ∀ x : E, Core.adic_abv_on_spectrum w (algebraMap E F x) = Core.adic_abv_on_spectrum v x ^ c) :
    w.asIdeal.LiesOver v.asIdeal := by
  constructor
  ext r
  show r ∈ v.asIdeal ↔ algebraMap (𝓞 E) (𝓞 F) r ∈ w.asIdeal
  rw [← height_one_val_lt_one_iff_mem_ideal v r, ← height_one_val_lt_one_iff_mem_ideal w, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 E) E F, h]
  exact (pow_lt_one_iff_of_nonneg (by positivity) hc.ne').symm

theorem height_one_val_eq_abs_norm_pow (v : HeightOneSpectrum (𝓞 E)) (x : E) (k : ℤ)
    (hk : multiplicative_to_additive_valuation (v.valuation E) x = (k : WithTop ℤ)) :
    Core.adic_abv_on_spectrum v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  by_cases hx : x = 0
  · rw [valuation_int_val_eq_normalized_val, show valuation_to_addValuation (v.valuation E) x = ⊤ from if_pos hx] at hk
    exact absurd hk.symm WithTop.coe_ne_top
  rw [valuation_int_val_eq_normalized_val, addValuation_nonzero _ hx, WithTop.coe_inj] at hk
  have hvx : v.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  show (NumberField.HeightOneSpectrum.adicAbv E v x) = _
  rw [NumberField.HeightOneSpectrum.adicAbv_def, toNNReal_eq_base_pow_log _ hvx, ← hk, neg_neg,
    NNReal.coe_zpow]
  rfl

end h_section_16

end

end elliptic_torsion_conjecture.G.valuation_conversion_and_ramification

namespace elliptic_torsion_conjecture.G

open NumberField IsDedekindDomain

theorem dual_valuation_lifting_height_bounds_and_derivations : dual_valuation_lifting_dual_space_heights := by
  intro E F _ _ _ _ φ w
  letI : Algebra E F := φ.toAlgebra
  haveI := w.isPrime
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let kronecker_delta_index : HeightOneSpectrum (𝓞 E) :=
    { asIdeal := w.asIdeal.under (𝓞 E)
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := Ideal.comap_ne_bot_of_integral_mem hy0 hy (Algebra.IsIntegral.isIntegral y) }
  haveI : w.asIdeal.LiesOver kronecker_delta_index.asIdeal := Ideal.over_under w.asIdeal
  obtain ⟨hc, -, hx⟩ := valuation_conversion_and_ramification.ramification_norm_relation kronecker_delta_index w
  exact ⟨kronecker_delta_index, _, hc, hx⟩

theorem dual_valuation_existence_height_bounds_and_derivations : valuation_extension_kahler_2 := by
  intro E F _ _ _ _ φ v
  letI : Algebra E F := φ.toAlgebra
  haveI := v.isMaximal
  obtain ⟨Q, hQ, h_lies_over_3⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
  let w : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := h_lies_over_3
  obtain ⟨hc, -, hx⟩ := valuation_conversion_and_ramification.ramification_norm_relation v w
  exact ⟨w, _, hc, hx⟩

theorem valuation_power_relation_implies_additive_valuation_height_bounds_and_derivations_2 : valuation_power_relation_implies_additive_valuation_height_bounds_and_derivations_3 := by
  intro E F _ _ _ _ φ v w c hc h
  letI : Algebra E F := φ.toAlgebra
  haveI : w.asIdeal.LiesOver v.asIdeal := valuation_conversion_and_ramification.lies_over_from_valuation_power_relation v w c hc h
  have he : v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨valuation_conversion_and_ramification.multiplicative_to_additive_valuation (v.valuation E), valuation_conversion_and_ramification.multiplicative_to_additive_valuation (w.valuation F),
    v.asIdeal.ramificationIdx' w.asIdeal, Nat.pos_of_ne_zero he, fun x => ?_,
    valuation_conversion_and_ramification.height_one_val_eq_abs_norm_pow v, valuation_conversion_and_ramification.height_one_val_eq_abs_norm_pow w⟩
  rw [valuation_conversion_and_ramification.valuation_int_val_eq_normalized_val, valuation_conversion_and_ramification.valuation_int_val_eq_normalized_val]
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, valuation_conversion_and_ramification.addValuation_zero _ rfl, valuation_conversion_and_ramification.addValuation_zero _ rfl]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [hn, succ_nsmul, WithTop.add_top]
  have h_phi_eval_eq : φ x ≠ 0 := (map_ne_zero φ).mpr hx
  rw [valuation_conversion_and_ramification.addValuation_nonzero _ hx, valuation_conversion_and_ramification.addValuation_nonzero _ h_phi_eval_eq]
  change _ = _ • (((-WithZero.log (v.valuation E x) : ℤ)) : WithTop ℤ)
  rw [show φ x = algebraMap E F x from rfl, ← HeightOneSpectrum.valuation_liesOver F v w x,
    WithZero.log_pow, ← WithTop.coe_nsmul, smul_neg]

end elliptic_torsion_conjecture.G

namespace elliptic_torsion_conjecture.G

open NumberField IsDedekindDomain

theorem height_ratio_bound_under_ring_hom_height_bounds_and_derivations_2 : height_ratio_bound_under_ring_hom_height_bounds_and_derivations_3 := by
  classical
  intro E F _ _ _ _ φ t height_of_finite_family_nonneg flat_subproperty_from_valuation_separation
  have phi_t_ne_zero : φ t ≠ 0 := (map_ne_zero φ).mpr height_of_finite_family_nonneg
  have phi_ne_one : φ t ≠ 1 := fun h => flat_subproperty_from_valuation_separation (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨-, zero_locus_property, hSE, hE⟩ := mahler_measure_nonneg_formula_holds E t height_of_finite_family_nonneg flat_subproperty_from_valuation_separation
  obtain ⟨-, derivation_frame_existence, h_finite_dim_field, hF⟩ := mahler_measure_nonneg_formula_holds F (φ t) phi_t_ne_zero phi_ne_one
  have d_le_e : (Module.finrank ℚ E : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ E); positivity
  have h_g_bound_2 : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    have := (Module.finrank_pos : 0 < Module.finrank ℚ F); positivity
  rw [hE, hF, mul_div_cancel₀ _ d_le_e, mul_div_cancel₀ _ h_g_bound_2]
  letI : Algebra E F := φ.toAlgebra
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ v : HeightOneSpectrum (𝓞 E), ∃ w : HeightOneSpectrum (𝓞 F),
      w.asIdeal.LiesOver v.asIdeal := by
    intro v
    haveI := v.isMaximal
    obtain ⟨Q, hQ, h_lies_over_3⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) v.asIdeal
    exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, h_lies_over_3⟩
  choose up homogeneous_poly_norm_bound_variety_ideal_tools using homogeneous_poly_norm_bound_variety_ideal_tools
  have inj : Function.Injective up := by
    intro v v' h_mul_self_sqrt
    have h1 := (homogeneous_poly_norm_bound_variety_ideal_tools v).over
    have h2 := (homogeneous_poly_norm_bound_variety_ideal_tools v').over
    rw [h_mul_self_sqrt] at h1
    exact HeightOneSpectrum.ext (h1.trans h2.symm)
  have hN1 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)),
      (1 : ℝ) ≤ (Ideal.absNorm u.asIdeal : ℝ) := fun u => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u).le
  have height_one_spectrum_bound_2 : ∀ {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K)) (x : K),
      u.valuation K x = 1 ↔ Core.adic_abv_on_spectrum u x = 1 := fun u x => ((height_one_spectrum_valuation_properties_holds _ u).1 x).symm
  calc ∑ v ∈ zero_locus_property, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ zero_locus_property, Real.log (Ideal.absNorm (up v).asIdeal : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        haveI := homogeneous_poly_norm_bound_variety_ideal_tools v
        obtain ⟨hc, hNN, -⟩ := valuation_conversion_and_ramification.ramification_norm_relation v (up v)
        have hf : v.asIdeal.inertiaDeg' (up v).asIdeal ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc; exact lt_irrefl _ hc
        rw [hNN]
        exact Real.log_le_log (by linarith [hN1 v]) (le_self_pow₀ (hN1 v) hf)
    _ = ∑ w ∈ zero_locus_property.image up, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ h => inj h)]
    _ ≤ ∑ w ∈ derivation_frame_existence, Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro w hw
          obtain ⟨v, ratio_le_sum_cross, rfl⟩ := Finset.mem_image.mp hw
          haveI := homogeneous_poly_norm_bound_variety_ideal_tools v
          obtain ⟨hc, -, hx⟩ := valuation_conversion_and_ramification.ramification_norm_relation v (up v)
          have ht_result := (hSE v).mp ratio_le_sum_cross
          refine (h_finite_dim_field (up v)).mpr ?_
          have key : ∀ x : E, (up v).valuation F (φ x) ≠ 1 ↔ v.valuation E x ≠ 1 := by
            intro x
            rw [Ne, Ne, height_one_spectrum_bound_2, height_one_spectrum_bound_2, show φ x = algebraMap E F x from rfl, hx,
              pow_eq_one_iff_of_nonneg (by positivity) hc.ne']
          rw [show (1 : F) - φ t = φ (1 - t) by rw [map_sub, map_one], key, key]
          exact ht_result
        · intro w _ _
          exact Real.log_nonneg (hN1 w)

end elliptic_torsion_conjecture.G
