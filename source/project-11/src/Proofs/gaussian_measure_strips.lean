import Proofs.tower_equidistribution_conjectures
import Proofs.gaussian_product_density

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (sieve_parameter_conditions product_gaussian_measure alg_hom_rename)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (tree_node_tree_pullback_submodule)

section section_name_18
variable {v : ℝ≥0}

private theorem gaussian_pdf_monotone_decreasing {u u' : ℝ} (hu : 0 ≤ u) (h : u ≤ u') :
    gaussianPDFReal 0 v u' ≤ gaussianPDFReal 0 v u := by
  simp only [gaussianPDFReal, sub_zero]
  gcongr

private theorem gaussian_pdf_max_at_zero (u : ℝ) : gaussianPDFReal 0 v u ≤ gaussianPDFReal 0 v 0 := by
  simp only [gaussianPDFReal, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

private theorem gaussian_measure_lower_bound (boolean_component_weight : v ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) {c : ℝ}
    (h : ∀ x ∈ s, c ≤ gaussianPDFReal 0 v x) :
    ENNReal.ofReal c * volume s ≤ gaussianReal 0 v s := by
  rw [gaussianReal_apply 0 boolean_component_weight, ← setLIntegral_const]
  exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (h x hx)

private theorem gaussian_measure_upper_bound (boolean_component_weight : v ≠ 0) {s : Set ℝ} {c : ℝ}
    (h : ∀ x ∈ s, gaussianPDFReal 0 v x ≤ c) :
    gaussianReal 0 v s ≤ ENNReal.ofReal c * volume s := by
  rw [gaussianReal_apply 0 boolean_component_weight, ← setLIntegral_const]
  exact setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (h x hx)

private theorem gaussian_product_strip_lower_bound (boolean_component_weight : v ≠ 0) {A Δ R : ℝ} (reduction_coordinate_height_dichotomy : 6 ≤ Δ) (hA : Δ ≤ A) (hR : 2 * Δ ≤ R) :
    ENNReal.ofReal ((Δ - 6) * gaussianPDFReal 0 v A * (Δ * gaussianPDFReal 0 v (2 * Δ))) ≤
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧
        q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ Δ + 6 ≤ A + Δ - q.1 ∧ A + Δ - q.1 < 2 * Δ} := by
  have hS : MeasurableSet {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧
      q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ Δ + 6 ≤ A + Δ - q.1 ∧ A + Δ - q.1 < 2 * Δ} := by
    measurability
  rw [Measure.prod_apply hS]
  have cone_witt_cond : ∀ z ∈ Set.Ioc (A - Δ) (A - 6),
      ENNReal.ofReal (Δ * gaussianPDFReal 0 v (2 * Δ)) ≤ gaussianReal 0 v (Prod.mk z ⁻¹'
        {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧ q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧
          Δ + 6 ≤ A + Δ - q.1 ∧ A + Δ - q.1 < 2 * Δ}) := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hz
    refine le_trans ?_ (measure_mono (s := Set.Ico (A - z) (A + Δ - z)) ?_)
    · have h := gaussian_measure_lower_bound boolean_component_weight measurableSet_Ico (s := Set.Ico (A - z) (A + Δ - z))
        (c := gaussianPDFReal 0 v (2 * Δ))
        fun x hx => gaussian_pdf_monotone_decreasing (by linarith [hx.1]) (by linarith [hx.2])
      rw [Real.volume_Ico, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)] at h
      convert h using 2
      ring
    · intro x hx
      obtain ⟨hx₁, hx₂⟩ := hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have ideal_restriction_norm_bound : ENNReal.ofReal ((Δ - 6) * gaussianPDFReal 0 v A) ≤
      gaussianReal 0 v (Set.Ioc (A - Δ) (A - 6)) := by
    have h := gaussian_measure_lower_bound boolean_component_weight measurableSet_Ioc (s := Set.Ioc (A - Δ) (A - 6))
      (c := gaussianPDFReal 0 v A) fun x hx => gaussian_pdf_monotone_decreasing (by linarith [hx.1]) (by linarith [hx.2])
    rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)] at h
    convert h using 2
    ring
  calc ENNReal.ofReal ((Δ - 6) * gaussianPDFReal 0 v A * (Δ * gaussianPDFReal 0 v (2 * Δ)))
      = ENNReal.ofReal (Δ * gaussianPDFReal 0 v (2 * Δ)) *
          ENNReal.ofReal ((Δ - 6) * gaussianPDFReal 0 v A) := by
        rw [← ENNReal.ofReal_mul (by have := gaussianPDFReal_nonneg 0 v (2 * Δ); positivity),
          mul_comm]
    _ ≤ ENNReal.ofReal (Δ * gaussianPDFReal 0 v (2 * Δ)) *
          gaussianReal 0 v (Set.Ioc (A - Δ) (A - 6)) := by gcongr
    _ = ∫⁻ _ in Set.Ioc (A - Δ) (A - 6), ENNReal.ofReal (Δ * gaussianPDFReal 0 v (2 * Δ))
          ∂gaussianReal 0 v := (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc cone_witt_cond
    _ ≤ _ := setLIntegral_le_lintegral _ _

private theorem gaussian_product_strip_upper_bound (boolean_component_weight : v ≠ 0) {A Δ R k : ℝ} (hΔ : 0 ≤ Δ) (hc : 0 ≤ A - Δ - 6 - k) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)) {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧
        q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ A + Δ - q.1 - k ∈ Set.Icc Δ (2 * Δ + 6)} ≤
      ENNReal.ofReal ((Δ + 6) * gaussianPDFReal 0 v (A - Δ - 6 - k) *
        (Δ * gaussianPDFReal 0 v 0)) := by
  have hS : MeasurableSet {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧
      q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ A + Δ - q.1 - k ∈ Set.Icc Δ (2 * Δ + 6)} := by
    measurability
  rw [Measure.prod_apply hS]
  have cone_witt_cond : ∀ z, gaussianReal 0 v (Prod.mk z ⁻¹' {q : ℝ × ℝ | A ≤ q.1 + q.2 ∧
      q.1 + q.2 < A + Δ ∧ 0 ≤ q.2 ∧ q.2 < R ∧ A + Δ - q.1 - k ∈ Set.Icc Δ (2 * Δ + 6)}) ≤
      (Set.Icc (A - Δ - 6 - k) (A - k)).indicator
        (fun _ => ENNReal.ofReal (Δ * gaussianPDFReal 0 v 0)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc (A - Δ - 6 - k) (A - k)
    · rw [Set.indicator_of_mem hz]
      refine (measure_mono (t := Set.Icc (A - z) (A - z + Δ)) ?_).trans ?_
      · intro x hx
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
      · refine (gaussian_measure_upper_bound boolean_component_weight (c := gaussianPDFReal 0 v 0)
          fun x _ => gaussian_pdf_max_at_zero x).trans ?_
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        apply le_of_eq
        congr 1
        ring
    · rw [Set.indicator_of_notMem hz]
      refine (measure_mono_null (fun x hx => ?_) measure_empty).le
      exfalso
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc] at hx
      exact hz ⟨by linarith [hx.2.2.2.2.2], by linarith [hx.2.2.2.2.1]⟩
  have bound_monotone_exponent : gaussianReal 0 v (Set.Icc (A - Δ - 6 - k) (A - k)) ≤
      ENNReal.ofReal ((Δ + 6) * gaussianPDFReal 0 v (A - Δ - 6 - k)) := by
    refine (gaussian_measure_upper_bound boolean_component_weight (c := gaussianPDFReal 0 v (A - Δ - 6 - k))
      fun x hx => gaussian_pdf_monotone_decreasing hc hx.1).trans ?_
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    apply le_of_eq
    congr 1
    ring
  calc _ ≤ ∫⁻ z, (Set.Icc (A - Δ - 6 - k) (A - k)).indicator
          (fun _ => ENNReal.ofReal (Δ * gaussianPDFReal 0 v 0)) z ∂gaussianReal 0 v :=
        lintegral_mono cone_witt_cond
    _ = ENNReal.ofReal (Δ * gaussianPDFReal 0 v 0) *
          gaussianReal 0 v (Set.Icc (A - Δ - 6 - k) (A - k)) :=
        lintegral_indicator_const measurableSet_Icc _
    _ ≤ ENNReal.ofReal (Δ * gaussianPDFReal 0 v 0) *
          ENNReal.ofReal ((Δ + 6) * gaussianPDFReal 0 v (A - Δ - 6 - k)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by have := gaussianPDFReal_nonneg 0 v 0; positivity), mul_comm]

private theorem gaussian_strip_ratio_exp_bound {A N Δ b : ℝ} (hb : 1 ≤ b) (boolean_component_weight : 0 < (v : ℝ))
    (h80 : 80 * b ≤ Δ) (delta_le_n : Δ ≤ N) (hAN : 8 * b * (A * N) ≤ v) :
    (Δ + 6) * gaussianPDFReal 0 v (A - 2 * N) * (Δ * gaussianPDFReal 0 v 0) ≤
      Real.exp (1 / (2 * b)) *
        ((Δ - 6) * gaussianPDFReal 0 v A * (Δ * gaussianPDFReal 0 v (2 * Δ))) := by
  have hΔ : 0 ≤ Δ := by linarith
  have reduction_coordinate_height_dichotomy : 0 ≤ Δ - 6 := by linarith
  have h₁ : Δ + 6 ≤ Real.exp (1 / (4 * b)) * (Δ - 6) := by
    have h12 : 12 ≤ (Δ - 6) / (4 * b) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / (4 * b))) reduction_coordinate_height_dichotomy
    have : (1 / (4 * b) + 1) * (Δ - 6) = (Δ - 6) / (4 * b) + (Δ - 6) := by ring
    linarith
  have h₂ : Real.exp (-(A - 2 * N) ^ 2 / (2 * v)) ≤ Real.exp (1 / (4 * b)) *
      (Real.exp (-A ^ 2 / (2 * v)) * Real.exp (-(2 * Δ) ^ 2 / (2 * v))) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hsq : Δ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hΔ delta_le_n 2
    have key : (4 * (A * N) - 4 * N ^ 2 + 4 * Δ ^ 2) / (2 * v) ≤ 1 / (4 * b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ b)]
    have e : -(A - 2 * N) ^ 2 / (2 * v) = (4 * (A * N) - 4 * N ^ 2 + 4 * Δ ^ 2) / (2 * v) +
        (-A ^ 2 / (2 * v) + -(2 * Δ) ^ 2 / (2 * v)) := by
      field_simp
      ring
    rw [e]
    linarith
  have exp_nilpotent_intertiner : Real.exp (1 / (2 * b)) = Real.exp (1 / (4 * b)) * Real.exp (1 / (4 * b)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hg : ∀ u, gaussianPDFReal 0 v u =
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-u ^ 2 / (2 * v)) := fun u => by
    rw [gaussianPDFReal, sub_zero]
  have h0 : Real.exp (-(0 : ℝ) ^ 2 / (2 * v)) = 1 := by simp
  rw [hg, hg, hg, hg, h0, exp_nilpotent_intertiner]
  have hC : 0 ≤ (√(2 * Real.pi * v))⁻¹ := by positivity
  calc (Δ + 6) * ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(A - 2 * N) ^ 2 / (2 * v))) *
        (Δ * ((√(2 * Real.pi * v))⁻¹ * 1))
      = ((√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹ * Δ) *
          ((Δ + 6) * Real.exp (-(A - 2 * N) ^ 2 / (2 * v))) := by ring
    _ ≤ ((√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹ * Δ) *
          ((Real.exp (1 / (4 * b)) * (Δ - 6)) * (Real.exp (1 / (4 * b)) *
            (Real.exp (-A ^ 2 / (2 * v)) * Real.exp (-(2 * Δ) ^ 2 / (2 * v))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le reduction_coordinate_height_dichotomy)) (by positivity)
    _ = _ := by ring

private theorem gaussian_pdf_scaled_lower_bound {A Δ σ m d i : ℝ} (hσ : 0 < σ) (hi : 1 ≤ i)
    (boolean_component_weight : (v : ℝ) = i * σ ^ 2) (hA : A = m * σ) (hd : d = Δ / σ) (h80 : 80 ≤ Δ)
    (h_scale_bound_2 : 192 * Δ ≤ σ) :
    Real.exp (-m ^ 2 / (2 * i)) * d ^ 2 / (8 * i) ≤
      (Δ - 6) * gaussianPDFReal 0 v A * (Δ * gaussianPDFReal 0 v (2 * Δ)) := by
  have hg : ∀ u, gaussianPDFReal 0 v u =
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-u ^ 2 / (2 * v)) := fun u => by
    rw [gaussianPDFReal, sub_zero]
  have intro_hypothesis_4 : (√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹ = (2 * Real.pi * (i * σ ^ 2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), boolean_component_weight]
  have eA : Real.exp (-A ^ 2 / (2 * v)) = Real.exp (-m ^ 2 / (2 * i)) := by
    congr 1
    rw [boolean_component_weight, hA]
    field_simp
  have ht := Real.add_one_le_exp (-(2 * Δ) ^ 2 / (2 * v))
  have h_j_bound_2 : (2 * Δ) ^ 2 / (2 * v) ≤ 1 / 1000 := by
    rw [boolean_component_weight, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 192 * Δ) h_scale_bound_2 2,
      mul_le_mul_of_nonneg_right hi (sq_nonneg σ)]
  have implies_euclidean_plane : 999 / 1000 ≤ Real.exp (-(2 * Δ) ^ 2 / (2 * v)) := by
    rw [neg_div] at ht ⊢
    linarith
  have key : 2 * Real.pi * Δ ≤ 8 * (Δ - 6) * Real.exp (-(2 * Δ) ^ 2 / (2 * v)) := by
    nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left implies_euclidean_plane (by linarith : (0 : ℝ) ≤ Δ - 6),
      mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by linarith : (0 : ℝ) ≤ Δ)]
  rw [hg, hg, eA]
  calc Real.exp (-m ^ 2 / (2 * i)) * d ^ 2 / (8 * i)
      = Real.exp (-m ^ 2 / (2 * i)) * (Δ ^ 2 / (8 * i * σ ^ 2)) := by
        rw [hd]
        field_simp
    _ ≤ Real.exp (-m ^ 2 / (2 * i)) *
          (Δ * (Δ - 6) * Real.exp (-(2 * Δ) ^ 2 / (2 * v)) / (2 * Real.pi * (i * σ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left key
          (by positivity : (0 : ℝ) ≤ Δ * i * σ ^ 2)]
    _ = _ := by
        rw [div_eq_mul_inv _ (2 * Real.pi * (i * σ ^ 2)), ← intro_hypothesis_4]
        ring

end section_name_18

private theorem product_gaussian_measure_factorization {B : Type} [Fintype B] (j : B → ℕ) (κ : ℝ) (S : B → Set (ℝ × ℝ)) :
    (product_gaussian_measure j κ).real (Set.univ.pi S) = ∏ β, ((gaussianReal 0 ((j β + 1) * κ).toNNReal).prod
      (gaussianReal 0 ((j β + 1) * κ).toNNReal)).real (S β) := by
  rw [measureReal_def, product_gaussian_measure, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private theorem probability_strip_intersection_characterization (P : sieve_parameter_conditions) {B : Type} (Q : B → ℝ → Prop) :
    P.band_bounded_set ∩ {ω : entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.growth_parameters B | ∀ β, Q β (P.y ω β)} =
      Set.univ.pi fun β => {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧
        q.2 < P.R ∧ Q β (P.A + P.Δ - q.1)} := by
  ext ω
  simp only [sieve_parameter_conditions.band_bounded_set, sieve_parameter_conditions.band_set, entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.psi_beta, sieve_parameter_conditions.y, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_univ_pi]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩ β
    exact ⟨(h₁ β).1, (h₁ β).2, (h₂ β).1, (h₂ β).2, h₃ β⟩
  · intro h
    exact ⟨⟨fun β => ⟨(h β).1, (h β).2.1⟩, fun β => ⟨(h β).2.2.1, (h β).2.2.2.1⟩⟩,
      fun β => (h β).2.2.2.2⟩

theorem main_hypothesis_implies_measure_existence : hypothesis_implies_measure_existence := by
  intro scale ι _ _ dep n a e σ P not_indep_x log_height_upper_bound_height_bounds_and_monotonicity hP
  obtain ⟨h80, z_sub_x_ne_zero, -, h_sq_le_pow4, h3, hAN, h_finrank_bound_3, -⟩ := scale _ _ _ _ _ _ log_height_upper_bound_height_bounds_and_monotonicity hP
  set b := Fintype.card (tree_node_tree_pullback_submodule dep) with hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast log_height_upper_bound_height_bounds_and_monotonicity.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast log_height_upper_bound_height_bounds_and_monotonicity.order
  have ha : 3 ≤ a := log_height_upper_bound_height_bounds_and_monotonicity.tail.1
  have he : 0 < e := log_height_upper_bound_height_bounds_and_monotonicity.distance_p1X_2L.1
  have hσ : 0 < σ := by
    have corollary_Q : (0 : ℝ) < b := by linarith
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
    have ha0 : 0 < a := by linarith
    have := log_height_upper_bound_height_bounds_and_monotonicity.cubic_growth_dominance
    have : 0 < 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 := by positivity
    linarith
  have hA : P.A = n * a * σ := by subst hP; rfl
  have hR : P.R = σ ^ 2 := by subst hP; rfl
  have hΔ : P.Δ = (e / (2 * b)) ^ 2 / (n * a) * σ := by
    subst hP
    simp only [corner_pair]
    ring
  have delta_ge_80 : 80 ≤ P.Δ := by nlinarith
  have valuation_bound_submodule_2 : 0 ≤ P.N := by linarith
  have delta_le_a : P.Δ ≤ P.A := by linarith
  have h_delta_le_r : 2 * P.Δ ≤ P.R := by rw [hR]; nlinarith
  have an_minus_2n : 0 ≤ P.A - 2 * P.N := by linarith
  have h_homogeneous_2 : ∀ β : tree_node_tree_pullback_submodule dep, 0 < ((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2 := fun β => by positivity
  have cons_le_sum_pairs : ∀ β : tree_node_tree_pullback_submodule dep, (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal ≠ 0 := fun β =>
    (Real.toNNReal_pos.2 (h_homogeneous_2 β)).ne'
  have h_mul_self_sqrt : ∀ β : tree_node_tree_pullback_submodule dep,
      ((((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal : ℝ) = ((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2 := fun β =>
    Real.coe_toNNReal _ (h_homogeneous_2 β).le
  have ideal_restriction_norm_bound : ∀ β : tree_node_tree_pullback_submodule dep,
      (P.Δ - 6) * gaussianPDFReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal P.A *
        (P.Δ * gaussianPDFReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal (2 * P.Δ)) ≤
      ((gaussianReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
        (gaussianReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
        {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
          P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} := fun β =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      (gaussian_product_strip_lower_bound (cons_le_sum_pairs β) (by linarith) delta_le_a h_delta_le_r)
  refine ⟨(product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)).real
    (P.band_bounded_set ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}), ?_, le_rfl, fun I => ?_, ?_⟩
  · rw [probability_strip_intersection_characterization P (fun _ y => P.Δ + 6 ≤ y ∧ y < 2 * P.Δ), product_gaussian_measure_factorization]
    have h2 : 2 * compute_bound_expression_power_of_two_bounds dep n a e = ∏ β : tree_node_tree_pullback_submodule dep,
        Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
          ((e / (2 * b)) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1)) := by
      unfold compute_bound_expression_power_of_two_bounds
      ring
    rw [h2]
    refine Finset.prod_le_prod₀ (fun β _ => by positivity) fun β _ => le_trans ?_ (ideal_restriction_norm_bound β)
    refine gaussian_pdf_scaled_lower_bound hσ (by simp) (h_mul_self_sqrt β) hA ?_ delta_ge_80 (by linarith)
    rw [hΔ]
    field_simp
  · rw [probability_strip_intersection_characterization P
      (fun β y => y - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)),
      probability_strip_intersection_characterization P (fun _ y => P.Δ + 6 ≤ y ∧ y < 2 * P.Δ), product_gaussian_measure_factorization, product_gaussian_measure_factorization]
    have bound_monotone_exponent : ∀ β : tree_node_tree_pullback_submodule dep,
        ((gaussianReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
          (gaussianReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
          {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
            P.A + P.Δ - q.1 - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈
              Set.Icc P.Δ (2 * P.Δ + 6)} ≤
        Real.exp (1 / (2 * b)) *
          ((gaussianReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
            (gaussianReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
            {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} := fun β => by
      have hk : (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ≤ P.N + 1 := by
        split_ifs
        · exact (Nat.ceil_lt_add_one valuation_bound_submodule_2).le
        · linarith
      have transition_matrix_existence : 0 ≤ (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) := by split_ifs <;> positivity
      have hc : P.A - 2 * P.N ≤ P.A - P.Δ - 6 - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) := by
        linarith
      have hg₀ := gaussianPDFReal_nonneg 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal 0
      have alg_elem_in_bot_over_alg_closed := gaussianPDFReal_nonneg 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal
        (P.A - P.Δ - 6 - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0))
      have hj : (1 : ℝ) ≤ (alg_hom_rename dep β : ℝ) + 1 := by simp
      have eight_b_pn_bound : 8 * b * (P.A * P.N) ≤
          ((((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal : ℝ) := by
        rw [h_mul_self_sqrt β]
        nlinarith [mul_le_mul_of_nonneg_right hj (sq_nonneg σ)]
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
        (gaussian_product_strip_upper_bound (cons_le_sum_pairs β) (by linarith) (an_minus_2n.trans hc))).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ideal_restriction_norm_bound β) (Real.exp_pos _).le)
      refine le_trans ?_ (gaussian_strip_ratio_exp_bound (N := P.N) hb1 (by rw [h_mul_self_sqrt β]; exact h_homogeneous_2 β)
        (by linarith) (by linarith) eight_b_pn_bound)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (gaussian_pdf_monotone_decreasing an_minus_2n hc) (by linarith)) ?_
      positivity
    calc _ ≤ ∏ β : tree_node_tree_pullback_submodule dep, Real.exp (1 / (2 * b)) *
          ((gaussianReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
            (gaussianReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
            {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} :=
          Finset.prod_le_prod₀ (fun β _ => measureReal_nonneg) fun β _ => bound_monotone_exponent β
      _ = Real.exp (1 / (2 * b)) ^ b * ∏ β : tree_node_tree_pullback_submodule dep,
          ((gaussianReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
            (gaussianReal 0 (((alg_hom_rename dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
            {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun β _ => measureReal_nonneg)
          rw [← Real.exp_nat_mul, show (b : ℝ) * (1 / (2 * b)) = 1 / 2 by field_simp]
          have := Real.exp_one_lt_d9
          have := Real.exp_le_exp.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)
          linarith
  · refine (entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.gaussian_pair_density.gaussian_tail_bound_gaussian_pair_density_2 (alg_hom_rename dep) (by positivity)
      (by rw [hR]; positivity)).trans ?_
    have hsum : ∑ β : tree_node_tree_pullback_submodule dep, ((alg_hom_rename dep β : ℝ) + 1) ≤ b * n := by
      calc ∑ β : tree_node_tree_pullback_submodule dep, ((alg_hom_rename dep β : ℝ) + 1) ≤ ∑ _β : tree_node_tree_pullback_submodule dep, (n : ℝ) :=
            Finset.sum_le_sum fun β _ => by
              have := β.2
              have := not_indep_x β.1.1
              exact_mod_cast (show alg_hom_rename dep β + 1 ≤ n by simp only [alg_hom_rename]; omega)
        _ = b * n := by simp [hb]
    rw [hR, div_le_div_iff₀ (by positivity) hσ]
    have : (b : ℝ) * n ≤ σ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ σ ^ 2 * σ)]

end bounded_height_framework.power_of_two_bounds_2
