import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace bounded_height_framework.main_multivariable_approximation.test_function_integration_by_parts

variable {n : ℕ}

private lemma contDiff_of_support_subset {Ω : Set (complex_vector_main_multivariable_approximation n)} {F : complex_vector_main_multivariable_approximation n → ℂ} {k : ℕ∞ω}
    (hF : ∀ y ∈ Ω, ContDiffAt ℝ k F y) (hs : tsupport F ⊆ Ω) : ContDiff ℝ k F := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hF y hy
  · have h0 : F =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq h0

private lemma continuous_on_mul_compact_support {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {F G : complex_vector_main_multivariable_approximation n → ℂ}
    (hF : ContinuousOn F Ω) (hG : Continuous G) (hs : tsupport G ⊆ Ω) :
    Continuous fun y => F y * G y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact ((hF.continuousAt (sym_implies.mem_nhds hy)).mul hG.continuousAt)
  · have h0 : G =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    have : (fun y => F y * G y) =ᶠ[𝓝 y] fun _ => 0 := h0.mono fun z hz => by simp [hz]
    exact (continuousAt_const).congr this.symm

theorem contdiff_mul_test_function {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {u θ : complex_vector_main_multivariable_approximation n → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : compact_support_test_function Ω θ) : compact_support_test_function Ω fun y => u y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hs : tsupport (fun y => u y * θ y) ⊆ Ω :=
    (tsupport_mul_subset_right (f := u) (g := θ)).trans h3
  refine ⟨contDiff_of_support_subset (fun y hy => ?_) hs, h2.mul_left, hs⟩
  exact (hu.contDiffAt (sym_implies.mem_nhds hy)).mul h1.contDiffAt

theorem conj_test_function {Ω : Set (complex_vector_main_multivariable_approximation n)} {θ : complex_vector_main_multivariable_approximation n → ℂ} (hθ : compact_support_test_function Ω θ) :
    compact_support_test_function Ω fun y => conj (θ y) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  refine ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _), ?_⟩
  exact (tsupport_comp_subset (map_zero (starRingEnd ℂ)) θ).trans h3

theorem fderiv_conj_eq_conj_fderiv {θ : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hθ : DifferentiableAt ℝ θ y) (v : complex_vector_main_multivariable_approximation n) :
    complex_anti_holomorphic_derivative (fun z => conj (θ z)) y v = conj (complex_holomorphic_derivative θ y v) := by
  have h : HasFDerivAt (fun z => conj (θ z)) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ θ y)) y :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp y hθ.hasFDerivAt
  simp only [complex_anti_holomorphic_derivative, complex_holomorphic_derivative, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_mul, conj_I, map_ofNat]
  ring

private lemma integration_by_parts_fderiv {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {g θ : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : compact_support_test_function Ω θ) (w : complex_vector_main_multivariable_approximation n) :
    Integrable (fun y => g y * fderiv ℝ θ y w) ∧ Integrable (fun y => fderiv ℝ g y w * θ y) ∧
    ∫ y, g y * fderiv ℝ θ y w = -∫ y, fderiv ℝ g y w * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have alg_elem_in_bot_over_alg_closed : ContinuousOn g Ω := hg.continuousOn
  have main_theorem_assembly_3 : ContinuousOn (fun y => fderiv ℝ g y w) Ω :=
    ((hg.continuousOn_fderiv_of_isOpen sym_implies le_rfl).clm_apply continuousOn_const)
  have h_theta_le_bound : Continuous fun y => fderiv ℝ θ y w :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs1 : tsupport (fun y => fderiv ℝ θ y w) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ w).trans h3
  have choice_I2_lower_bound : Integrable (fun y => g y * fderiv ℝ θ y w) :=
    (continuous_on_mul_compact_support sym_implies alg_elem_in_bot_over_alg_closed h_theta_le_bound hs1).integrable_of_hasCompactSupport
      ((h2.fderiv_apply (𝕜 := ℝ) w).mul_left)
  have choice_alpha_exponential_bound : Integrable (fun y => fderiv ℝ g y w * θ y) :=
    (continuous_on_mul_compact_support sym_implies main_theorem_assembly_3 h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  have choice_lower_bound : Integrable (fun y => g y * θ y) :=
    (continuous_on_mul_compact_support sym_implies alg_elem_in_bot_over_alg_closed h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  refine ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable choice_alpha_exponential_bound choice_I2_lower_bound choice_lower_bound ?_ ?_⟩
  · intro x hx
    exact (hg.differentiableOn one_ne_zero).differentiableAt (sym_implies.mem_nhds (h3 hx))
  · intro x _
    exact h1.differentiable (by simp) x

theorem integration_by_parts_directional_deriv {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {g θ : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : compact_support_test_function Ω θ) (v : complex_vector_main_multivariable_approximation n) :
    ∫ y, g y * complex_holomorphic_derivative θ y v = -∫ y, complex_holomorphic_derivative g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integration_by_parts_fderiv sym_implies hg hθ v
  obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := integration_by_parts_fderiv sym_implies hg hθ (I • v)
  have e1 : (fun y => g y * complex_holomorphic_derivative θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [complex_holomorphic_derivative]; ring
  have e2 : (fun y => complex_holomorphic_derivative g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [complex_holomorphic_derivative]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (exponential_size_bound.const_mul _), integral_add (a2.const_mul _)
    (product_le_exponential.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, card_le_two_pow_threshold]
  ring

theorem integration_by_parts_frechet_deriv {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {g θ : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : compact_support_test_function Ω θ) (v : complex_vector_main_multivariable_approximation n) :
    ∫ y, g y * complex_anti_holomorphic_derivative θ y v = -∫ y, complex_anti_holomorphic_derivative g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integration_by_parts_fderiv sym_implies hg hθ v
  obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := integration_by_parts_fderiv sym_implies hg hθ (I • v)
  have e1 : (fun y => g y * complex_anti_holomorphic_derivative θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (-I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [complex_anti_holomorphic_derivative]; ring
  have e2 : (fun y => complex_anti_holomorphic_derivative g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (-I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [complex_anti_holomorphic_derivative]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (exponential_size_bound.const_mul _), integral_add (a2.const_mul _)
    (product_le_exponential.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, card_le_two_pow_threshold]
  ring

private lemma contdiff_directional_deriv {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {g : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : complex_vector_main_multivariable_approximation n) : ContDiffOn ℝ ∞ (fun y => complex_holomorphic_derivative g y v) Ω := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω := hg.fderiv_of_isOpen sym_implies (by simp)
  have h1 := hd.clm_apply (contDiffOn_const (c := v))
  have h2 := hd.clm_apply (contDiffOn_const (c := I • v))
  simp only [complex_holomorphic_derivative]
  exact ((h1.add (contDiffOn_const.mul h2)).div_const _)

private lemma directional_deriv_symmetric {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {g : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) {y : complex_vector_main_multivariable_approximation n} (hy : y ∈ Ω) (a c : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative (fun z => complex_holomorphic_derivative g z c) y a = complex_holomorphic_derivative (fun z => complex_holomorphic_derivative g z a) y c := by
  have hgy : ContDiffAt ℝ ∞ g y := hg.contDiffAt (sym_implies.mem_nhds hy)
  have hsymm := hgy.isSymmSndFDerivAt (by simp)
  have iterated_deriv_eq : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hgy.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have key : ∀ u w : complex_vector_main_multivariable_approximation n, fderiv ℝ (fun z => fderiv ℝ g z u) y w = fderiv ℝ (fderiv ℝ g) y w u := by
    intro u w
    rw [fderiv_clm_apply iterated_deriv_eq (differentiableAt_const u)]
    simp
  have hdu : ∀ u : complex_vector_main_multivariable_approximation n, DifferentiableAt ℝ (fun z => fderiv ℝ g z u) y :=
    fun u => iterated_deriv_eq.clm_apply (differentiableAt_const u)
  have hf : ∀ u w : complex_vector_main_multivariable_approximation n,
      fderiv ℝ (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) y w =
        (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
    intro u w
    have h := ((hdu u).hasFDerivAt.add ((hdu (I • u)).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)
    have e : (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) = fun z =>
        (1 / 2 : ℂ) * (((fun z => fderiv ℝ g z u) + fun z => I * fderiv ℝ g z (I • u)) z) := by
      funext z; simp only [Pi.add_apply]; ring
    rw [e, h.fderiv]
    simp [key]
    ring
  simp only [complex_holomorphic_derivative]
  rw [hf c a, hf c (I • a), hf a c, hf a (I • c), hsymm a c, hsymm a (I • c), hsymm (I • a) c,
    hsymm (I • a) (I • c)]
  ring

theorem antisymmetric_integral_partial_derivatives {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {g θ : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hθ : compact_support_test_function Ω θ) (j k : Fin n) :
    ∫ y, (complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation k) * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k)) = 0 := by
  have hk := contdiff_directional_deriv sym_implies hg (standard_basis_vector_main_multivariable_approximation k)
  have hj := contdiff_directional_deriv sym_implies hg (standard_basis_vector_main_multivariable_approximation j)
  have choice_I2_lower_bound : Integrable (fun y => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation k) * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) := by
    obtain ⟨a1, -, -⟩ := integration_by_parts_fderiv sym_implies (hk.of_le (by simp)) hθ (standard_basis_vector_main_multivariable_approximation j)
    obtain ⟨exponential_size_bound, -, -⟩ := integration_by_parts_fderiv sym_implies (hk.of_le (by simp)) hθ (I • standard_basis_vector_main_multivariable_approximation j)
    have : (fun y => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation k) * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) = fun y =>
        (1 / 2 : ℂ) * (complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation k) * fderiv ℝ θ y (standard_basis_vector_main_multivariable_approximation j)) +
          (I / 2) * (complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation k) * fderiv ℝ θ y (I • standard_basis_vector_main_multivariable_approximation j)) := by
      funext y; simp only [complex_holomorphic_derivative]; ring
    rw [this]; exact (a1.const_mul _).add (exponential_size_bound.const_mul _)
  have choice_alpha_exponential_bound : Integrable (fun y => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k)) := by
    obtain ⟨a1, -, -⟩ := integration_by_parts_fderiv sym_implies (hj.of_le (by simp)) hθ (standard_basis_vector_main_multivariable_approximation k)
    obtain ⟨exponential_size_bound, -, -⟩ := integration_by_parts_fderiv sym_implies (hj.of_le (by simp)) hθ (I • standard_basis_vector_main_multivariable_approximation k)
    have : (fun y => complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k)) = fun y =>
        (1 / 2 : ℂ) * (complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * fderiv ℝ θ y (standard_basis_vector_main_multivariable_approximation k)) +
          (I / 2) * (complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * fderiv ℝ θ y (I • standard_basis_vector_main_multivariable_approximation k)) := by
      funext y; simp only [complex_holomorphic_derivative]; ring
    rw [this]; exact (a1.const_mul _).add (exponential_size_bound.const_mul _)
  rw [integral_sub choice_I2_lower_bound choice_alpha_exponential_bound, integration_by_parts_directional_deriv sym_implies (hk.of_le (by simp)) hθ,
    integration_by_parts_directional_deriv sym_implies (hj.of_le (by simp)) hθ]
  have : (fun y => complex_holomorphic_derivative (fun z => complex_holomorphic_derivative g z (standard_basis_vector_main_multivariable_approximation k)) y (standard_basis_vector_main_multivariable_approximation j) * θ y) =
      fun y => complex_holomorphic_derivative (fun z => complex_holomorphic_derivative g z (standard_basis_vector_main_multivariable_approximation j)) y (standard_basis_vector_main_multivariable_approximation k) * θ y := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [directional_deriv_symmetric sym_implies hg hy]
    · have : θ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hθ.2.2 h))
      simp [this]
  rw [this]; ring

end bounded_height_framework.main_multivariable_approximation.test_function_integration_by_parts
