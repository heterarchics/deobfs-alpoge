import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation)

private lemma cover_has_partition_of_unity {X : Type} [TopologicalSpace X] {n : ℕ} (U : structure_with_polynomial_data X n) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

private lemma regular_constant_function {X : Type} [TopologicalSpace X] {n : ℕ} (U : structure_with_polynomial_data X n) (c : ℂ) :
    U.polynomial_growth_holomorphic fun _ => c := by
  refine ⟨fun O σ _ => differentiableOn_const c, 0, ‖c‖, fun x _ => ?_⟩
  simp

private lemma cone_seminorm_nonneg {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : 0 ≤ bounded_height_framework.height_bound_conjectures_2.max_abs_value W x := by
  simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
  positivity

private lemma measure_bound_scaling {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) {K : ℝ≥0∞} (hK : K ≠ ⊤) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ K * g' x) : U.top_val g ≤ K * U.top_val g' := by
  unfold structure_with_polynomial_data.top_val
  calc ∫⁻ ξ, ∑' x : U.fiber_of_p ξ, g x ≤ ∫⁻ ξ, K * ∑' x : U.fiber_of_p ξ, g' x := by
        refine lintegral_mono fun ξ => ?_
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun x => hg x x.2.1
    _ = K * ∫⁻ ξ, ∑' x : U.fiber_of_p ξ, g' x := lintegral_const_mul' _ _ hK

private lemma mixed_norm_exponential_inequality {k m : ℕ} (hk : 0 < k) {C₁ C delta_radius s P : ℝ} (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C)
    {is_fourier_type hx fx : ℂ} (hs : 0 ≤ s) (hP : 0 ≤ P) (hN : ‖hx‖ ^ 2 * (1 + P) ≤ C * (1 + s))
    (hf : ‖fx‖ ^ 2 ≤ C₁ * Real.exp (k * delta_radius)) :
    ‖is_fourier_type * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(delta_radius + m * Real.log (1 + s)))) ≤
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖is_fourier_type‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) := by
  have hK : 0 < C₁ ^ (k : ℝ)⁻¹ * C ^ m := by positivity
  have projection_ring_hom : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  by_cases rational_in_zmultiples_implies_zero : fx = 0
  · by_cases hF0 : is_fourier_type = 0
    · simp [hF0]
    have htop : ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) = ⊤ := by
      rw [rational_in_zmultiples_implies_zero, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero]
      exact ENNReal.zero_rpow_of_neg (by simp [hk])
    rw [htop, ENNReal.top_mul (by simp; positivity),
      ENNReal.mul_top (by simp [hF0]), ENNReal.mul_top (by simp [hK])]
    exact le_top
  have ha : 0 < ‖fx‖ ^ 2 := pow_pos (norm_pos_iff.2 rational_in_zmultiples_implies_zero) 2
  have hs1 : 0 < 1 + s := by linarith
  have hP1 : 0 < 1 + P := by linarith
  have e1 : ‖is_fourier_type * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(delta_radius + m * Real.log (1 + s)))) =
      ENNReal.ofReal (‖is_fourier_type * hx ^ m‖ ^ 2 * Real.exp (-(delta_radius + m * Real.log (1 + s)))) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖is_fourier_type * hx ^ m‖ ^ 2), projection_ring_hom]
  have e2 : ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖is_fourier_type‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) =
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m *
        (‖is_fourier_type‖ ^ 2 * ((‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ((1 + P) ^ m)⁻¹))) := by
    rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖is_fourier_type‖ ^ 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)),
      ← ENNReal.ofReal_rpow_of_pos ha, projection_ring_hom is_fourier_type]
  rw [e1, e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : (‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹ ≤ C ^ m * ((1 + P) ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [div_le_div_iff₀ hs1 hP1]
    exact hN
  have hB : Real.exp (-delta_radius) ≤ C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ C₁ ^ (k : ℝ)⁻¹ * Real.exp delta_radius := by
      calc (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ (C₁ * Real.exp (k * delta_radius)) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow ha.le hf (by positivity)
        _ = C₁ ^ (k : ℝ)⁻¹ * Real.exp delta_radius := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          field_simp
    have h2 : 0 < (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos ha _
    rw [Real.rpow_neg ha.le, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ h2, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [h1, mul_comm (Real.exp delta_radius) (C₁ ^ (k : ℝ)⁻¹)]
  have hL : ‖is_fourier_type * hx ^ m‖ ^ 2 * Real.exp (-(delta_radius + m * Real.log (1 + s))) =
      ‖is_fourier_type‖ ^ 2 * (Real.exp (-delta_radius) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) := by
    rw [neg_add, Real.exp_add, ← Real.log_pow, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      norm_mul, norm_pow]
    ring
  rw [hL]
  calc ‖is_fourier_type‖ ^ 2 * (Real.exp (-delta_radius) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) ≤
        ‖is_fourier_type‖ ^ 2 * ((C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)) * (C ^ m * ((1 + P) ^ m)⁻¹)) := by
        gcongr
    _ = _ := by ring

theorem cone_main_result_cone_fundamental_theory_12 : cone_adjoint_condition := by
  intro h n r X _ U y b Λ hU hy hind hΛ h_primcodable_2
  set W : Fin (r + 1) → X → ℂ := Fin.cons (fun _ => (1 : ℂ)) y with hW
  have poly_growth_holo : ∀ i, U.polynomial_growth_holomorphic (W i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [W] using regular_constant_function U 1
    · simpa [W] using hy j
  have indep_composed : U.Indep (W ∘ (Fin.succ ∘ b)) (W 0) := by
    have e1 : W ∘ (Fin.succ ∘ b) = y ∘ b := by funext i; simp [W]
    have e2 : W 0 = 1 := by funext x; simp [W]
    rw [e1, e2]
    exact hind
  have h_quotient_norm_sq : ∀ x, bounded_height_framework.height_bound_conjectures_2.max_abs_value W x = 1 + bounded_height_framework.height_bound_conjectures_2.max_abs_value y x := by
    intro x
    simp [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation, W, Fin.sum_univ_succ]
  obtain ⟨V, J, hh, C, h_affine_intertwine, h_coverage, coeff_degree_bound_2⟩ :=
    h.f_is_additive.exact_transcendence_degree_integrality n X U (Fin (r + 1)) W 0 (Fin.succ ∘ b) hU poly_growth_holo indep_composed
  obtain ⟨-, -, -, hcov⟩ := h.f_is_additive.change n X U V J hU h_affine_intertwine
  obtain ⟨witness_main, ⟨x₁, hx₁⟩, ⟨h', h_mem_kernel, prime_spec, -⟩, w_kernel_membership, -, left_kernel_of_one_minus_eps, -⟩ := h_affine_intertwine
  obtain ⟨-, minimal_bound_result, -, -, hadj⟩ := hcov X id 1 (cover_has_partition_of_unity U)
  obtain ⟨-, -, -, -, -, hcont, h_second_component_17, -⟩ := h.f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1
  obtain ⟨k, hk, f, ⟨h_rational_in_zmultiples, h_f_bound_2, C₁, hfC⟩, rational_in_zmultiples_implies_zero⟩ := h_primcodable_2
  have hf' : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ max C₁ 1 * Real.exp (k * Λ x) := fun x hx =>
    (hfC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hfne : ∃ x ∈ U.Ω, f x ≠ 0 := by
    by_contra kernel_nonzero
    simp only [not_exists, not_and, not_not] at kernel_nonzero
    refine rational_in_zmultiples_implies_zero (funext fun x => ?_)
    by_cases hx : x ∈ U.Ω
    exacts [kernel_nonzero x hx, h_f_bound_2 x hx]
  have h_mem_preimage_3 : x₁ ∈ U.Ω ∧ h' x₁ ≠ 0 := by rw [prime_spec] at hx₁; exact hx₁
  obtain ⟨x₀, h_x0_nonzero, h_nonzero_22⟩ : ∃ x₀, x₀ ∈ {x ∈ U.Ω | f x ≠ 0} ∧ h' x₀ ≠ 0 := by
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := (h_second_component_17 hU.2.isPreconnected f h_rational_in_zmultiples hfne).1 h_mem_preimage_3.1
    have := mem_closure_iff_nhdsWithin_neBot.1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ x in 𝓝[{x ∈ U.Ω | f x ≠ 0}] x₁, h' x ≠ 0 :=
      nhdsWithin_mono _ (sep_subset _ _)
        (Filter.Tendsto.eventually_ne (hcont h' h_mem_kernel.1 x₁ h_mem_preimage_3.1) h_mem_preimage_3.2)
    obtain ⟨x₀, hx₀, hx0_ne_zero⟩ := (homogeneous_form_eval_diophantine_approximation_main_2.and self_mem_nhdsWithin).exists
    exact ⟨x₀, hx0_ne_zero, hx₀⟩
  have x0_in_omega : x₀ ∈ V.Ω := by rw [prime_spec]; exact ⟨h_x0_nonzero.1, h_nonzero_22⟩
  obtain ⟨C₂, hC₂⟩ := h.point n
  have h_quotient_norm_sq_2 : ∀ x, bounded_height_framework.height_bound_conjectures_2.max_abs_value (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
    intro x
    simp [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
  obtain ⟨F, ⟨term_hqwkzm, h_prop_13, top_val_bound⟩, spectrum_map_composition_2, -, -⟩ :=
    hC₂ X V Unit (fun _ => f) (k : ℝ)⁻¹ witness_main (fun _ => minimal_bound_result f h_rational_in_zmultiples) (by positivity) x₀ x0_in_omega
      (by rw [h_quotient_norm_sq_2]; exact pow_pos (norm_pos_iff.2 h_x0_nonzero.2) 2)
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • fun x => Real.log (1 + bounded_height_framework.height_bound_conjectures_2.max_abs_value y x) with hφ
  have hyc : ∀ i, ContinuousOn (y i) U.Ω := fun i => hcont _ (hy i).1
  have hφc : ContinuousOn φ U.Ω := by
    have hs : ContinuousOn (fun x => bounded_height_framework.height_bound_conjectures_2.max_abs_value y x) U.Ω := by
      simp only [bounded_height_framework.height_bound_conjectures_2.max_abs_value, squared_norm_sum_main_multivariable_approximation]
      exact continuousOn_finsetSum _ fun i _ => ((hyc i).norm).pow 2
    refine hΛ.add (ContinuousOn.const_smul ?_ _)
    refine (continuousOn_const.add hs).log fun x _ => ?_
    exact (by linarith [cone_seminorm_nonneg y x] : (0 : ℝ) < 1 + bounded_height_framework.height_bound_conjectures_2.max_abs_value y x).ne'
  set G : X → ℂ := fun x => F x * hh x ^ (n + 1) with hG
  have h_g_in_adjoin : G ∈ V.submatrix_adjugate_row φ := by
    refine ⟨fun O σ hs => (term_hqwkzm O σ hs).mul (((w_kernel_membership hh h_coverage).1 O σ hs).pow (n + 1)),
      fun x hx => by simp [G, h_prop_13 x hx], ?_⟩
    refine lt_of_le_of_lt (measure_bound_scaling V ENNReal.ofReal_ne_top (K := ENNReal.ofReal
      (max C₁ 1 ^ (k : ℝ)⁻¹ * max C 1 ^ (n + 1))) fun x hx => ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top top_val_bound)
    obtain ⟨-, -, hN⟩ := coeff_degree_bound_2 x hx
    have hxU : x ∈ U.Ω := by rw [prime_spec] at hx; exact hx.1
    have hs0 := cone_seminorm_nonneg y x
    have hN' : ‖hh x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ≤ max C 1 * (1 + bounded_height_framework.height_bound_conjectures_2.max_abs_value y x) := by
      rw [h_quotient_norm_sq] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have key := mixed_norm_exponential_inequality (m := n + 1) (is_fourier_type := F x) hk (le_max_right C₁ 1) (le_max_right C 1) hs0
      (by simp only [squared_norm_sum_main_multivariable_approximation]; positivity) hN' (hf' x hxU)
    simp only [structure_with_polynomial_data.integrand, h_quotient_norm_sq_2]
    convert key using 4
    simp [φ]
  obtain ⟨g, hg, h_g_dominates⟩ := (hadj φ hφc).1 G h_g_in_adjoin
  refine ⟨g, hg, fun hg0 => ?_⟩
  have := h_g_dominates x₀ x0_in_omega
  rw [hg0] at this
  simp only [Pi.zero_apply, id, G, spectrum_map_composition_2, one_mul] at this
  exact mul_ne_zero (pow_ne_zero _ ((coeff_degree_bound_2 x₀ x0_in_omega).1)) (left_kernel_of_one_minus_eps x₀ x0_in_omega) this.symm

end bounded_height_framework.height_bound_conjectures_2.Cone
