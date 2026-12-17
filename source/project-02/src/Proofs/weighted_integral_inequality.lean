import Proofs.nonvanishing_section_chain

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem cover_has_partition_of_unity (U : structure_with_polynomial_data X n) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton ((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let H : (id : X → X) ⁻¹' univ ≃ₜ ↥(univ : Set X) × ↥((id : X → X) ⁻¹' {x}) :=
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, H, fun _ => rfl⟩

omit [TopologicalSpace X] in
private theorem weighted_integral_inequality {V : structure_with_polynomial_data X n} {r k : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ ψ : X → ℝ)
    {A P : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (hφ₁ : ∀ x, φ₁ x = φ x + (n + 1 : ℝ) * ψ x)
    (hs : ∀ x ∈ V.Ω, max_abs_value s x ≤ A * Real.exp (k * φ x))
    (h_second_component_4 : ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ≤ P * Real.exp (ψ x)) :
    V.top_val (fun x => ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.top_val (fun x => ‖F x‖ₑ ^ 2 * V.integrand s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have existence_special_eigenvector : ∀ x ∈ V.Ω, ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
      ENNReal.ofReal (P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.integrand s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + squared_norm_sum_main_multivariable_approximation (V.p x) := by unfold squared_norm_sum_main_multivariable_approximation; positivity
    set S := (‖σ x‖ ^ 2) ^ (n + 1) with h_s_def_3
    have hS : 0 ≤ S := by positivity
    have hL : ‖σ x ^ (n + 1) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [h_s_def_3, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have every_mv_polynomial_is_bounded : S * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1) ≤ P ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ψ x) := by
      rw [h_s_def_3, ← mul_pow]
      calc _ ≤ (P * Real.exp (ψ x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (h_second_component_4 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    by_cases house_zero_eq_zero_house_function_and_theta_polynomials : S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials, ENNReal.ofReal_zero]; exact zero_le
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply house_zero_eq_zero_house_function_and_theta_polynomials
        have : S * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using every_mv_polynomial_is_bounded
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply house_zero_eq_zero_house_function_and_theta_polynomials; rw [h]; simp
    unfold structure_with_polynomial_data.integrand
    set q := max_abs_value s x with hq_def
    have zero_character_bounded_denominator : 0 ≤ q := by simp only [q, max_abs_value, squared_norm_sum_main_multivariable_approximation]; positivity
    rcases zero_character_bounded_denominator.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have exp_nilpotent_intertiner : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow zero_character_bounded_denominator (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg zero_character_bounded_denominator, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have h_mul_cancel_2 : S * Real.exp (-((n + 1 : ℝ) * ψ x)) ≤ P ^ (n + 1) * ((1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1))⁻¹ := by
      have h_intro_48 : 0 < (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ h_intro_48, Real.exp_neg]
      calc S * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1)
            = S * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1) * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp ((n + 1 : ℝ) * ψ x) * (Real.exp ((n + 1 : ℝ) * ψ x))⁻¹ :=
            mul_le_mul_of_nonneg_right every_mv_polynomial_is_bounded (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-((n + 1 : ℝ) * ψ x)))
          = ‖F x‖ ^ 2 * (S * Real.exp (-((n + 1 : ℝ) * ψ x))) * Real.exp (-φ x) := by ring
      _ ≤ ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold structure_with_polynomial_data.top_val
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => existence_special_eigenvector x x.2.1

theorem unconditional_three_hypothesis_implication : main_implication_one_lift_preservation_main_theorems := by
  intro f_is_additive existence_special_eigenvector h_common_result n d X _ U y b Λ hU hy hind hΛ h_primcodable_2
  obtain ⟨k, hk, h, ⟨non_splitting_chain, hoff, A₀, hA₀⟩, kernel_nonzero⟩ := h_primcodable_2
  have hN : ∀ x, 0 < squared_norm_sum_main_multivariable_approximation (y x) := by
    intro x
    have h1 : ‖y x 1‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (y x) :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
    rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
    linarith
  have implies_sum_bounds : (fun x => y x 1) = (1 : X → ℂ) := funext fun x => (hy.2.1 x).2.2
  have aeval_injective : U.Indep ((fun i x => y x i) ∘ b) ((fun i x => y x i) 1) := by
    show U.Indep (fun i x => y x (b i)) (fun x => y x 1)
    rw [implies_sum_bounds]; exact hind
  obtain ⟨V, J, σ, P₀, hch, h_trans_degree, hσ⟩ := f_is_additive.exact_transcendence_degree_integrality n X U (Fin (d + 2)) (fun i x => y x i) 1 b hU hy.2.2 aeval_injective
  obtain ⟨hV, -, -, hcov⟩ := f_is_additive.change n X U V J hU hch
  obtain ⟨-, h_cover_prop_2, -, -, hadj⟩ := hcov X id 1 (cover_has_partition_of_unity U)
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, -, hg, -⟩ := hch.2.2.1
    intro x hx; rw [hg] at hx; exact hx.1
  have h_not_in_ideal_2 : V.monodromy_around_circle h := h_cover_prop_2 h non_splitting_chain
  obtain ⟨x₁, hx₁⟩ : ∃ x, h x ≠ 0 := Function.ne_iff.1 kernel_nonzero
  have h_mem_preimage_3 : x₁ ∈ U.Ω := by
    by_contra hx; exact hx₁ (hoff x₁ hx)
  obtain ⟨x₀, h_third_9, x0_in_omega⟩ : ∃ x₀, h x₀ ≠ 0 ∧ x₀ ∈ V.Ω := by
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := (h_common_result n 1 X U (fun _ => V) (fun _ => J) hU fun _ => hch).2.2 X id 1 (cover_has_partition_of_unity U) h_mem_preimage_3
    have hcont : ContinuousOn h U.Ω := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1).2.2.2.2.2.1 h non_splitting_chain
    set S : Set X := id ⁻¹' {x ∈ U.Ω | ∀ γ : Fin 1, x ∈ V.Ω} with hS
    have hT : {z | h z ≠ 0} ∈ 𝓝[S] x₁ :=
      nhdsWithin_mono _ (fun z hz => hz.1) ((hcont x₁ h_mem_preimage_3).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hx₁))
    have := mem_closure_iff_nhdsWithin_neBot.1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    obtain ⟨z, hz, h_witness_5⟩ := Filter.nonempty_of_mem (Filter.inter_mem hT self_mem_nhdsWithin)
    exact ⟨z, hz, h_witness_5.2 0⟩
  obtain ⟨C₂, hC₂⟩ := existence_special_eigenvector n
  have hsq : ∀ x, max_abs_value (fun _ : Fin 1 => h) x = ‖h x‖ ^ 2 := by
    intro x; simp [max_abs_value, squared_norm_sum_main_multivariable_approximation]
  obtain ⟨F, hF, spectrum_map_composition_2, -, -⟩ := hC₂ X V (Fin 1) (fun _ => h) (k : ℝ)⁻¹ hV.1 (fun _ => h_not_in_ideal_2) (by positivity) x₀ x0_in_omega
    (by rw [hsq]; positivity)
  have sigma_sq_le_v : V.monodromy_around_circle σ := (hch.2.2.2.1 σ h_trans_degree).1
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • eval_at_gen_hom y with hφ
  have h_g_in_adjoin : (fun x => σ x ^ (n + 1) * F x) ∈ V.submatrix_adjugate_row φ := by
    refine ⟨fun O τ hτ => ((sigma_sq_le_v O τ hτ).pow (n + 1)).mul (hF.1 O τ hτ), fun x hx => by simp [hF.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (weighted_integral_inequality (fun _ => h) σ F Λ φ (eval_at_gen_hom y) (A := max A₀ 1) (P := max P₀ 0) hk
      (by positivity) (le_max_right _ _) (fun x => by simp [hφ]) (fun x hx => ?_) (fun x hx => ?_))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2.2)
    · rw [hsq]
      calc ‖h x‖ ^ 2 ≤ A₀ * Real.exp (((k : ℝ) • Λ) x) := hA₀ x (hVU hx)
        _ ≤ max A₀ 1 * Real.exp (k * Λ x) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · obtain ⟨-, -, h2⟩ := hσ x hx
      have h_quotient_norm_sq : max_abs_value (fun i x => y x i) x = squared_norm_sum_main_multivariable_approximation (y x) := rfl
      rw [h_quotient_norm_sq] at h2
      rw [eval_at_gen_hom, Real.exp_log (hN x)]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN x).le)
  have hφc : ContinuousOn φ (id ⁻¹' U.Ω) := by
    have energy_approx_eq : Continuous (eval_at_gen_hom y) := by
      unfold eval_at_gen_hom squared_norm_sum_main_multivariable_approximation
      exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2).log
        fun x => (hN x).ne'
    exact hΛ.add (energy_approx_eq.continuousOn.const_smul _)
  obtain ⟨g, hg, h_g_dominates⟩ := (hadj φ hφc).1 _ h_g_in_adjoin
  refine ⟨g, hg, fun h0 => ?_⟩
  have := h_g_dominates x₀ x0_in_omega
  rw [h0] at this
  simp only [Pi.zero_apply, id, spectrum_map_composition_2, mul_one] at this
  exact mul_ne_zero (pow_ne_zero _ (hσ x₀ x0_in_omega).1) (hch.2.2.2.2.2.1 x₀ x0_in_omega) this.symm

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
