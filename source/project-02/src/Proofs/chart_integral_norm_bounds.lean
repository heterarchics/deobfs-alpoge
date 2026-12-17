import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem cover_has_partition_of_unity (U : structure_with_polynomial_data X n) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' ({x} : Set X)) :=
    ⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)⟩
  refine ⟨Subsingleton.discreteTopology, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_⟩
  refine ⟨{ toFun := fun e => (⟨e.1, trivial⟩, ⟨x, rfl⟩)
            invFun := fun p => ⟨p.1.1, trivial⟩
            left_inv := fun e => rfl
            right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
            continuous_toFun := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
            continuous_invFun := (continuous_subtype_val.comp continuous_fst).subtype_mk _ }, fun e => rfl⟩

private theorem continuous_bound_extension {A S : Set X} {f : X → ℂ} {φ : X → ℝ} {D : ℝ} (hf : ContinuousOn f A)
    (hφ : ContinuousOn φ A) (hSA : S ⊆ A) (analytic_bound : A ⊆ closure S)
    (h : ∀ x ∈ S, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x)) : ∀ x ∈ A, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x) := by
  intro x hx
  have h1 : ContinuousWithinAt (fun y => ‖f y‖ ^ 2) S x := ((hf x hx).norm.pow 2).mono hSA
  have h2 : ContinuousWithinAt (fun y => D * Real.exp (φ y)) S x :=
    (continuousWithinAt_const.mul (hφ x hx).rexp).mono hSA
  exact h1.closure_le (analytic_bound hx) h2 h

private theorem norm_bound_in_ball {c ζ : lifting_data_valuation_ring_axioms n} {r : ℝ} (h : ζ ∈ ball c r) :
    squared_norm_sum_main_multivariable_approximation ζ ≤ n * (‖c‖ + r) ^ 2 := by
  have hζ : ‖ζ‖ ≤ ‖c‖ + r := by
    have := mem_ball_iff_norm.mp h
    calc ‖ζ‖ = ‖c + (ζ - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + ‖ζ - c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + r := by linarith
  calc squared_norm_sum_main_multivariable_approximation ζ = ∑ i, ‖ζ i‖ ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, (‖c‖ + r) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ i).trans hζ) 2
    _ = n * (‖c‖ + r) ^ 2 := by simp

private theorem transition_map_image_in_target {U : structure_with_polynomial_data X n} {T : local_data_structure_discriminant_height_main X n} (hT : T.is_valid_path U) {x : X} (hx : x ∈ T.V.Ω)
    (hb : T.V.p x ∈ ball T.c T.r) : T.V.p x ∈ T.image_subring := by
  refine ⟨ball_subset_ball (by linarith [hT.2.1]) hb, hT.1.1.2.1 x hx⟩

private theorem inequality_cross_product {S G2 majorant_and_smoothness cross_product_bound B K : ℝ} (hS : 0 ≤ S) (left_kernel_of_one_minus_eps : 0 < majorant_and_smoothness) (hB : 0 ≤ B)
    (quadratic_form_bound_by_rank : G2 * majorant_and_smoothness ≤ B * cross_product_bound) (hj : S * cross_product_bound ≤ K * majorant_and_smoothness) : S * G2 ≤ B * K := by
  refine le_of_mul_le_mul_right ?_ left_kernel_of_one_minus_eps
  calc S * G2 * majorant_and_smoothness = S * (G2 * majorant_and_smoothness) := by ring
    _ ≤ S * (B * cross_product_bound) := mul_le_mul_of_nonneg_left quadratic_form_bound_by_rank hS
    _ = B * (S * cross_product_bound) := by ring
    _ ≤ B * (K * majorant_and_smoothness) := mul_le_mul_of_nonneg_left hj hB
    _ = B * K * majorant_and_smoothness := by ring

private theorem exponential_power_inequality_discriminant_height_main {a H t : ℝ} {m : ℕ} {z : ℂ} (hz : z ≠ 0) (h : |a - Real.log (‖z‖ ^ 2)| ≤ H)
    (ht : 0 ≤ t) : t * Real.exp (m * a) ≤ Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have hle : Real.exp (a - H) ≤ ‖z‖ ^ 2 := by
    rw [← Real.exp_log hz2]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (a - Real.log (‖z‖ ^ 2))])
  have house_pow_le_pow_house : Real.exp (m * (a - H)) ≤ ‖z‖ ^ (2 * m) := by
    rw [Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hle m
  calc t * Real.exp (m * a) = t * (Real.exp (m * H) * Real.exp (m * (a - H))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ t * (Real.exp (m * H) * ‖z‖ ^ (2 * m)) := by gcongr
    _ = Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by ring

private theorem weighted_integral_comparison (f_is_additive : entropy_admissibility) {U V : structure_with_polynomial_data X n} {J : X → ℂ} (hU : U.connected_branch_chart)
    (hV : U.graded_automorphism V J) (h_ideal_membership_5 : volume (U.p '' {x ∈ U.Ω | x ∉ V.Ω}) = 0) {G g : X → ℂ} {φ : X → ℝ}
    (hG : ContinuousOn G V.Ω) (hφ : ContinuousOn φ V.Ω) (h_g_dominates : ∀ x ∈ V.Ω, g x = G x * J x) :
    U.top_val (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤
      V.top_val (fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
  classical
  obtain ⟨-, -, -, hcov⟩ := f_is_additive.change n X U V J hU hV
  obtain ⟨-, -, -, top_val_eq, -⟩ := hcov X id 1 (cover_has_partition_of_unity U)
  set h : X → ℝ≥0∞ := fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) with hh
  have group_convolution_form : ∀ x, h x = ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := by
    intro x
    rw [hh, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcont : ContinuousOn h (id ⁻¹' V.Ω) := by
    have : h = fun x => ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := funext group_convolution_form
    rw [this]
    exact ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hφ.neg.rexp)
  have hV' : V.top_val h = U.top_val (fun z => ‖J z‖ₑ ^ 2 * h z) := top_val_eq h hcont
  rw [hV']
  have hae : ∀ᵐ ξ ∂(volume : Measure (lifting_data_valuation_ring_axioms n)), ξ ∉ U.p '' {x ∈ U.Ω | x ∉ V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 h_ideal_membership_5
  unfold structure_with_polynomial_data.top_val
  refine lintegral_mono_ae (hae.mono fun ξ hξ => ENNReal.tsum_le_tsum fun x => le_of_eq ?_)
  have hxV : (x : X) ∈ V.Ω := by
    by_contra hx
    exact hξ ⟨x, ⟨x.2.1, hx⟩, x.2.2⟩
  dsimp only
  rw [h_g_dominates x hxV, enorm_mul, mul_pow]
  simp only [hh]
  ring

omit [TopologicalSpace X] in
private theorem weighted_integral_bound_with_sections {V : structure_with_polynomial_data X n} {r k c : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ α : X → ℝ)
    {A P t : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hφ₁ : ∀ x, φ₁ x = φ x + ((c * (n + 1) : ℕ) : ℝ) * α x)
    (hs : ∀ x ∈ V.Ω, max_abs_value s x ≤ A * Real.exp (k * φ x))
    (h_second_component_4 : ∀ x ∈ V.Ω, ‖σ x‖ ^ (2 * c) * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ≤ P * Real.exp (c * α x)) :
    V.top_val (fun x => ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.top_val (fun x => ‖F x‖ₑ ^ 2 * V.integrand s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have existence_special_eigenvector : ∀ x ∈ V.Ω, ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
        ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.integrand s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + squared_norm_sum_main_multivariable_approximation (V.p x) := by unfold squared_norm_sum_main_multivariable_approximation; positivity
    have hL : ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (t * (‖σ x‖ ^ (2 * c)) ^ (n + 1) * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        mul_pow, Real.sq_sqrt ht, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have every_mv_polynomial_is_bounded : (‖σ x‖ ^ (2 * c)) ^ (n + 1) * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1) ≤
        P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) := by
      rw [← mul_pow]
      calc _ ≤ (P * Real.exp (c * α x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (h_second_component_4 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    set S := (‖σ x‖ ^ (2 * c)) ^ (n + 1) with h_s_def_3
    have hS : 0 ≤ S := by positivity
    by_cases house_zero_eq_zero_house_function_and_theta_polynomials : t * S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials, ENNReal.ofReal_zero]; exact zero_le
    have ht' : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · exact absurd (by rw [← h]; ring) house_zero_eq_zero_house_function_and_theta_polynomials
      · exact h
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply house_zero_eq_zero_house_function_and_theta_polynomials
        have : S * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using every_mv_polynomial_is_bounded
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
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
    have h_mul_cancel_2 : S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)) ≤ P ^ (n + 1) * ((1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1))⁻¹ := by
      have h_intro_48 : 0 < (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ h_intro_48, Real.exp_neg]
      calc S * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1)
            = S * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1) * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) *
              (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ :=
            mul_le_mul_of_nonneg_right every_mv_polynomial_is_bounded (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc t * S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)))
          = t * ‖F x‖ ^ 2 * (S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x))) * Real.exp (-φ x) := by ring
      _ ≤ t * ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold structure_with_polynomial_data.top_val
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => existence_special_eigenvector x x.2.1

private theorem pointwise_bound_from_integral_bound (bound : main_pointwise_bound_discriminant_height_main_2) {U : structure_with_polynomial_data X n} {T : local_data_structure_discriminant_height_main X n} {φ : X → ℝ}
    (hU : U.connected_branch_chart) (hT : T.is_valid_path U) (hφ : ContinuousOn φ U.Ω) (hP : T.has_log_norm_bound φ) :
    ∃ C ≥ (0 : ℝ), ∀ (g : X → ℂ) (M : ℝ≥0), U.monodromy_around_circle g →
      U.top_val (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤ M →
      ∀ x ∈ T.V.Ω, T.V.p x ∈ ball T.c T.r → T.ι (T.V.p x) = x →
        ‖g x‖ ^ 2 ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by
  obtain ⟨C, valuation_compat_4, hC⟩ := bound n X U T φ hU hT hφ hP
  have hr : 0 < T.r := hT.2.1
  refine ⟨C / T.r ^ (2 * n), by positivity, ?_⟩
  intro g M hg top_val_eq x hx hb hι
  have lift_finsupp_eq : product_ball (T.V.p x) (fun _ => T.r) = ball (T.V.p x) T.r := by
    ext ζ
    simp only [product_ball, mem_ofPred_eq, mem_ball, dist_eq_norm, pi_norm_lt_iff hr, Pi.sub_apply]
  have coefficients_realizable_as_mvpolynomials : product_ball (T.V.p x) (fun _ => T.r) ⊆ ball T.c (2 * T.r) := by
    rw [lift_finsupp_eq]
    refine ball_subset_ball' ?_
    have := mem_ball.1 hb
    linarith
  have h_approx_cond_2 := hT.2.2
  have threshold_bound_2 : (T.V.pull id).local_section (product_ball (T.V.p x) (fun _ => T.r) ∩ T.image_subring) T.ι := by
    refine ⟨?_, h_approx_cond_2.2.1.mono inter_subset_right, fun ξ hξ => h_approx_cond_2.2.2 ξ hξ.2⟩
    rw [lift_finsupp_eq]
    exact isOpen_ball.inter h_approx_cond_2.1
  have key := hC X id 1 g M (T.V.p x) (fun _ => T.r) T.ι (cover_has_partition_of_unity U) hg top_val_eq (fun _ => hr)
    (transition_map_image_in_target hT hx hb) coefficients_realizable_as_mvpolynomials threshold_bound_2 (fun _ _ => rfl)
  rw [hι, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at key
  have hR : 0 < T.r ^ (2 * n) := by positivity
  calc ‖g x‖ ^ 2 = ‖g x‖ ^ 2 * T.r ^ (2 * n) / T.r ^ (2 * n) := by field_simp
    _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 / T.r ^ (2 * n) := div_le_div_of_nonneg_right key hR.le
    _ = C / T.r ^ (2 * n) * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by ring

private theorem cone_growth_estimate (f_is_additive : entropy_admissibility) (point : bump_function_estimate) (common : pullback_covering_property)
    (bound : main_pointwise_bound_discriminant_height_main_2) {d N c : ℕ} {U : structure_with_polynomial_data X n} {y : X → lifting_data_valuation_ring_axioms d} {κ : X → ℝ} {T : Fin N → local_data_structure_discriminant_height_main X n}
    {σ : Fin N → X → ℂ} {a : Fin N → Fin n → ℕ} (hU : U.connected_branch_chart) (hA : atlas_condition U y κ T σ a c) {Λ : X → ℝ}
    (hc₁ : ContinuousOn (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) U.Ω)
    (hp₁ : ∀ γ, (T γ).has_log_norm_bound (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x))
    (hc₂ : ContinuousOn (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) U.Ω) :
    ∀ (k r : ℕ) (s : Fin r → X → ℂ), 0 < k → (∀ i, s i ∈ U.bounded_function_subalgebra ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω,
      (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.monodromy_around_circle f ∧
        (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x)) ∧
        max_abs_value s x₀ ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x₀) ≤ ‖f x₀‖ ^ 2 := by
  intro k r s hk hs
  classical
  have hon : ∀ γ, (T γ).is_valid_path U := hA.covers.1
  have h_affine_intertwine : ∀ γ, U.graded_automorphism (T γ).V (T γ).J := fun γ => (hon γ).1
  have hVU : ∀ γ, (T γ).V.Ω ⊆ U.Ω := fun γ x hx => by
    obtain ⟨h, -, sym_implies, -⟩ := (h_affine_intertwine γ).2.2.1
    rw [sym_implies] at hx
    exact hx.1
  obtain ⟨h_ideal_membership_5, -, h_second_component_17⟩ := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU h_affine_intertwine
  have h_omega_subset : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := h_second_component_17 X id 1 (cover_has_partition_of_unity U)
  obtain ⟨point_result, point_bound⟩ := point n
  choose algebraic_height_bounds_3 hCs using fun i => (hs i).2.2
  choose computable_function_closure_3 h_aeval_eq_6 using hA.norm_bound_term
  choose cover_data_lift_frame_transfer h_module_ext using fun γ => hA.local_equation_def γ
  choose galois_descent_data_galois_descent_framework h_exists_10 using hA.jacobian
  choose hsb h_sb witness_c using fun γ => pointwise_bound_from_integral_bound bound hU (hon γ) hc₁ (hp₁ γ)
  set A : ℝ := ∑ i, |algebraic_height_bounds_3 i| with ha_def_2
  have h_poly_coeff_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  set M₀ : ℝ := ∑ γ, |point_result| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |computable_function_closure_3 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹
    with h_with
  have h_continuous_bound : 0 ≤ M₀ := Finset.sum_nonneg fun γ _ => by positivity
  set D : ℝ := ∑ γ, ∑ γ', hsb γ' * M₀ * |galois_descent_data_galois_descent_framework γ γ'| with hd_def
  have hD : 0 ≤ D := Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun γ' _ =>
    mul_nonneg (mul_nonneg (h_sb γ') h_continuous_bound) (abs_nonneg _)
  set H : ℝ := ∑ γ, |cover_data_lift_frame_transfer γ| with h_height_def
  set K : ℝ := Real.exp (((c * (n + 2) : ℕ) : ℝ) * H) with h_k_def_2
  refine ⟨K * D, fun x₀ hx₀ cubic_diophantine_bound_for_helper_fn => ?_⟩
  have zero_character_bounded_denominator : 0 ≤ max_abs_value s x₀ := show 0 ≤ ∑ i, ‖s i x₀‖ ^ 2 from Finset.sum_nonneg fun i _ => by positivity
  rcases zero_character_bounded_denominator.eq_or_lt with hq | hq
  · refine ⟨0, fun O τ _ => by simp [Function.comp_def], fun x _ => ?_, ?_⟩
    · simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [← hq, Real.zero_rpow (by positivity)]
      simp

  obtain ⟨γ, h_covers, h_injective_27⟩ := hA.covers.2 x₀ hx₀ cubic_diophantine_bound_for_helper_fn
  have x0_in_omega : x₀ ∈ (T γ).V.Ω := cubic_diophantine_bound_for_helper_fn γ
  have witness_main : (T γ).V.valid_branch_chart := (h_affine_intertwine γ).1
  obtain ⟨-, -, -, hcov⟩ := f_is_additive.change n X U (T γ).V (T γ).J hU (h_affine_intertwine γ)
  obtain ⟨-, minimal_bound_result, -, -, h_partition_unity⟩ := hcov X id 1 (cover_has_partition_of_unity U)
  have smooth_transfer : ∀ f, U.monodromy_around_circle f → (T γ).V.monodromy_around_circle f := fun f hf => minimal_bound_result f hf
  obtain ⟨F, hF, spectrum_map_composition_2, -, top_val_bound⟩ := point_bound X (T γ).V (Fin r) s (k : ℝ)⁻¹ witness_main
    (fun i => smooth_transfer _ (hs i).1) (by positivity) x₀ x0_in_omega hq
  set t : ℝ := max_abs_value s x₀ ^ (k : ℝ)⁻¹ with t_def
  have ht : 0 ≤ t := by positivity
  set G : X → ℂ := fun x => ((Real.sqrt t : ℝ) : ℂ) * σ γ x ^ (c * (n + 1)) * F x with h_zero
  have sigma_sq_le_v : (T γ).V.monodromy_around_circle (σ γ) := smooth_transfer _ (hA.V_smoothness_transfer γ)
  have h_diff_at_zero_3 : (T γ).V.monodromy_around_circle G := fun O τ hτ =>
    ((differentiableOn_const _).mul ((sigma_sq_le_v O τ hτ).pow _)).mul (hF.1 O τ hτ)
  have h_in_span_2 : ∀ x ∈ (T γ).V.Ω, max_abs_value s x ≤ A * Real.exp (k * Λ x) := by
    intro x hx
    show ∑ i, ‖s i x‖ ^ 2 ≤ _
    rw [ha_def_2, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (hCs i x (hVU γ hx)).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hpV : ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + squared_norm_sum_main_multivariable_approximation ((T γ).V.p x)) ≤ |computable_function_closure_3 γ| * Real.exp (c * U.α x) :=
    fun x hx => (h_aeval_eq_6 γ x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have h_top_val_bound_2 : (T γ).V.top_val (fun x => ‖G x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤ ENNReal.ofReal M₀ := by
    have h_num_ne_zero : 0 < A := lt_of_le_of_ne h_poly_coeff_nonneg fun h0 => by
      have := h_in_span_2 x₀ x0_in_omega
      rw [← h0, zero_mul] at this
      linarith
    refine (weighted_integral_bound_with_sections s (σ γ) F (Λ) _ U.α hk h_num_ne_zero (abs_nonneg _) ht (fun x => rfl) h_in_span_2 hpV).trans ?_
    refine (mul_le_mul' le_rfl top_val_bound).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have analytic_at_squared_norm : 1 + squared_norm_sum_main_multivariable_approximation ((T γ).V.p x₀) ≤ 1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2 := by
      have := norm_bound_in_ball h_covers
      linarith
    have helper_prop_in_P : t * max_abs_value s x₀ ^ (-(k : ℝ)⁻¹) = 1 := by
      rw [t_def, Real.rpow_neg zero_character_bounded_denominator, mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne']
    calc t * |computable_function_closure_3 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ * (point_result * (1 + squared_norm_sum_main_multivariable_approximation ((T γ).V.p x₀)) ^ n * max_abs_value s x₀ ^ (-(k : ℝ)⁻¹))
        = (t * max_abs_value s x₀ ^ (-(k : ℝ)⁻¹)) * (point_result * (1 + squared_norm_sum_main_multivariable_approximation ((T γ).V.p x₀)) ^ n * |computable_function_closure_3 γ| ^ (n + 1) *
          A ^ (k : ℝ)⁻¹) := by ring
      _ ≤ 1 * (|point_result| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |computable_function_closure_3 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) := by
          rw [helper_prop_in_P, one_mul, one_mul]
          have quadratic_form_real_part_nonnegativity : 0 ≤ squared_norm_sum_main_multivariable_approximation ((T γ).V.p x₀) := show 0 ≤ ∑ i, ‖(T γ).V.p x₀ i‖ ^ 2 from
            Finset.sum_nonneg fun i _ => by positivity
          have h1 : point_result * (1 + squared_norm_sum_main_multivariable_approximation ((T γ).V.p x₀)) ^ n ≤ |point_result| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n :=
            mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith) analytic_at_squared_norm n) (by positivity) (abs_nonneg _)
          have h2 : 0 ≤ |computable_function_closure_3 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by positivity
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 h2
      _ ≤ M₀ := by
          rw [one_mul, h_with]
          exact Finset.single_le_sum (f := fun γ => |point_result| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n *
            |computable_function_closure_3 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) (fun γ _ => by positivity) (Finset.mem_univ γ)

  have h_continuous_on_9 : ContinuousOn G (T γ).V.Ω := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X (T γ).V witness_main).2.2.2.2.2.1 G h_diff_at_zero_3
  have continuous_on_sigma : ContinuousOn (σ γ) (T γ).V.Ω := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X (T γ).V witness_main).2.2.2.2.2.1 _ sigma_sq_le_v
  have h_g_in_adjoin : G ∈ (T γ).V.submatrix_adjugate_row (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) :=
    ⟨h_diff_at_zero_3, fun x hx => by simp [h_zero, hF.2.1 x hx], lt_of_le_of_lt h_top_val_bound_2 ENNReal.ofReal_lt_top⟩
  obtain ⟨hadj, -, -, -⟩ := h_partition_unity _ hc₁
  obtain ⟨g, hg, h_g_dominates⟩ := hadj G h_g_in_adjoin
  have h_top_val : U.top_val (fun x => ‖g x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤
      ((Real.toNNReal M₀ : ℝ≥0) : ℝ≥0∞) := by
    refine le_trans (weighted_integral_comparison f_is_additive hU (h_affine_intertwine γ) ?_ h_continuous_on_9 (hc₁.mono (hVU γ)) h_g_dominates) h_top_val_bound_2
    refine measure_mono_null (image_mono ?_) h_ideal_membership_5
    exact fun x hx => ⟨hx.1, γ, hx.2⟩
  set f₁ : X → ℂ := fun x => σ γ x ^ c * G x with def_f1
  have diff_at_zero : (T γ).V.monodromy_around_circle f₁ := fun O τ hτ => ((sigma_sq_le_v O τ hτ).pow _).mul (h_diff_at_zero_3 O τ hτ)
  have h_cont_on_f1 : ContinuousOn f₁ (T γ).V.Ω := (continuous_on_sigma.pow c).mul h_continuous_on_9
  have h_common_result : ∀ x ∈ {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω},
      ‖f₁ x‖ ^ 2 ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
    rintro x ⟨hxU, hx_mem_3⟩
    obtain ⟨γ', hxb, h_cover_15⟩ := hA.covers.2 x hxU hx_mem_3
    have quadratic_form_bound_by_rank := witness_c γ' g (Real.toNNReal M₀) hg.1 h_top_val x (hx_mem_3 γ') hxb h_cover_15
    rw [Real.coe_toNNReal _ h_continuous_bound] at quadratic_form_bound_by_rank
    have hj := h_exists_10 γ γ' _ (transition_map_image_in_target (hon γ') (hx_mem_3 γ') hxb) x (hx_mem_3 γ) h_cover_15.symm
    have left_kernel_of_one_minus_eps : 0 < ‖(T γ).J x‖ ^ 2 := by
      have := (h_affine_intertwine γ).2.2.2.2.2.1 x (hx_mem_3 γ)
      positivity
    have hgx : g x = G x * (T γ).J x := h_g_dominates x (hx_mem_3 γ)
    have key := inequality_cross_product (S := ‖σ γ x‖ ^ (2 * c)) (G2 := ‖G x‖ ^ 2) (by positivity) left_kernel_of_one_minus_eps
      (mul_nonneg (mul_nonneg (h_sb γ') h_continuous_bound) (Real.exp_pos _).le)
      (by rw [hgx, norm_mul, mul_pow] at quadratic_form_bound_by_rank; exact quadratic_form_bound_by_rank) hj
    have f1_norm_sq_eq : ‖f₁ x‖ ^ 2 = ‖σ γ x‖ ^ (2 * c) * ‖G x‖ ^ 2 := by
      rw [def_f1, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    have log_height_bound : hsb γ' * M₀ * |galois_descent_data_galois_descent_framework γ γ'| ≤ D := by
      rw [hd_def]
      refine le_trans ?_ (Finset.single_le_sum (f := fun γ => ∑ γ', hsb γ' * M₀ * |galois_descent_data_galois_descent_framework γ γ'|)
        (fun γ _ => Finset.sum_nonneg fun γ' _ => mul_nonneg (mul_nonneg (h_sb γ') h_continuous_bound) (abs_nonneg _))
        (Finset.mem_univ γ))
      exact Finset.single_le_sum (f := fun γ' => hsb γ' * M₀ * |galois_descent_data_galois_descent_framework γ γ'|)
        (fun γ' _ => mul_nonneg (mul_nonneg (h_sb γ') h_continuous_bound) (abs_nonneg _)) (Finset.mem_univ γ')
    have exp_nilpotent_intertiner : Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) * Real.exp (c * U.α x) =
        Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [f1_norm_sq_eq]
    refine key.trans ?_
    calc hsb γ' * M₀ * Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          (galois_descent_data_galois_descent_framework γ γ' * Real.exp (c * U.α x))
        = (hsb γ' * M₀ * galois_descent_data_galois_descent_framework γ γ') * (Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          Real.exp (c * U.α x)) := by ring
      _ ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
          rw [exp_nilpotent_intertiner]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ log_height_bound) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (h_sb γ') h_continuous_bound)

  have continuous_bound_ext := continuous_bound_extension h_cont_on_f1 (hc₂.mono (hVU γ)) (fun x hx => hx.2 γ) ((hVU γ).trans h_omega_subset) h_common_result
  have h_in_bounded_set_2 : f₁ ∈ (T γ).V.bounded_function_subalgebra (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) :=
    ⟨diff_at_zero, fun x hx => by simp [def_f1, h_zero, hF.2.1 x hx], D, continuous_bound_ext⟩
  obtain ⟨-, hbdd, -, -⟩ := h_partition_unity _ hc₂
  obtain ⟨fU, hfU, fu_property⟩ := hbdd f₁ h_in_bounded_set_2
  have h_cont : ContinuousOn fU U.Ω := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1).2.2.2.2.2.1 fU hfU.1
  have h_continuous_bound_2 := continuous_bound_extension h_cont hc₂ (fun x hx => hx.1) h_omega_subset fun x hx => by
    rw [fu_property (hx.2 γ)]
    exact h_common_result x hx
  have hK : 0 ≤ K := (Real.exp_pos _).le
  refine ⟨fun x => ((Real.sqrt K : ℝ) : ℂ) * fU x, fun O τ hτ => (differentiableOn_const _).mul (hfU.1 O τ hτ),
    fun x hx => ?_, ?_⟩
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h_continuous_bound_2 x hx) hK
  · have image_in_target := transition_map_image_in_target (hon γ) x0_in_omega h_covers
    obtain ⟨h_sigma_exists_2, hH⟩ := h_module_ext γ _ image_in_target
    simp only [Function.comp_apply, h_injective_27] at h_sigma_exists_2 hH
    have height_bound : |U.α x₀ - Real.log (‖σ γ x₀‖ ^ 2)| ≤ H := hH.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun γ => |cover_data_lift_frame_transfer γ|) (fun γ _ => abs_nonneg _) (Finset.mem_univ γ)))
    have complex_sign_to_zmod2 : ‖fU x₀‖ ^ 2 = t * ‖σ γ x₀‖ ^ (2 * (c * (n + 2))) := by
      rw [fu_property x0_in_omega, def_f1, h_zero]
      simp only [spectrum_map_composition_2, mul_one, norm_mul, norm_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
      ring
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, complex_sign_to_zmod2]
    exact exponential_power_inequality_discriminant_height_main h_sigma_exists_2 height_bound ht

theorem cone_main_result_proof : cone_exactness_condition_chain := by
  intro h principal n d N c X _ U y κ T σ a hU hy hA Λ hΛ hP
  have f_is_additive := h.f_is_additive
  have mod := f_is_additive.weakly_differentiable_of_norm_bounded n X U hU.1
  have hα : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := mod.2.2.2.2.2.2.1
  have h_cong_lift : ∀ m : ℕ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m
    have : (fun x => Λ x + (m : ℝ) * U.α x) = Λ + (m : ℝ) • U.α := by
      funext x
      simp [smul_eq_mul]
    rw [this]
    exact add_mem hΛ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
  have hcont : ∀ m : ℕ, ContinuousOn (fun x => Λ x + (m : ℝ) * U.α x) U.Ω :=
    fun m => (mod.2.2.2.2.2.2.2.2 _ (h_cong_lift m)).1
  have hPα : ∀ γ, (T γ).has_log_norm_bound U.α := by
    intro γ
    obtain ⟨hch, -, threshold_bound_2⟩ := hA.covers.1 γ
    refine ⟨σ γ ∘ (T γ).ι, ?_, hA.local_equation_def γ⟩
    exact ((f_is_additive.change n X U (T γ).V (T γ).J hU hch).2.2.2 X id 1 (cover_has_partition_of_unity U)).2.1 _ (hA.V_smoothness_transfer γ) _ _ threshold_bound_2
  have assoc_prime_loc : ∀ (m : ℕ) γ, (T γ).has_log_norm_bound (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m γ
    have := ((principal n X U Λ U.α).2.1 (T γ) (m : ℤ)).2 (hP γ) (hPα γ)
    convert this using 2 with x
  intro k r s hk hs
  obtain ⟨C, hC⟩ := cone_growth_estimate f_is_additive h.point h.common h.lintegral_tsum_ite_eq_change_of_vars hU hA (hcont _) (assoc_prime_loc _ ·)
    (hcont _) k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have hon : ∀ γ, (T γ).is_valid_path U := hA.covers.1
  obtain ⟨-, -, h_second_component_17⟩ := h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hon γ).1
  have h_omega_subset : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := h_second_component_17 X id 1 (cover_has_partition_of_unity U)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ i, ContinuousOn (s i) U.Ω := fun i => (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1).2.2.2.2.2.1 _ (hs i).1
  have h_continuous_at_2 : ContinuousOn U.α U.Ω := (mod.2.2.2.2.2.2.2.2 _ (Submodule.subset_span hα)).1
  have hsq : ContinuousOn (max_abs_value s) U.Ω := by
    show ContinuousOn (fun x => ∑ i, ‖s i x‖ ^ 2) U.Ω
    exact continuousOn_finsetSum _ fun i _ => ((eval2_homogeneous_scaling_compatible_embedding_lifting i).norm.pow 2)
  have hG : ContinuousOn (fun x => max_abs_value s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    (hsq.rpow_const fun _ _ => Or.inr (by positivity)).mul (continuousOn_const.mul h_continuous_at_2).rexp
  exact h.limit n X U _ _ _ C hU.1 (h_cong_lift _) hG (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀
    ⟨hx₀, h_omega_subset hx₀⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
