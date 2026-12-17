import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open Metric Set

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure
open main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

section Algebra
variable {y : Fin d → K} (A : extended_polynomial_valuation_conditions k y n) {R : Subalgebra k K}

private lemma sigma_b_divides_coefficient (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma ring_b_le_R (hR : A.tendsto_cubic_bound R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma N_pos {c : ℕ} (hc : A.consistency c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end Algebra

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma val_agrees_with_phi_height_bound_roth_theorem_2 {s : K} (hs : s ∈ R) (φ : complex_points_of_subalgebra R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [complex_points_of_subalgebra.val, hs, dite_true]

private lemma ring_hom_preserves_one_discriminant_height_main (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma valuation_val_mul {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : complex_points_of_subalgebra R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 (R.mul_mem hs ht), val_agrees_with_phi_height_bound_roth_theorem_2 hs, val_agrees_with_phi_height_bound_roth_theorem_2 ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma ring_hom_preserves_pow_discriminant_height_main {s : K} (hs : s ∈ R) (m : ℕ) (φ : complex_points_of_subalgebra R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 (R.pow_mem hs m), val_agrees_with_phi_height_bound_roth_theorem_2 hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma ring_hom_invertible_nonzero {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : complex_points_of_subalgebra R) : φ.val s ≠ 0 := by
  intro h
  have := valuation_val_mul hs hs' φ
  rw [mul_inv_cancel₀ h0, ring_hom_preserves_one_discriminant_height_main, h, zero_mul] at this
  exact one_ne_zero this

private lemma evaluation_map_continuous_on_complex_points (s : K) : Continuous fun φ : complex_points_of_subalgebra R => φ.val s := by
  have : Continuous fun φ : complex_points_of_subalgebra R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

section ideal_rank_bound
variable {y : Fin d → K} (A : extended_polynomial_valuation_conditions k y n) {R : Subalgebra k K} {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n}

private lemma cone_coefficient_bounded {b : Fin A.N} {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n} (hT : A.local_chart_compatibility b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.image_subring, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, ht_second_component⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((evaluation_map_continuous_on_complex_points (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (ht_second_component ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

private lemma log_one_plus_norm_identity_on_complex_points (φ : complex_points_of_subalgebra R) : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (A.w ∘ A.o)) = 1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag A.next_w) := by
  simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.evaluate_tag, Function.comp_apply, Fin.sum_univ_succ, A.one, ring_hom_preserves_one_discriminant_height_main, norm_one, one_pow, extended_polynomial_valuation_conditions.next_w]

private lemma cone_sigma_norm_bound (hR : A.tendsto_cubic_bound R) (hB : weak_weight_structure R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : complex_points_of_subalgebra R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag A.next_w)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [log_one_plus_norm_identity_on_complex_points A φ])⟩

private lemma potential_composition_property (hR : A.tendsto_cubic_bound R) (hU : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) {b : Fin A.N} {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n}
    (hT : A.local_chart_compatibility b T) : T.filtration_isomorphic U.α (complex_points_of_subalgebra.val (A.σ b) ∘ T.ι) := by
  have h_sigma_prop : A.σ b ∈ R := hR.1 (A.s b)
  have h_sigma_exists_2 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => cone_coefficient_bounded A hT (sigma_b_divides_coefficient A b (A.o i))
  obtain ⟨B, hB⟩ := cone_sigma_norm_bound A hR hU.height_one_set b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have frame_derivative_formula : x.val (A.σ b) ≠ 0 := ring_hom_invertible_nonzero h_sigma_prop (hR.2.2 b).1 h_sigma_exists_2 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + squared_norm_sum_main_multivariable_approximation (x.evaluate_tag A.next_w) := by unfold squared_norm_sum_main_multivariable_approximation; positivity
  have bound_monotone_exponent : 1 + squared_norm_sum_main_multivariable_approximation (x.evaluate_tag A.next_w) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← log_one_plus_norm_identity_on_complex_points A x]
    calc ∑ i, ‖x.evaluate_tag (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.evaluate_tag (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← valuation_val_mul h_sigma_prop (ring_b_le_R A hR b (sigma_b_divides_coefficient A b (A.o i))), mul_div_cancel₀ _ h_sigma_exists_2]; rfl
          rw [he, norm_mul, mul_pow]
          gcongr
          exact hC i ζ hζ
      _ ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; gcongr; linarith
  have h_equiv : ‖x.val (A.σ b)‖ ^ 2 ≤ max B 1 * (1 + squared_norm_sum_main_multivariable_approximation (x.evaluate_tag A.next_w)) :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  have hα : U.α x = Real.log (1 + squared_norm_sum_main_multivariable_approximation (x.evaluate_tag A.next_w)) := by simp only [structure_with_polynomial_data.α, hU.proj]
  refine ⟨frame_derivative_formula, ?_⟩
  rw [Function.comp_apply, hα, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log ht bound_monotone_exponent
    rw [Real.log_mul hM.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]
  · have h := Real.log_le_log hs h_equiv
    rw [Real.log_mul hB'.ne' ht.ne'] at h
    linarith [le_max_right (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]

private lemma cone_differentiability {ξ : Fin n → K} {D : Fin n → Derivation k K K} (hU : main_hypotheses_bundle_discriminant_height_main U ξ D)
    {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n} (hon : T.is_valid_path U) {s : K} (hs : s ∈ R) :
    DifferentiableOn ℂ (complex_points_of_subalgebra.val s ∘ T.ι) T.image_subring :=
  (hon.1.2.2.2.1 _ (hU.weakly_differentiable_of_norm_bounded s hs)).1 T.image_subring T.ι hon.2.2

private lemma cone_log_valuation_filtration_isomorphism (hR : A.tendsto_cubic_bound R) {b : Fin A.N} {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n} (hT : A.local_chart_compatibility b T)
    {r : ℕ} (w : Fin r → K) {s : K} (hs0 : s ≠ 0) (h_rs_bound : s ∈ R) (h_inv_in_ring_4 : s⁻¹ ∈ R) (hw : ∀ j, w j / s ∈ A.ring b)
    {j : Fin r} (hj : s / w j ∈ A.ring b) (hj0 : w j ≠ 0) :
    T.filtration_isomorphic (fun φ => Real.log (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag w))) (complex_points_of_subalgebra.val s ∘ T.ι) := by
  choose M hM using fun i => cone_coefficient_bounded A hT (hw i)
  obtain ⟨M₀, h_continuous_bound⟩ := cone_coefficient_bounded A hT hj
  have ratio_in_ring : ∀ i, w i / s ∈ R := fun i => ring_b_le_R A hR b (hw i)
  have h_partial_choice : ∀ i, w i ∈ R := fun i => by
    simpa only [div_mul_cancel₀ _ hs0] using R.mul_mem (ratio_in_ring i) h_rs_bound
  have hM1 : 0 < ∑ i, M i ^ 2 + 1 := by positivity
  have hM2 : 0 < max M₀ 1 ^ 2 := by positivity
  refine ⟨max (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have frame_derivative_formula : x.val s ≠ 0 := ring_hom_invertible_nonzero h_rs_bound h_inv_in_ring_4 hs0 x
  have hs : 0 < ‖x.val s‖ ^ 2 := by positivity
  have he : ∀ i, x.val (w i) = x.val (w i / s) * x.val s := fun i => by
    rw [← valuation_val_mul (ratio_in_ring i) h_rs_bound, div_mul_cancel₀ _ hs0]
  have bound_monotone_exponent : squared_norm_sum_main_multivariable_approximation (x.evaluate_tag w) ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
    calc squared_norm_sum_main_multivariable_approximation (x.evaluate_tag w) = ∑ i, ‖x.val (w i / s)‖ ^ 2 * ‖x.val s‖ ^ 2 := by
          simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.evaluate_tag, he, norm_mul, mul_pow]
      _ ≤ ∑ i, M i ^ 2 * ‖x.val s‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by gcongr; exact hM i ζ hζ
      _ ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
          rw [← Finset.sum_mul]; gcongr; linarith
  have h_equiv : ‖x.val s‖ ^ 2 ≤ max M₀ 1 ^ 2 * squared_norm_sum_main_multivariable_approximation (x.evaluate_tag w) := by
    have hsj : x.val s = x.val (s / w j) * x.val (w j) := by
      rw [← valuation_val_mul (ring_b_le_R A hR b hj) (h_partial_choice j), div_mul_cancel₀ _ hj0]
    have hle : ‖x.val (w j)‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (x.evaluate_tag w) :=
      Finset.single_le_sum (f := fun i => ‖x.evaluate_tag w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    rw [hsj, norm_mul, mul_pow]
    gcongr
    exact (h_continuous_bound ζ hζ).trans (le_max_left _ _)
  have hn : 0 < squared_norm_sum_main_multivariable_approximation (x.evaluate_tag w) := by
    by_contra h
    nlinarith [not_lt.mp h]
  refine ⟨frame_derivative_formula, ?_⟩
  rw [Function.comp_apply, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log hn bound_monotone_exponent
    rw [Real.log_mul hM1.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]
  · have h := Real.log_le_log hs h_equiv
    rw [Real.log_mul hM2.ne' hn.ne'] at h
    linarith [le_max_right (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]

end ideal_rank_bound

section cone_ring_condition_transfer_cone_fundamental_theory_2
variable (A : cone_type k K n) {R : Subalgebra k K} {U : structure_with_polynomial_data (complex_points_of_subalgebra R) n}

private lemma cone_weighted_sum_in_cone {c : ℕ} (hc : A.consistency c) (hR : A.tendsto_cubic_bound R) (hU : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D)
    {ω : Fin A.N → K} (hω : cone_ring_condition A c ω) (h_tau_7 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) :
    U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (nonempty_gluing_data A U c ω + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (h_tau_7 b).1
  refine ⟨A.N, fun b => complex_points_of_subalgebra.val (A.σ b ^ c * ω b), fun b => hU.weakly_differentiable_of_norm_bounded _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have kernel_nonzero : ∀ b, x.val (A.σ b ^ c * ω b) ≠ 0 := fun b => by
      refine ring_hom_invertible_nonzero (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (hω b).1) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (h_tau_7 b).2
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * ω b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, N_pos A hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (kernel_nonzero _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nonempty_gluing_data, sub_add_cancel]
    rfl

private lemma cone_omega_weighted_valuation_filtration_isomorphism {c : ℕ} (hR : A.tendsto_cubic_bound R) (hU : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) {ω : Fin A.N → K}
    (hω : cone_ring_condition A c ω) (h_tau_7 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) {b : Fin A.N} {T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n}
    (hT : A.local_chart_compatibility b T) : T.filtration_isomorphic (nonempty_gluing_data A U c ω) (complex_points_of_subalgebra.val (ω b) ∘ T.ι) := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (h_tau_7 b).1
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (ω b' / ω b) ∈ A.ring b := fun b' => (hω b').2 b
  choose M hM using fun b' => cone_coefficient_bounded A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := potential_composition_property A hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨h_sigma_exists_2, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at h_sigma_exists_2 hα ⊢
  set x := T.ι ζ
  have l_pos : x.val (ω b) ≠ 0 := ring_hom_invertible_nonzero (h_tau_7 b).1 (h_tau_7 b).2 (hω b).1 x
  refine ⟨l_pos, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * ω b')‖ ^ 2 with ht
  have hS : squared_norm_sum_main_multivariable_approximation (x.evaluate_tag fun b' => A.σ b' ^ c * ω b') = ∑ b', t b' := rfl
  have product_valuation_bound_relation_valuation_construction : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (ω b)‖ ^ 2 := by
    simp only [ht, valuation_val_mul (R.pow_mem (hσ b) c) (h_tau_7 b).1, ring_hom_preserves_pow_discriminant_height_main (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have h_t_pow_nonneg : 0 < t b := by rw [product_valuation_bound_relation_valuation_construction]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * ω b' = ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * (A.σ b ^ c * ω b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 : ω b ≠ 0 := (hω b).1
      rw [div_pow]; field_simp
    have frame_derivative_formula : x.val (A.σ b' ^ c * ω b') =
        x.val ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * x.val (A.σ b ^ c * ω b) := by
      rw [hK, valuation_val_mul (ring_b_le_R A hR b (hg b')) (hF b)]
    simp only [ht, frame_derivative_formula, norm_mul, mul_pow]
    gcongr
    exact hM b' ζ hζ
  have h_s_le_bound : ∑ b', t b' ≤ (∑ b', M b' ^ 2) * t b := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b' _ => hle b'
  have h_mult_bound_sum : t b ≤ ∑ b', t b' := Finset.single_le_sum (fun b' _ => by positivity) (Finset.mem_univ b)
  have omega1_relation : 0 < ∑ b', M b' ^ 2 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have h_log_nonneg_10 : Real.log (t b) ≤ Real.log (∑ b', t b') := Real.log_le_log h_t_pow_nonneg h_mult_bound_sum
  have h_log_two_nonneg : Real.log (∑ b', t b') ≤ Real.log (∑ b', M b' ^ 2) + Real.log (t b) := by
    rw [← Real.log_mul omega1_relation.ne' h_t_pow_nonneg.ne']; exact Real.log_le_log (h_t_pow_nonneg.trans_le h_mult_bound_sum) h_s_le_bound
  have w_log_t : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (ω b)‖ ^ 2) := by
    rw [product_valuation_bound_relation_valuation_construction, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold nonempty_gluing_data
  rw [hS, abs_le]
  constructor <;> nlinarith

end cone_ring_condition_transfer_cone_fundamental_theory_2

theorem cone_main_result_cone_fundamental_theory_7 : cone_weights_condition := by
  intro _ k K _ _ _ _ n c A R U hc hR hU
  refine ⟨fun ω hω h_tau_7 => ⟨cone_weighted_sum_in_cone A hc hR hU hω h_tau_7,
    fun b T hT _ => cone_omega_weighted_valuation_filtration_isomorphism A hR hU hω h_tau_7 hT⟩, fun b T hT hon => ⟨fun s hs =>
    cone_differentiability hU hon hs, fun r w s hs0 h_rs_bound h_inv_in_ring_4 hw ⟨j, hj, hj0⟩ =>
    cone_log_valuation_filtration_isomorphism A hR hT w hs0 h_rs_bound h_inv_in_ring_4 hw hj hj0⟩⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
