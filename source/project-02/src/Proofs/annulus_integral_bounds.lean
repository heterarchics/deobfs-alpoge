import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace annulus_integral_bounds

def annulus (R : ℝ) : Set ℂ := ball (0 : ℂ) (R + 1) \ closedBall 0 R

lemma is_measurable_sphere_like_set (R : ℝ) : MeasurableSet (annulus R) :=
  measurableSet_ball.diff measurableSet_closedBall

lemma sphere_like_set_finite_volume (R : ℝ) : volume (annulus R) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma sphere_like_set_positive_volume (R : ℝ) (hR : 0 ≤ R) : 0 < volume (annulus R) := by
  refine (isOpen_ball.sdiff isClosed_closedBall).measure_pos (μ := volume) ?_
  refine ⟨((R + 1 / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

lemma sphere_like_set_integral_power_vanishes (R : ℝ) (i : ℕ) (hi : 0 < i) : ∫ T in annulus R, T ^ i = 0 := by
  set L : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (Real.pi / i)) with hessian_def
  have h_root_of_unity : ((Circle.exp (Real.pi / i) : Circle) : ℂ) ^ i = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    have : (i : ℂ) * (↑(Real.pi / i) * Complex.I) = Real.pi * Complex.I := by
      have : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hpre : L ⁻¹' annulus R = annulus R := by
    ext T
    simp only [annulus, mem_preimage, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      L.norm_map]
  have := hL.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding (fun T => T ^ i) (annulus R)
  rw [hpre] at this
  simp only [hessian_def, rotation_apply, mul_pow, h_root_of_unity] at this
  rw [integral_const_mul] at this
  linear_combination (-1 / 2 : ℂ) * this

lemma sphere_like_set_integral_polynomial (R : ℝ) (Q : ℂ[X]) :
    ∫ T in annulus R, Q.eval T = (volume (annulus R)).toReal * Q.coeff 0 := by
  have hint : ∀ i, IntegrableOn (fun T : ℂ => Q.coeff i * T ^ i) (annulus R) := fun i =>
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 (R + 1))
      (by fun_prop)).mono_set (sdiff_subset.trans ball_subset_closedBall)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  rw [Finset.sum_eq_single 0]
  · simp [measureReal_def]
  · intro i _ hi; rw [integral_const_mul, sphere_like_set_integral_power_vanishes R i (Nat.pos_of_ne_zero hi), mul_zero]
  · intro h; simp at h

lemma posdef_matrix_det_lower_bound {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (K : ℝ) (hK : 0 < K)
    (h : ∀ c : Fin g → ℂ, ∑ b, ‖c b‖ ^ 2 ≤ K * (star c ⬝ᵥ H.mulVec c).re) :
    K⁻¹ ^ g ≤ H.det.re := by
  have hh := hH.1
  have hasFDeriv_re_of_hasDerivAt : H.det.re = ∏ i, hh.eigenvalues i := by
    rw [hh.det_eq_prod_eigenvalues]
    rw [← RCLike.ofReal_prod]; rfl
  rw [hasFDeriv_re_of_hasDerivAt]
  calc K⁻¹ ^ g = ∏ _i : Fin g, K⁻¹ := by simp
    _ ≤ ∏ i, hh.eigenvalues i := ?_
  gcongr with i
  have frame_derivative_formula := h (hh.eigenvectorBasis i)
  have he := hh.eigenvalues_eq i
  have hn : ∑ b, ‖(hh.eigenvectorBasis i) b‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hh.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [hn] at frame_derivative_formula
  simp only [RCLike.re_to_complex] at he
  rw [← he] at frame_derivative_formula
  rw [inv_le_iff_one_le_mul₀' hK]; linarith

end annulus_integral_bounds

namespace annulus_integral_bounds

lemma hahn_series_order_of_pole {k : ℕ} {y : ℂ⸨X⸩} (h : leading_term_at_k k y) : y.order = -(k : ℤ) := by
  have hy : y ≠ 0 := by
    intro h0; have := h.1; rw [h0] at this; simp at this
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)
  · by_contra hlt
    push Not at hlt
    have h1 := h.2 _ hlt
    rw [← HahnSeries.leadingCoeff_eq] at h1
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy h1

lemma j_map_adjoin_has_nonneg_order {z : ℂ⸨X⸩} (hz : z ≠ 0) (h : ∀ n < 0, z.coeff n = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have h1 := h _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h1
  exact HahnSeries.leadingCoeff_ne_zero.mpr hz h1

lemma cancel_pole_factor_from_product {k : ℕ} {φ z : ℂ⸨X⸩} (hφ : leading_term_at_k k φ)
    (h : ∀ n < -(k : ℤ), (z * φ).coeff n = 0) : ∀ n < 0, z.coeff n = 0 := by
  intro n hn
  by_contra hz
  have norm_nonneg_z : z ≠ 0 := by rintro rfl; simp at hz
  have ho : z.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hz
  have hm := HahnSeries.coeff_mul_order_add_order z φ
  rw [hahn_series_order_of_pole hφ] at hm
  rw [h _ (by omega)] at hm
  have hφ1 : φ.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hahn_series_order_of_pole hφ, hφ.1]
  rw [hφ1, mul_one] at hm
  exact HahnSeries.leadingCoeff_ne_zero.mpr norm_nonneg_z hm.symm

lemma product_nonneg_series_coeff_neg_one {u ω : ℂ⸨X⸩} (hu : ∀ n < 0, u.coeff n = 0) (hω : ∀ n < 0, ω.coeff n = 0) :
    (u * ω).coeff (-1) = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases h_orthogonal_nilpotent : ω = 0
  · simp [h_orthogonal_nilpotent]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 h_orthogonal_nilpotent]
  have := j_map_adjoin_has_nonneg_order hu0 hu
  have := j_map_adjoin_has_nonneg_order h_orthogonal_nilpotent hω
  omega

lemma quotient_coeff_at_neg_one {k : ℕ} (n : ℤ) {φ y ω : ℂ⸨X⸩} (hφ : leading_term_at_k k φ) (hω : ∀ m < 0, ω.coeff m = 0)
    (hy : ∀ m < -(k : ℤ), (y - φ * HahnSeries.single (-n) 1).coeff m = 0) :
    (y * ω / φ).coeff (-1) = ω.coeff (n - 1) := by
  have phi_bound : φ ≠ 0 := by
    intro h0; have := hφ.1; rw [h0] at this; simp at this
  set δ := y - φ * HahnSeries.single (-n) 1 with hδ
  have hsplit : y * ω / φ = HahnSeries.single (-n) 1 * ω + (δ / φ) * ω := by
    rw [hδ]; field_simp; ring
  have hq : ∀ m < 0, (δ / φ).coeff m = 0 := by
    apply cancel_pole_factor_from_product hφ
    rw [div_mul_cancel₀ _ phi_bound]; exact hy
  rw [hsplit, HahnSeries.coeff_add, product_nonneg_series_coeff_neg_one hq hω, add_zero]
  have := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := ω) (a := n - 1) (b := -n)
  rw [show n - 1 + -n = -1 by ring, one_mul] at this
  exact this

def map_data {R : Type} [CommRing R] (ρ : R →+* ℂ) : R⸨X⸩ →+* ℂ⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* ℂ)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

lemma hahn_series_map_ring_hom_apply_hahn_series_integralize {R : Type} [CommRing R] (ρ : R →+* ℂ) (y : R⸨X⸩) : map_data ρ y = y.map ρ := rfl

lemma hahn_series_map_ring_hom_aeval {R : Type} [CommRing R] (ρ : R →+* ℂ) (P : R[X]) (φ : R⸨X⸩) :
    map_data ρ (aeval φ P) = aeval (map_data ρ φ) (P.map ρ) := by
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext a n
  simp only [RingHom.comp_apply, hahn_algebra_map_single_zero, hahn_series_map_ring_hom_apply_hahn_series_integralize]
  show ρ ((HahnSeries.single (0 : ℤ) a).coeff n) = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

def bounded_function_subalgebra (P : Type) : Subalgebra ℂ (P → ℂ) where
  carrier := {h | ∃ M, ∀ p, ‖h p‖ ≤ M}
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M * N, fun p => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM p) (hN p) (norm_nonneg _) ((norm_nonneg _).trans (hM p))
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun p => (norm_add_le _ _).trans (add_le_add (hM p) (hN p))⟩
  algebraMap_mem' c := ⟨‖c‖, fun p => le_of_eq (by simp)⟩

abbrev ev {P : Type} (p : P) : bounded_function_subalgebra P →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp (bounded_function_subalgebra P).val.toRingHom

lemma ev_apply_eq_coe {P : Type} (p : P) (h : bounded_function_subalgebra P) : ev p h = (h : P → ℂ) p := rfl

lemma eval_bounded_on_ball {P : Type} (Q : (bounded_function_subalgebra P)[X]) (R : ℝ) :
    ∃ M, ∀ p (T : ℂ), ‖T‖ ≤ R → ‖Q.eval₂ (ev p) T‖ ≤ M := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((Q.coeff i : bounded_function_subalgebra P) : P → ℂ) p‖ ≤ M := fun i => (Q.coeff i).2
  choose M hM using hc
  refine ⟨∑ i ∈ Finset.range (Q.natDegree + 1), |M i| * |R| ^ i, fun p T hT => ?_⟩
  rw [eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow, ev_apply_eq_coe]
  exact mul_le_mul ((hM i p).trans (le_abs_self _))
    (pow_le_pow_left₀ (norm_nonneg _) (hT.trans (le_abs_self _)) i) (by positivity) (abs_nonneg _)

lemma monic_eval_lower_bound {P : Type} (χ : (bounded_function_subalgebra P)[X]) (hχ : χ.Monic) :
    ∃ R ≥ (1 : ℝ), ∀ p (T : ℂ), R ≤ ‖T‖ → 1 ≤ ‖χ.eval₂ (ev p) T‖ := by
  have hc : ∀ i, ∃ M, ∀ p, ‖((χ.coeff i : bounded_function_subalgebra P) : P → ℂ) p‖ ≤ M := fun i => (χ.coeff i).2
  choose M hM using hc
  set n := χ.natDegree
  set M' := ∑ i ∈ Finset.range n, |M i|
  have hM' : 0 ≤ M' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M' + 1, by linarith, fun p T hT => ?_⟩
  have analytic_approx : 1 ≤ ‖T‖ := by linarith
  have hsum : ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤ M' * ‖T‖ ^ (n - 1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, ev_apply_eq_coe]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    exact mul_le_mul ((hM i p).trans (le_abs_self _)) (pow_le_pow_right₀ analytic_approx hi')
      (by positivity) (abs_nonneg _)
  have heval : χ.eval₂ (ev p) T = T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i := by
    conv_lhs => rw [hχ.as_sum]
    simp [eval₂_finsetSum, n]
  rw [heval]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have house_pow_le_pow_house : ‖T‖ ^ n = ‖T‖ * ‖T‖ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : 1 ≤ ‖T‖ ^ (n - 1) := one_le_pow₀ analytic_approx
  have h2 : ‖T ^ n‖ - ‖∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ ≤
      ‖T ^ n + ∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i‖ := by
    have := norm_sub_norm_le (T ^ n) (-(∑ i ∈ Finset.range n, ev p (χ.coeff i) * T ^ i))
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_pow, house_pow_le_pow_house] at h2
  nlinarith

end annulus_integral_bounds

namespace annulus_integral_bounds

lemma young_inequality_variant (u h ε : ℝ) (hε : 0 < ε) : u * h ≤ u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) := by
  have h0 : 0 ≤ (u * ε - h) ^ 2 / (2 * ε) := by positivity
  have e : (u * ε - h) ^ 2 / (2 * ε) = u ^ 2 * ε / 2 + h ^ 2 / (2 * ε) - u * h := by
    field_simp; ring
  linarith

lemma epsilon_optimization_bound {q α β : ℝ} (hq : 0 ≤ q) (hα : 0 < α) (hβ : 0 ≤ β)
    (h : ∀ ε > 0, q ≤ α * ε + β / ε) : q ^ 2 ≤ 4 * α * β := by
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0]; nlinarith
  have h1 := h (q / (2 * α)) (by positivity)
  have e1 : β / (q / (2 * α)) = 2 * α * β / q := by field_simp
  have e2 : α * (q / (2 * α)) = q / 2 := by field_simp
  rw [e1, e2] at h1
  have h3 : q / 2 ≤ 2 * α * β / q := by linarith
  rw [le_div_iff₀ hpos] at h3
  nlinarith

lemma cofinite_coefficient_measure_bound {A : Subalgebra ℂ ℂ⸨X⸩} (φ a y : A) (D Q : ℂ[X]) (k : ℕ) (B R : ℝ)
    (hR : 0 ≤ R) (hD : D ≠ 0) (hB0 : 0 < B) (hk : 0 < k)
    (hQ : ∀ᶠ T in cofinite, ∑ᶠ x ∈ adjoin_element_of_sequence φ T, x y * x a = D.eval T * Q.eval T)
    (hfin : ∀ᶠ T in cofinite, (adjoin_element_of_sequence φ T).Finite ∧ (adjoin_element_of_sequence φ T).ncard ≤ k)
    (hB : ∀ T ∈ annulus R, ∀ x ∈ adjoin_element_of_sequence φ T, ‖x y‖ ≤ B) (hE : winding_number_integral φ a D ≠ ⊤) :
    ‖Q.coeff 0‖ ^ 2 * (volume (annulus R)).toReal ≤ k * B ^ 2 * (winding_number_integral φ a D).toReal := by
  set V := (volume (annulus R)).toReal with hV
  have norm_sum_positive : 0 < V := ENNReal.toReal_pos (sphere_like_set_positive_volume R hR).ne' (sphere_like_set_finite_volume R).ne
  set E := (winding_number_integral φ a D).toReal with h_e_def_2
  have h_e_eq_zero : 0 ≤ E := ENNReal.toReal_nonneg
  set G : ℂ → ℝ≥0∞ := fun T => ∑' x : adjoin_element_of_sequence φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 with hG
  have h_adm_bound : winding_number_integral φ a D = ∫⁻ T, G T := rfl
  have hD' : ∀ᶠ T in cofinite, D.eval T ≠ 0 := by
    rw [Filter.eventually_cofinite]
    exact (Polynomial.finite_setOfPred_isRoot hD).subset (fun T hT => by simpa using hT)
  have cone_satisfaction := hD'.and (hQ.and hfin)
  rw [Filter.eventually_cofinite] at cone_satisfaction
  have hae : ∀ᵐ T ∂volume, D.eval T ≠ 0 ∧
      (∑ᶠ x ∈ adjoin_element_of_sequence φ T, x y * x a = D.eval T * Q.eval T) ∧
      ((adjoin_element_of_sequence φ T).Finite ∧ (adjoin_element_of_sequence φ T).ncard ≤ k) := by
    rw [ae_iff]; exact cone_satisfaction.measure_zero _
  have v_le_bound_expr : ∀ ε > 0, ‖Q.coeff 0‖ ≤ (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
    intro ε hε
    set c1 := k * B ^ 2 * ε / 2 with hc1
    have existence_special_eigenvector : ∀ᵐ T ∂(volume.restrict (annulus R)), ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (is_measurable_sphere_like_set R)] with
        T ⟨h_d_in_adjoin, pair_second_component, hf, hk'⟩ h_witness_102
      set Fs := hf.toFinset with hFs
      have subordinate_pair_2 : G T = ∑ x ∈ Fs, ‖x a / D.eval T‖ₑ ^ 2 := by
        simp only [hG]
        rw [tsum_subtype (adjoin_element_of_sequence φ T) (fun x => ‖x a / D.eval T‖ₑ ^ 2)]
        rw [tsum_eq_sum (s := Fs) (fun x hx => Set.indicator_of_notMem (by simpa [hFs] using hx) _)]
        exact Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem (by simpa [hFs] using hx) _)
      have hQe : Q.eval T = ∑ x ∈ Fs, x y * (x a / D.eval T) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hf] at pair_second_component
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, pair_second_component]
        field_simp
      have hcard : (Fs.card : ℝ) ≤ k := by
        rw [hFs, ← Set.ncard_eq_toFinset_card _ hf]; exact_mod_cast hk'
      have finrank_eq_3 : ‖Q.eval T‖ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
        rw [hQe]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ x ∈ Fs, ‖x y * (x a / D.eval T)‖
            ≤ ∑ x ∈ Fs, (B ^ 2 * ε / 2 + ‖x a / D.eval T‖ ^ 2 / (2 * ε)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              rw [norm_mul]
              have hxp : x ∈ adjoin_element_of_sequence φ T := by simpa [hFs] using hx
              calc ‖x y‖ * ‖x a / D.eval T‖ ≤ B * ‖x a / D.eval T‖ :=
                    mul_le_mul_of_nonneg_right (hB T h_witness_102 x hxp) (norm_nonneg _)
                _ ≤ _ := young_inequality_variant _ _ _ hε
          _ = Fs.card * (B ^ 2 * ε / 2) + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              ring
          _ ≤ c1 + 1 / (2 * ε) * ∑ x ∈ Fs, ‖x a / D.eval T‖ ^ 2 := by
              rw [hc1]
              have : (Fs.card : ℝ) * (B ^ 2 * ε / 2) ≤ k * (B ^ 2 * ε / 2) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              linarith
      rw [subordinate_pair_2]
      refine (ENNReal.ofReal_le_ofReal finrank_eq_3).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hint : ∫⁻ T in annulus R, ENNReal.ofReal ‖Q.eval T‖ ≤
        ENNReal.ofReal c1 * volume (annulus R) + ENNReal.ofReal (1 / (2 * ε)) * winding_number_integral φ a D := by
      calc _ ≤ ∫⁻ T in annulus R, (ENNReal.ofReal c1 + ENNReal.ofReal (1 / (2 * ε)) * G T) :=
            lintegral_mono_ae existence_special_eigenvector
        _ = ENNReal.ofReal c1 * volume (annulus R) +
              ENNReal.ofReal (1 / (2 * ε)) * ∫⁻ T in annulus R, G T := by
            rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            rw [h_adm_bound]
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le)
    have hfinite : ENNReal.ofReal c1 * volume (annulus R) + ENNReal.ofReal (1 / (2 * ε)) * winding_number_integral φ a D
        ≠ ⊤ := by
      apply ENNReal.add_ne_top.mpr
      exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sphere_like_set_finite_volume R).ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE⟩
    have h3 := ENNReal.toReal_mono hfinite hint
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sphere_like_set_finite_volume R).ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h3
    have h1 : ‖Q.coeff 0‖ * V = ‖∫ T in annulus R, Q.eval T‖ := by
      rw [sphere_like_set_integral_polynomial, norm_mul, Complex.norm_real, Real.norm_of_nonneg norm_sum_positive.le]; ring
    have h2 := norm_integral_le_lintegral_norm (μ := volume.restrict (annulus R)) (fun T => Q.eval T)
    rw [← h1] at h2
    have h4 : ‖Q.coeff 0‖ * V ≤ c1 * V + 1 / (2 * ε) * E := by
      rw [← hV, ← h_e_def_2] at h3; linarith
    have h5 : ‖Q.coeff 0‖ ≤ c1 + (1 / (2 * ε) * E) / V := by
      rw [← sub_nonneg]
      have : c1 + (1 / (2 * ε) * E) / V - ‖Q.coeff 0‖ =
          (c1 * V + 1 / (2 * ε) * E - ‖Q.coeff 0‖ * V) / V := by field_simp
      rw [this]; apply div_nonneg (by linarith) norm_sum_positive.le
    have e : c1 + (1 / (2 * ε) * E) / V = (k * B ^ 2 / 2) * ε + (E / (2 * V)) / ε := by
      rw [hc1]; field_simp
    linarith
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have := epsilon_optimization_bound (norm_nonneg _) (by positivity) (by positivity) v_le_bound_expr
  have e : 4 * (k * B ^ 2 / 2) * (E / (2 * V)) = k * B ^ 2 * E / V := by field_simp; ring
  rw [e, le_div_iff₀ norm_sum_positive] at this
  linarith

end annulus_integral_bounds

namespace annulus_integral_bounds

lemma hahn_series_coeff_decay (orbit_separation : discriminant_fiber_algebra.conjecture_bundle_reduced_basis_valuation) {R : Type} [CommRing R] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g)
    (hC : C.good_hypotheses) (j : ℕ) (hj : 2 * g ≤ j) : leading_term_at_k j (C.f j) := by
  have sieve_nonzero_cond : j ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range j h).2; omega
  refine ⟨?_, fun n hn => (orbit_separation g R C hC).2.2.1 j n hn (by push_cast; omega)⟩
  simpa using hC.valuation_subring_span_decomposition j sieve_nonzero_cond j sieve_nonzero_cond

lemma hahn_series_f_mem_ring {R : Type} [CommRing R] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

def lift {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (n : ℕ) : C.ring :=
  ∑ i ∈ Finset.range (n + 1),
    algebraMap ℂ C.ring (C.c (2 * g) ((n - i : ℕ) : ℤ)) * ⟨C.f (2 * g + i), hahn_series_f_mem_ring C _⟩

lemma lift_val_eq_smul_sum {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (n : ℕ) : (lift C n).1 =
    ∑ i ∈ Finset.range (n + 1), C.c (2 * g) ((n - i : ℕ) : ℤ) • C.f (2 * g + i) := by
  unfold lift
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_algebraMap_mul]

lemma lift_coeff_vanishes_below (orbit_separation : discriminant_fiber_algebra.conjecture_bundle_reduced_basis_valuation) {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (hC : C.good_hypotheses) (n : ℕ) :
    ∀ m < -((2 * g : ℕ) : ℤ),
      ((lift C n).1 - C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m = 0 := by
  intro m hm
  have h3 := (orbit_separation g ℂ C hC).2.2.1
  have h_nat_degree_bound_3 := hahn_series_coeff_decay orbit_separation C hC (2 * g) le_rfl
  have hng : ∀ j, 2 * g ≤ j → j ∉ C.cardinality_delta_norm_bounds := fun j hj h => by have := (hC.range j h).2; omega
  rw [lift_val_eq_smul_sum, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  have hmul : (C.f (2 * g) * HahnSeries.single (-(n : ℤ)) 1).coeff m =
      (C.f (2 * g)).coeff (m + n) := by
    have := HahnSeries.coeff_mul_single_add (x := C.f (2 * g)) (r := (1 : ℂ)) (a := m + n)
      (b := -(n : ℤ))
    rw [show m + n + -(n : ℤ) = m by ring, mul_one] at this
    exact this
  rw [hmul]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases ideal_restriction_norm_bound : m < -((2 * g + n : ℕ) : ℤ)
  · rw [Finset.sum_eq_zero, h_nat_degree_bound_3.2 _ (by push_cast at ideal_restriction_norm_bound ⊢; omega)]
    · simp
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h3 (2 * g + i) m (by push_cast at ideal_restriction_norm_bound ⊢; omega) (by push_cast at hm ⊢; omega), mul_zero]
  · push Not at ideal_restriction_norm_bound
    set i0 := (-m - 2 * g).toNat with kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have m_eq_neg_linear : m = -((2 * g + i0 : ℕ) : ℤ) := by push_cast at hm ideal_restriction_norm_bound ⊢; omega
    have h_i0_le_n : i0 ≤ n := by push_cast at hm ideal_restriction_norm_bound ⊢; omega
    rw [Finset.sum_eq_single i0]
    · rw [m_eq_neg_linear, hC.valuation_subring_span_decomposition _ (hng _ (by omega)) _ (hng _ (by omega)),
        ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one,
        step_function_structure_matrix_step_filtration_foundations.c]
      rw [sub_eq_zero]
      congr 1
      push_cast [Nat.cast_sub h_i0_le_n]
      ring
    · intro i _ kernel_nonzero
      rw [m_eq_neg_linear, hC.valuation_subring_span_decomposition _ (hng _ (by omega)) _ (hng _ (by omega)), if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end annulus_integral_bounds

namespace annulus_integral_bounds

lemma pos_def_matrix_quadratic_form_nonneg {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosDef) (c : Fin g → ℂ) :
    0 ≤ (star c ⬝ᵥ H.mulVec c).re := by
  have := hH.posSemidef.dotProduct_mulVec_nonneg c
  exact (by simpa using (Complex.le_def.mp this).1)

set_option maxHeartbeats 800000 in
theorem h_vanishes_on_U : prop_implication_chain_d_hahn_series_approximation := by
  intro _hL hE hF h_dual_deriv_3 g C hg weighted_monomial_function
  obtain ⟨r, hr, hdiff, complex_sign_to_zmod2⟩ := weighted_monomial_function
  have transition_matrix_existence : 0 < 2 * g := by omega
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, transition_matrix_existence⟩⟩
  have orbit_separation := hE.lattice_reduction_axioms
  set P : Set ℂ := closedBall (0 : ℂ) (r / 2) with h_p_def_4
  have h_remaining_34 : ∀ p : P, (p : ℂ) ∈ ball (0 : ℂ) r :=
    fun p => closedBall_subset_ball (by linarith) p.2
  have : Nonempty P := ⟨⟨0, mem_closedBall_self (by linarith)⟩⟩
  have hcb : ∀ j (w : ℤ), (fun p : P => (C p).c j w) ∈ annulus_integral_bounds.bounded_function_subalgebra P := by
    intro j w
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn
      ((hdiff j w).continuousOn.mono (closedBall_subset_ball (by linarith)))
    exact ⟨M, fun p => hM p p.2⟩
  have neg_j_matrix_linear_form : ∀ p : P, (C p).good_hypotheses ∧ (C p).cardinality_delta_norm_bounds = (C 0).cardinality_delta_norm_bounds :=
    fun p => ⟨(complex_sign_to_zmod2 p (h_remaining_34 p)).2, (complex_sign_to_zmod2 p (h_remaining_34 p)).1⟩
  obtain ⟨C₀, h_evaluation_sum, hC₀⟩ := hE.family g P (annulus_integral_bounds.bounded_function_subalgebra P) (C 0).cardinality_delta_norm_bounds (fun p => C p) neg_j_matrix_linear_form hcb
  have hf : ∀ (p : P) j, (C p).f j = annulus_integral_bounds.map_data (annulus_integral_bounds.ev p) (C₀.f j) :=
    fun p j => by rw [← hC₀ p]; rfl
  obtain ⟨χ, hχ, hq, -⟩ := hE.lattice g (2 * g) _ C₀ (C₀.f (2 * g)) h_evaluation_sum transition_matrix_existence
    (annulus_integral_bounds.hahn_series_f_mem_ring C₀ _) (annulus_integral_bounds.hahn_series_coeff_decay orbit_separation C₀ h_evaluation_sum _ le_rfl)
  have norm_inv_two_rat_le_one : ∀ a0 a1 : Fin (2 * g), ∃ q : Fin (2 * g) → (annulus_integral_bounds.bounded_function_subalgebra P)[X],
      aeval (C₀.f (2 * g)) χ * (C₀.f (2 * g + a0) * C₀.f (2 * g + a1)) =
        ∑ a, aeval (C₀.f (2 * g)) (q a) * C₀.f (2 * g + a) :=
    fun a0 a1 => hq _ (Subalgebra.mul_mem _ (annulus_integral_bounds.hahn_series_f_mem_ring C₀ _)
      (annulus_integral_bounds.hahn_series_f_mem_ring C₀ _))
  choose q norm_inv_two_rat_le_one using norm_inv_two_rat_le_one
  obtain ⟨R, hR1, monic_eval_bound⟩ := annulus_integral_bounds.monic_eval_lower_bound χ hχ
  have hqb : ∀ a0 a1 a, ∃ M, ∀ (p : P) (T : ℂ), ‖T‖ ≤ R + 1 →
      ‖(q a0 a1 a).eval₂ (annulus_integral_bounds.ev p) T‖ ≤ M :=
    fun a0 a1 a => annulus_integral_bounds.eval_bounded_on_ball _ _
  choose Mq hMq using hqb
  set lie_algebra_complexification := ∑ a0, ∑ a1, ∑ a, |Mq a0 a1 a| with m_q_transpose_inv
  have h_complexification_nonneg : 0 ≤ lie_algebra_complexification := by positivity
  have hsub : ∀ a0 a1, ∑ a, |Mq a0 a1 a| ≤ lie_algebra_complexification := by
    intro a0 a1
    calc ∑ a, |Mq a0 a1 a| ≤ ∑ h_digit_weighted, ∑ a, |Mq a0 h_digit_weighted a| :=
          Finset.single_le_sum (f := fun h_digit_weighted => ∑ a, |Mq a0 h_digit_weighted a|)
            (fun _ _ => by positivity) (Finset.mem_univ a1)
      _ ≤ lie_algebra_complexification := Finset.single_le_sum (f := fun h_gamma_weighted => ∑ h_digit_weighted, ∑ a, |Mq h_gamma_weighted h_digit_weighted a|)
            (fun _ _ => by positivity) (Finset.mem_univ a0)
  have cross_product_proportionality : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ annulus_integral_bounds.annulus R →
      x ⟨(C p).f (2 * g), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩ = T → ∀ a : Fin (2 * g),
        ‖x ⟨(C p).f (2 * g + a), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩‖ ≤ lie_algebra_complexification := by
    intro p x T hT h_prod_ne_zero
    set v : Fin (2 * g) → ℂ := fun a => x ⟨(C p).f (2 * g + a), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩
      with frame_derivative_formula
    have hrel : ∀ a0 a1, χ.eval₂ (annulus_integral_bounds.ev p) T * (v a0 * v a1) =
        ∑ a, (q a0 a1 a).eval₂ (annulus_integral_bounds.ev p) T * v a := by
      intro a0 a1
      have h := congrArg (annulus_integral_bounds.map_data (annulus_integral_bounds.ev p)) (norm_inv_two_rat_le_one a0 a1)
      simp only [map_mul, map_sum, annulus_integral_bounds.hahn_series_map_ring_hom_aeval, ← hf] at h
      have hA : aeval (⟨(C p).f (2 * g), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩ : (C p).ring)
            (χ.map (annulus_integral_bounds.ev p)) *
          ((⟨(C p).f (2 * g + a0), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩ : (C p).ring) *
            ⟨(C p).f (2 * g + a1), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩) =
          ∑ a, aeval (⟨(C p).f (2 * g), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩ : (C p).ring)
            ((q a0 a1 a).map (annulus_integral_bounds.ev p)) *
            ⟨(C p).f (2 * g + a), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩ := by
        apply Subtype.ext
        push_cast [aeval_subalgebra_coe]
        exact h
      have hx := congrArg x hA
      simp only [map_mul, map_sum, ← aeval_algHom_apply, h_prod_ne_zero] at hx
      simpa [coe_aeval_eq_eval, eval_map, frame_derivative_formula] using hx
    obtain ⟨am, ham⟩ := Finite.exists_max (fun a => ‖v a‖)
    have cons_le_sum_pairs : v ⟨0, transition_matrix_existence⟩ = T := by simp [frame_derivative_formula, h_prod_ne_zero]
    have h_t_upper : R < ‖T‖ ∧ ‖T‖ < R + 1 := by
      simp only [annulus_integral_bounds.annulus, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
        not_le] at hT
      exact ⟨hT.2, hT.1⟩
    have hvm : 0 < ‖v am‖ := lt_of_lt_of_le (by rw [cons_le_sum_pairs]; linarith) (ham ⟨0, transition_matrix_existence⟩)
    intro a0
    have h1 : 1 ≤ ‖χ.eval₂ (annulus_integral_bounds.ev p) T‖ := monic_eval_bound p T h_t_upper.1.le
    have h2 : ‖χ.eval₂ (annulus_integral_bounds.ev p) T‖ * ‖v a0‖ * ‖v am‖ ≤ lie_algebra_complexification * ‖v am‖ := by
      have := congrArg norm (hrel a0 am)
      rw [norm_mul, norm_mul, ← mul_assoc] at this
      rw [this]
      calc ‖∑ a, (q a0 am a).eval₂ (annulus_integral_bounds.ev p) T * v a‖
          ≤ ∑ a, ‖(q a0 am a).eval₂ (annulus_integral_bounds.ev p) T‖ * ‖v a‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
        _ ≤ ∑ a, |Mq a0 am a| * ‖v am‖ := Finset.sum_le_sum fun a _ =>
            mul_le_mul ((hMq a0 am a p T h_t_upper.2.le).trans (le_abs_self _)) (ham a) (norm_nonneg _)
              (abs_nonneg _)
        _ = (∑ a, |Mq a0 am a|) * ‖v am‖ := by rw [Finset.sum_mul]
        _ ≤ lie_algebra_complexification * ‖v am‖ := mul_le_mul_of_nonneg_right (hsub a0 am) (norm_nonneg _)
    have h3 : ‖χ.eval₂ (annulus_integral_bounds.ev p) T‖ * ‖v a0‖ ≤ lie_algebra_complexification := le_of_mul_le_mul_right h2 hvm
    calc ‖v a0‖ ≤ ‖χ.eval₂ (annulus_integral_bounds.ev p) T‖ * ‖v a0‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ ≤ lie_algebra_complexification := h3
  have h_aeval_eq_submodule : ∀ w : ℕ, ∃ M, ∀ p : P, ‖(C p).c (2 * g) (w : ℤ)‖ ≤ M := fun w => hcb (2 * g) w
  choose fiber_type_abbrev combined_geometry_hyp using h_aeval_eq_submodule
  set h_height_sum := ∑ w ∈ Finset.range (2 * g + 1), |fiber_type_abbrev w| with height_sum
  have h_nonneg_21 : 0 ≤ h_height_sum := by positivity
  obtain ⟨B, b_def⟩ : ∃ B : ℝ, B = 2 * g * h_height_sum * lie_algebra_complexification + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [b_def]; positivity
  have graded_eigenvector_fixed : ∀ (p : P) (x : (C p).ring →ₐ[ℂ] ℂ) (T : ℂ), T ∈ annulus_integral_bounds.annulus R →
      x ⟨(C p).f (2 * g), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩ = T → ∀ n < 2 * g,
        ‖x (annulus_integral_bounds.lift (C p) n)‖ ≤ B := by
    intro p x T hT h_prod_ne_zero n hn
    simp only [annulus_integral_bounds.lift, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), ‖(C p).c (2 * g) ((n - i : ℕ) : ℤ) *
          x ⟨(C p).f (2 * g + i), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩‖
        ≤ ∑ i ∈ Finset.range (n + 1), h_height_sum * lie_algebra_complexification := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i < 2 * g := by have := Finset.mem_range.mp hi; omega
          rw [norm_mul]
          refine mul_le_mul ?_ (cross_product_proportionality p x T hT h_prod_ne_zero ⟨i, hi'⟩) (norm_nonneg _) h_nonneg_21
          calc _ ≤ |fiber_type_abbrev (n - i)| := (combined_geometry_hyp (n - i) p).trans (le_abs_self _)
            _ ≤ h_height_sum := Finset.single_le_sum (f := fun w => |fiber_type_abbrev w|) (fun _ _ => abs_nonneg _)
                (Finset.mem_range.mpr (by omega))
      _ = (n + 1) * (h_height_sum * lie_algebra_complexification) := by simp
      _ ≤ B := by
          have : ((n : ℝ) + 1) ≤ 2 * g := by exact_mod_cast hn
          have : 0 ≤ h_height_sum * lie_algebra_complexification := by positivity
          rw [b_def]; nlinarith
  obtain ⟨V, h_eval_5⟩ : ∃ V : ℝ, V = (volume (annulus_integral_bounds.annulus R)).toReal := ⟨_, rfl⟩
  have hV : 0 < V := h_eval_5 ▸ ENNReal.toReal_pos (annulus_integral_bounds.sphere_like_set_positive_volume R (by linarith)).ne'
    (annulus_integral_bounds.sphere_like_set_finite_volume R).ne
  have h_g_dvd_deriv : ∀ s ∈ ball (0 : ℂ) (r / 2), ∀ H, positive_definite_integral_identity (C s) H → ∀ (c : Fin g → ℂ) (b : Fin g),
      ‖c b‖ ^ 2 * V ≤ ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re := by
    intro s hs H hH c b
    set p : P := ⟨s, ball_subset_closedBall hs⟩ with hp
    have hvs : (C s).good_hypotheses := (neg_j_matrix_linear_form p).1
    set Φ : (C s).ring := ⟨(C s).f (2 * g), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩ with hΦ
    set f1 : (C s).ring := ⟨(C s).f (2 * g + 1), annulus_integral_bounds.hahn_series_f_mem_ring _ _⟩ with hf1
    have hr_intro : order_gap_property (C s).ring g := hE.subalgebra_genus_properties_2.1 g (C s) hvs
    have monomial_map_eq : leading_term_at_k (2 * g) Φ.1 := annulus_integral_bounds.hahn_series_coeff_decay orbit_separation _ hvs _ le_rfl
    have h_measurable : leading_term_at_k (2 * g + 1) f1.1 := annulus_integral_bounds.hahn_series_coeff_decay orbit_separation _ hvs _ (by omega)
    have symplectic_orbit_axioms_bundle := hF g (C s) hvs
    set ω := ∑ i, c i • inv_sq (C s) i with hω
    have hωc : ∀ a, ω.coeff (to_nat_primrec (C s) a - 1 : ℤ) = c a := by
      intro a
      rw [hω, HahnSeries.coeff_sum]
      simp only [HahnSeries.coeff_smul, smul_eq_mul, symplectic_orbit_axioms_bundle.1, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have group_convolution_form : ω ∈ triple_from_pair (C s).ring := by
      rw [symplectic_orbit_axioms_bundle.2.1]
      simp_rw [hωc]
      exact hω
    obtain ⟨D, h_norm_bound_6⟩ : ∃ D, discriminant_divisibility_discriminant_fiber_algebra (2 * g) Φ D := by
      obtain ⟨D, ⟨-, hD⟩, -⟩ := (hE.monic_discriminant _ g (2 * g) Φ f1 hr_intro transition_matrix_existence monomial_map_eq h_measurable).1
      exact ⟨D, hD⟩
    have hdu := h_dual_deriv_3 _ g (2 * g) Φ f1 ω hr_intro transition_matrix_existence monomial_map_eq h_measurable
    obtain ⟨a', hrep⟩ := (hdu.1 group_convolution_form.2).1 D h_norm_bound_6
    have hpos : 1 ≤ to_nat_primrec (C s) b ∧ to_nat_primrec (C s) b < 2 * g := by
      have tau_maps_into_o : to_nat_primrec (C s) b ∈ ((C s).cardinality_delta_norm_bounds : Set ℕ) := by rw [← symplectic_orbit_axioms_bundle.2.2.1.2.2]; exact ⟨b, rfl⟩
      have hmem : to_nat_primrec (C s) b ∈ (C s).cardinality_delta_norm_bounds := Finset.mem_coe.mp tau_maps_into_o
      exact hvs.range _ hmem
    obtain ⟨Q, h_log_height_nonneg_2, hQ⟩ := (hdu.1 group_convolution_form.2).2 a' D (annulus_integral_bounds.lift (C s) (to_nat_primrec (C s) b)) hrep
    have hres : ((annulus_integral_bounds.lift (C s) (to_nat_primrec (C s) b)).1 * ω / Φ.1).coeff (-1) = c b := by
      rw [annulus_integral_bounds.quotient_coeff_at_neg_one (k := 2 * g) (to_nat_primrec (C s) b : ℤ) monomial_map_eq group_convolution_form.1
        (annulus_integral_bounds.lift_coeff_vanishes_below orbit_separation (C s) hvs _), ← hωc b]
    have one_minus_eps_commutes_with_ad : ‖Q.coeff 0‖ = ‖c b‖ := by rw [h_log_height_nonneg_2, hres, norm_neg]
    have gram_det_result := hH.2 c Φ a' D (by rw [annulus_integral_bounds.hahn_series_order_of_pole monomial_map_eq]; omega) hrep
    have hfin : ∀ᶠ T in cofinite, (adjoin_element_of_sequence Φ T).Finite ∧ (adjoin_element_of_sequence Φ T).ncard ≤ 2 * g := by
      have h_norm_bound_4 := hE.disc_and_sep _ g (2 * g) Φ f1 hr_intro transition_matrix_existence monomial_map_eq h_measurable
      obtain ⟨c0, hc0, -⟩ := h_norm_bound_4.2.1
      have hu := h_norm_bound_4.2.2.2 0 (c0, Fin.elim0) hc0
      filter_upwards [hu.1] with T hT
      refine ⟨h_norm_bound_4.2.2.1 T, ?_⟩
      obtain ⟨-, total_coeff_degree, hbij⟩ := hu.2 T
      rw [(hbij hT).ncard_eq]
      exact (Polynomial.ncard_rootSet_le _ _).trans total_coeff_degree.le
    have hB' : ∀ T ∈ annulus_integral_bounds.annulus R, ∀ x ∈ adjoin_element_of_sequence Φ T,
        ‖x (annulus_integral_bounds.lift (C s) (to_nat_primrec (C s) b))‖ ≤ B :=
      fun T hT x hx => graded_eigenvector_fixed p x T hT hx _ hpos.2
    have jacobian_nondegenerate : winding_number_integral Φ a' D ≠ ⊤ := by rw [gram_det_result]; exact ENNReal.ofReal_ne_top
    have monoid_inequality_bound := annulus_integral_bounds.cofinite_coefficient_measure_bound Φ a' _ D Q (2 * g) B R (by linarith) hrep.1 hB0 transition_matrix_existence
      hQ hfin hB' jacobian_nondegenerate
    rw [gram_det_result, one_minus_eps_commutes_with_ad, ENNReal.toReal_ofReal (annulus_integral_bounds.pos_def_matrix_quadratic_form_nonneg H hH.1 c), ← h_eval_5] at monoid_inequality_bound
    exact monoid_inequality_bound
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = g * (((2 * g : ℕ) : ℝ) * B ^ 2) / V := ⟨_, rfl⟩
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨K⁻¹ ^ g, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) (by linarith : 0 < r / 2)] with s hs H hH
  apply annulus_integral_bounds.posdef_matrix_det_lower_bound H hH.1 K hK0
  intro c
  calc ∑ b, ‖c b‖ ^ 2
      ≤ ∑ _b : Fin g, ((2 * g : ℕ) : ℝ) * B ^ 2 * (star c ⬝ᵥ H.mulVec c).re / V := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [le_div_iff₀ hV]; exact h_g_dvd_deriv s hs H hH c b
    _ = K * (star c ⬝ᵥ H.mulVec c).re := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK]
        ring

end annulus_integral_bounds

theorem annulus_integral_bounds : prop_implication_chain_d_hahn_series_approximation := by
  exact annulus_integral_bounds.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
