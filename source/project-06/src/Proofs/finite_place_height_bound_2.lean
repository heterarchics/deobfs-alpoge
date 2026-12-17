import Proofs.diophantine_approximation_heights
import Proofs.height_bound_assembly_2
import Proofs.canonical_height_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open NumberField Module Height bounded_height_framework.V height_bound_monomial_system
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open bounded_height_framework.V.height_bound_assembly (combinatorial_data_structure posLog_eq_log_for_ge_one max_absval_ge_one all_absvals_eq_one
  finite_place_log_bound_height_bound_assembly)

private theorem discriminant_nonneg_number_field_height_bound (F : Type) [Field F] [NumberField F] : 0 ≤ height_bound_constant_def F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold height_bound_constant_def
  positivity

private theorem finite_place_bounded_by_one_number_field_height_approximation {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x : 𝓞 F) :
    w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem combined_implication_1_height_bound_assembly : main_chain_implication_witt_coefficient_bounds := by
  intro h_intro_88 h_extra_16 h_integrality_bounds h_intro_28 h_left_kernel_2 γ Φ B _ _ s 𝓜 l D c W A hA F _ _ v a b boolean_component_weight
  classical
  have : Nonempty Φ := ⟨𝓜.lattice_elem_from_scalars 𝓜.root⟩
  have cons_le_sum_pairs : ∀ g, v g ≠ 0 := fun g h => by simpa [h] using boolean_component_weight g
  choose fa bilinear_form_add_left_pointwise_product_bilinear_shift using fun w : InfinitePlace F => Finite.exists_max fun g => w (v g)
  choose fb hfb using fun w : FinitePlace F => Finite.exists_max fun g => w (v g)
  have one_le_valuation : ∀ w : InfinitePlace F, 1 ≤ w (v (fa w)) := fun w =>
    max_absval_ge_one w.1 𝓜.inv v boolean_component_weight (bilinear_form_add_left_pointwise_product_bilinear_shift w)
  have witt_coeff_cond : ∀ w : FinitePlace F, 1 ≤ w (v (fb w)) := fun w =>
    max_absval_ge_one w.1 𝓜.inv v boolean_component_weight (hfb w)
  obtain ⟨hsupp, hsum⟩ := h_intro_88 F Φ v fa fb
  obtain ⟨n, hn⟩ : ∃ n : FinitePlace F → ℝ, n = fun w => Real.posLog (w (v (fb w))) := ⟨_, rfl⟩
  have support_subset_insert : (Function.support n).Finite := by subst hn; exact hsupp
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) + ∑ᶠ w, n w ≤
      ∑ f, logHeight₁ (v f) := by subst hn; exact hsum
  have log_height_bound_9 : ∀ w, n w = Real.log (w (v (fb w))) := fun w => by
    subst hn; exact posLog_eq_log_for_ge_one (witt_coeff_cond w)
  have quadratic_form_real_part_nonnegativity : ∀ w, 0 ≤ n w := fun w => by subst hn; exact Real.posLog_nonneg
  set existence_bounded_near_invariant_shifted := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v (fa w))) with h_inv_hermitian
  have h_sup_nonneg : 0 ≤ existence_bounded_near_invariant_shifted := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h_span_finite : 0 ≤ ∑ᶠ w, n w := finsum_nonneg quadratic_form_real_part_nonnegativity
  set H := ∑ f, logHeight₁ (v f) with hH
  have nat_le_mul_height_2 : ∑ᶠ w, n w ≤ H := by linarith
  have h_alg_indep_apply : 0 ≤ H := by linarith
  have val_zero_implies_unit : ∀ w : FinitePlace F, n w = 0 → ∀ g, w (v g) = 1 := by
    intro w h0 g
    have h1 : w (v (fb w)) ≤ 1 := not_lt.mp fun h => by
      have := Real.log_pos h
      rw [← log_height_bound_9 w, h0] at this
      exact lt_irrefl _ this
    exact all_absvals_eq_one w.1 𝓜.inv v boolean_component_weight (hfb w) h1 g
  have h_norm_bound_21 : ∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w => by
    subst hn; exact finite_place_log_bound_height_bound_assembly h_extra_16 w (cons_le_sum_pairs _)
  obtain ⟨m, S, hm0, h_sum_bound_3, hS, hnS, h_finite_support_2⟩ := h_intro_28 F n A hA support_subset_insert h_norm_bound_21
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have h_poly_coeff_nonneg : (0 : ℝ) < A := by linarith
  have zero_character_bounded_denominator : ∀ w : InfinitePlace F, 0 ≤ Real.posLog (w (v (fa w))) / A := fun w =>
    div_nonneg Real.posLog_nonneg h_poly_coeff_nonneg.le
  obtain ⟨t, w_height_bound, height_one_spectrum_of_maximal⟩ := h_left_kernel_2 F (fun w => Real.posLog (w (v (fa w))) / A) zero_character_bounded_denominator
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (height_one_spectrum_of_maximal w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    linarith [zero_character_bounded_denominator w]
  have h_q_ne_zero_3 : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  let u : Bool → Fˣ := fun j => cond j (Units.mk0 t height_of_finite_family_nonneg) (Units.mk0 (m : F) h_q_ne_zero_3)
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ht_sum_bound : ∑ f, ht (v f) = H / finrank ℚ F := by rw [hH, Finset.sum_div]; rfl
  have hfE := discriminant_nonneg_number_field_height_bound F
  have h_diff_on_ball : 0 ≤ H / finrank ℚ F := by positivity
  have h_approx_bound_12 : ∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * height_bound_constant_def F := by
    rw [ht_sum_bound]
    intro j
    cases j
    · change ht ((m : 𝓞 F) : F) ≤ _
      have h1 := bounded_height_framework.V.number_field_p_adic_transfer.height_bound_by_max_number_field_p_adic_transfer m
      have h2 : 3 * (∑ᶠ w, n w) / finrank ℚ F ≤ 3 * (H / finrank ℚ F) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right nat_le_mul_height_2 (by positivity)) (by norm_num)
      linarith
    · change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w (v (fa w))) / A) = existence_bounded_near_invariant_shifted / A := by
        rw [h_inv_hermitian, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : existence_bounded_near_invariant_shifted / A ≤ H := (div_le_self h_sup_nonneg hA1).trans (by linarith)
      have h3 : existence_bounded_near_invariant_shifted / A / finrank ℚ F ≤ H / finrank ℚ F := div_le_div_of_nonneg_right h2 (by positivity)
      rw [h1] at w_height_bound
      linarith
  have hinf : ∀ w : InfinitePlace F, ∃ κ : combinatorial_data_structure Φ B s, κ.valid_params_structure l c W A ∧
      (∀ i, w (κ.sub_fin_succ 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.power_param 𝓜 l D v u)) ≤
        l * Real.log (w (v (𝓜.lattice_elem_from_scalars (a w)))) + (D + c + s) * Real.posLog (w (v (fa w))) +
          W * (Real.posLog (w (v (fa w))) / A + 3) := by
    intro w
    obtain ⟨hlo, hhi⟩ := height_one_spectrum_of_maximal w
    have h_t_pos : 0 < w t := w.1.pos height_of_finite_family_nonneg
    have hlt : w ((u true : Fˣ) : F) < 1 := by
      change w t < 1
      exact (Real.log_neg_iff h_t_pos).1 (by linarith [zero_character_bounded_denominator w])
    have hp : Real.posLog (w (v (fa w))) = Real.log (w (v (fa w))) := posLog_eq_log_for_ge_one (one_le_valuation w)
    have hA' : Real.log (w.1 (v (fa w))) ≤ A * -Real.log (w.1 ((u true : Fˣ) : F)) := by
      change Real.log (w (v (fa w))) ≤ A * -Real.log (w t)
      rw [← hp]
      calc Real.posLog (w (v (fa w))) = A * (Real.posLog (w (v (fa w))) / A) := (mul_div_cancel₀ _ h_poly_coeff_nonneg.ne').symm
        _ ≤ A * -Real.log (w t) := mul_le_mul_of_nonneg_left (by linarith) h_poly_coeff_nonneg.le
    obtain ⟨κ, hadm, h_fiber_product, hg⟩ :=
      (h_integrality_bounds γ Φ B s 𝓜 l D c W A F w.1 v u (a w) (fa w) true boolean_component_weight (bilinear_form_add_left_pointwise_product_bilinear_shift w) hlt.le).1 hlt hA'
    refine ⟨κ, hadm, h_fiber_product, ?_⟩
    have hg' : Real.log (w (κ.power_param 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.lattice_elem_from_scalars (a w)))) +
        D * Real.log (w (v (fa w))) + W * -Real.log (w t) := hg
    rw [← hp] at hg'
    have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (Real.posLog_nonneg (x := w (v (fa w))))
    have h2 := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg W : (0 : ℝ) ≤ W)
    linarith
  obtain ⟨tsum_power_series, htS⟩ : ∃ tsum_power_series : FinitePlace F → ℝ, ∀ w, tsum_power_series w = if w ∈ S then -Real.log (w (m : F)) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfin : ∀ w : FinitePlace F, ∃ κ : combinatorial_data_structure Φ B s, κ.valid_params_structure l c W A ∧
      (∀ i, w (κ.sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      (∀ r : ℝ, 0 ≤ r →
        ((∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) → r = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) →
        l * (Real.log (w ((v (𝓜.lattice_elem_from_scalars (b w)))⁻¹)) - r) - (D + c + s) * n w - W * tsum_power_series w ≤
          -Real.log (w (κ.power_param 𝓜 l D v u))) ∧
      (w ∉ S → n w = 0 → Real.log (w (κ.power_param 𝓜 l D v u)) = 0) := by
    intro w
    obtain ⟨hN2, complex_sign_to_zmod2⟩ := h_extra_16 F w
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.maximalIdeal.asIdeal)
    have hm1 : w ((u false : Fˣ) : F) ≤ 1 := finite_place_bounded_by_one_number_field_height_approximation w m
    have h_log_inv_eq_neg_log : Real.log (w ((v (𝓜.lattice_elem_from_scalars (b w)))⁻¹)) = -Real.log (w (v (𝓜.lattice_elem_from_scalars (b w)))) := by
      rw [map_inv₀, Real.log_inv]
    have hcs := mul_nonneg (by positivity : (0 : ℝ) ≤ c + s) (quadratic_form_real_part_nonnegativity w)
    by_cases w_in_s : w ∈ S
    · obtain ⟨hlt, hnA⟩ := hS w w_in_s
      have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
        change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
        rw [← log_height_bound_9 w]; exact hnA
      obtain ⟨κ, hadm, h_fiber_product, hg⟩ :=
        (h_integrality_bounds γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false boolean_component_weight (hfb w) hm1).1 hlt hA'
      refine ⟨κ, hadm, h_fiber_product, fun r hr0 _ => ?_, fun h _ => absurd w_in_s h⟩
      have hg' : Real.log (w (κ.power_param 𝓜 l D v u)) ≤ l * Real.log (w (v (𝓜.lattice_elem_from_scalars (b w)))) +
          D * Real.log (w (v (fb w))) + W * -Real.log (w (m : F)) := hg
      rw [← log_height_bound_9 w] at hg'
      rw [htS w, if_pos w_in_s, h_log_inv_eq_neg_log]
      have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
      linarith
    · by_cases hunit : ∀ i, w (v (𝓜.fr (b w) i)) = 1
      · obtain ⟨κ, hadm, h_fiber_product, hg⟩ :=
          (h_integrality_bounds γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false boolean_component_weight (hfb w) hm1).2.1 hunit
        have hg' : Real.log (w (κ.power_param 𝓜 l D v u)) = l * Real.log (w (v (𝓜.lattice_elem_from_scalars (b w)))) +
            D * Real.log (w (v (fb w))) := hg
        refine ⟨κ, hadm, h_fiber_product, fun r hr0 _ => ?_, fun _ h0 => ?_⟩
        · rw [← log_height_bound_9 w] at hg'
          rw [htS w, if_neg w_in_s, h_log_inv_eq_neg_log]
          have := mul_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l) hr0
          linarith
        · have hu := val_zero_implies_unit w h0
          simp [hg', hu]
      · push Not at hunit
        have hn' : n w ≠ 0 := fun h0 => by
          obtain ⟨i, hi⟩ := hunit
          exact hi (val_zero_implies_unit w h0 _)
        obtain ⟨hu, hnA⟩ := (hnS w w_in_s).resolve_left hn'
        have hlt : w ((u false : Fˣ) : F) < 1 := by
          change w (m : F) < 1
          rw [hu]; exact inv_lt_one_of_one_lt₀ hN1
        have log_u_bound_2 : -Real.log (w (m : F)) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
          rw [hu, Real.log_inv, neg_neg]
        have hA' : Real.log (w.1 (v (fb w))) ≤ A * -Real.log (w.1 ((u false : Fˣ) : F)) := by
          change Real.log (w (v (fb w))) ≤ A * -Real.log (w (m : F))
          rw [← log_height_bound_9 w, log_u_bound_2]; exact hnA
        have house_pow_le_pow_house : ∀ i, ∃ e : ℤ, w.1 (v (𝓜.fr (b w) i)) = w.1 ((u false : Fˣ) : F) ^ e := fun i => by
          obtain ⟨e, he⟩ := complex_sign_to_zmod2 _ (cons_le_sum_pairs (𝓜.fr (b w) i))
          exact ⟨e, by change w (v (𝓜.fr (b w) i)) = w (m : F) ^ e; rw [he, hu, inv_zpow']⟩
        obtain ⟨κ, hadm, h_fiber_product, hg⟩ :=
          (h_integrality_bounds γ Φ B s 𝓜 l D c W A F w.1 v u (b w) (fb w) false boolean_component_weight (hfb w) hm1).2.2 hlt hA' house_pow_le_pow_house
        refine ⟨κ, hadm, h_fiber_product, fun r _ hr => ?_, fun _ h0 => absurd h0 hn'⟩
        have hg' : Real.log (w (κ.power_param 𝓜 l D v u)) ≤ l * (Real.log (w (v (𝓜.lattice_elem_from_scalars (b w)))) +
            -Real.log (w (m : F))) + (D + c + s) * Real.log (w (v (fb w))) := hg
        rw [← log_height_bound_9 w, log_u_bound_2] at hg'
        rw [htS w, if_neg w_in_s, h_log_inv_eq_neg_log, hr hunit]
        linarith
  choose a' ha' using hinf
  choose b' hb' using hfin
  refine ⟨u, a', b', h_approx_bound_12, fun w => ⟨(ha' w).1, (ha' w).2.1⟩, fun w => ⟨(hb' w).1, (hb' w).2.1⟩, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace F), T = support_subset_insert.toFinset ∪ S := ⟨_, rfl⟩
  have hoff : ∀ w, w ∉ T → w ∉ S ∧ n w = 0 := by
    intro w hw
    rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Function.mem_support, not_or, not_not] at hw
    exact ⟨hw.2, hw.1⟩
  have hST : S ⊆ T := hT ▸ Finset.subset_union_right
  have key : ∀ f : FinitePlace F → ℝ, (∀ w, w ∉ T → f w = 0) → ∑ᶠ w, f w = ∑ w ∈ T, f w :=
    fun f hf => finsum_eq_sum_of_support_subset f fun w hw => by
      by_contra h
      exact hw (hf w h)
  unfold height_sum_diophantine_approximation_framework_2_2 logarithmic_height_sum_diophantine_approximation_framework_2
  rw [key _ (fun w hw => ?_), key _ (fun w hw => ?_)]
  all_goals try (obtain ⟨h1, h0⟩ := hoff w hw; beta_reduce; first
    | exact (hb' w).2.2.2 h1 h0
    | (have hu := val_zero_implies_unit w h0
       rw [if_neg (fun ⟨i, hi⟩ => hi (hu _)), map_inv₀, hu, inv_one, Real.log_one, sub_zero]))
  have hd : (finrank ℚ F : ℝ) = ∑ x : InfinitePlace F, (x.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have existence_special_eigenvector : ∀ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x ((a' x).power_param 𝓜 l D v u)) ≤
      -(l * ((x.mult : ℝ) * Real.log (x ((v (𝓜.lattice_elem_from_scalars (a x)))⁻¹)))) +
        (D + c + s) * ((x.mult : ℝ) * Real.posLog (x (v (fa x)))) +
        W * ((x.mult : ℝ) * Real.posLog (x (v (fa x))) / A + 3 * x.mult) := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (ha' x).2.2 (Nat.cast_nonneg x.mult : (0 : ℝ) ≤ x.mult)
    rw [map_inv₀, Real.log_inv, mul_div_assoc]
    linarith
  have hI := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => existence_special_eigenvector x
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hd,
    ← h_inv_hermitian] at hI
  have hF : ∑ w ∈ T, Real.log (w ((b' w).power_param 𝓜 l D v u)) ≤
      -(l * ∑ w ∈ T, (Real.log (w ((v (𝓜.lattice_elem_from_scalars (b w)))⁻¹)) -
        @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
          (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0)) +
      (D + c + s) * ∑ w ∈ T, n w + W * ∑ w ∈ T, tsum_power_series w := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hr0 : (0 : ℝ) ≤ @ite ℝ (∃ i, w (v (𝓜.fr (b w) i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    have := (hb' w).2.2.1 _ hr0 fun h => if_pos h
    linarith
  have norm_eq_self : ∑ᶠ w, n w = ∑ w ∈ T, n w := key n fun w hw => (hoff w hw).2
  have htT : ∑ w ∈ T, tsum_power_series w = ∑ w ∈ S, -Real.log (w (m : F)) := by
    rw [← Finset.sum_subset hST fun w _ hw => by rw [htS w, if_neg hw]]
    exact Finset.sum_congr rfl fun w hw => by rw [htS w, if_pos hw]
  have h_w_nonneg : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have sum_nonneg_3 : (0 : ℝ) ≤ D + c + s := by positivity
  have h_j_bound_2 : existence_bounded_near_invariant_shifted / A + ∑ w ∈ T, tsum_power_series w ≤ 3 * H / A := by
    rw [htT]
    have h1 : existence_bounded_near_invariant_shifted / A + 2 * (∑ᶠ w, n w) / A = (existence_bounded_near_invariant_shifted + 2 * ∑ᶠ w, n w) / A := by ring
    have h2 : (existence_bounded_near_invariant_shifted + 2 * ∑ᶠ w, n w) / A ≤ 3 * H / A := div_le_div_of_nonneg_right (by linarith) h_poly_coeff_nonneg.le
    linarith
  have hW := mul_le_mul_of_nonneg_left h_j_bound_2 h_w_nonneg
  have h_divisor : (D + c + s) * (existence_bounded_near_invariant_shifted + ∑ w ∈ T, n w) ≤ (D + c + s) * H :=
    mul_le_mul_of_nonneg_left (by linarith) sum_nonneg_3
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
