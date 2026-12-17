import Proofs.galois_bounded_approximation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

namespace finite_place_valuation_bounds_2

open Real IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

lemma abs_norm_finite_place_le_value (w : FinitePlace K) {x : K} (h : 1 < w x) :
    (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  set v := w.maximalIdeal
  set y := FinitePlace.embedding v x
  have hy : Valued.v y ≠ 0 := by
    intro h0
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_pos_apply _ h0] at h
    norm_num at h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hy] at h ⊢
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  push_cast at h ⊢
  set k := (WithZero.unzero hy).toAdd
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    have := zpow_le_one_of_nonpos₀ hN.le hk
    linarith
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) := by simp
    _ ≤ _ := zpow_le_zpow_right₀ hN.le (by omega)

lemma valuation_log_bound_finite_place_valuation_bounds_5 (w : FinitePlace K) {x : K} (hx : x ≠ 0) (h : w x ≠ 1) :
    index_shift_fn w ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  have h0 : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hN : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  unfold index_shift_fn
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ h0 |>.mpr h1
    have := abs_norm_finite_place_le_value w h2
    have := Real.log_le_log (by linarith) this
    have : log (w x⁻¹) ≤ log⁺ (w x⁻¹) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x) := Real.posLog_nonneg
    linarith
  · have := abs_norm_finite_place_le_value w h1
    have := Real.log_le_log (by linarith) this
    have : log (w x) ≤ log⁺ (w x) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x⁻¹) := Real.posLog_nonneg
    linarith

end finite_place_valuation_bounds_2

namespace finite_place_valuation_bounds_2

open Real IsDedekindDomain

lemma real_pow_lt_one_iff_finite_place_valuation_bounds_5 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : x ^ t < 1 ↔ x < 1 :=
  ⟨fun h => by
    by_contra h'
    push Not at h'
    exact absurd h (not_lt.mpr (Real.one_le_rpow h' ht.le)),
   fun h => Real.rpow_lt_one hx h ht⟩

variable {K : Type} [Field K] [NumberField K]

lemma finite_place_nonneg_finite_place_valuation_bounds_5 (l : FinitePlace K) (x : K) : 0 ≤ l x := by
  rw [FinitePlace.coe_apply]
  exact AbsoluteValue.nonneg _ _

lemma valuation_lt_one_iff_in_span_of_pi (l : FinitePlace K) (x : 𝓞 K) : l (x : K) < 1 ↔ x ∈ l.maximalIdeal.asIdeal := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_lt_one_iff_mem (K := K) (v := l.maximalIdeal) x

lemma finite_place_eq_of_maximal_ideal_eq (l₁ l₂ : FinitePlace K) (h : ∀ x : 𝓞 K, l₁ (x : K) < 1 ↔ l₂ (x : K) < 1) : l₁ = l₂ := by
  rw [← FinitePlace.maximalIdeal_inj]
  apply HeightOneSpectrum.asIdeal_injective
  ext x
  rw [← valuation_lt_one_iff_in_span_of_pi, ← valuation_lt_one_iff_in_span_of_pi, h]

lemma sum_mult_pos_log_le_finrank (U : Finset (FinitePlace K)) {c : K} (hc : c ≠ 0) :
    ∑ w ∈ U, log⁺ (w c) ≤ Height.logHeight₁ c := by
  have hs : (Function.support fun w : FinitePlace K => log⁺ (w c)).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hc) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1]; simp)
  have h1 : ∑ w ∈ U, log⁺ (w c) ≤ ∑ᶠ w : FinitePlace K, log⁺ (w c) := by
    rw [finsum_eq_sum_of_support_subset _ (s := U ∪ hs.toFinset) (by
      intro w hw
      simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inr hw)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.posLog_nonneg)
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v c) :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg)
  rw [NumberField.logHeight₁_eq]
  linarith

lemma residue_degree_inequality {E : Type} [Field E] [NumberField E] (l : FinitePlace K) (w : FinitePlace E)
    (p : ℕ) (hp : p.Prime) (hl : (p : 𝓞 K) ∈ l.maximalIdeal.asIdeal)
    (hw : (p : 𝓞 E) ∈ w.maximalIdeal.asIdeal) : index_shift_fn l ≤ finrank ℚ K * index_shift_fn w := by
  have h1 : Ideal.absNorm l.maximalIdeal.asIdeal ≤ p ^ finrank ℚ K := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hl)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
    exact Nat.le_of_dvd (pow_pos hp.pos _) this
  have h2 : p ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
    have : Fact p.Prime := ⟨hp⟩
    have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
        (by simpa using hw)
    rw [← Ideal.pow_inertiaDeg p]
    exact Nat.le_self_pow (Ideal.inertiaDeg_pos ..).ne' p
  have l_ne_one : (1 : ℝ) < (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold index_shift_fn
  calc log (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ≤ log ((p : ℝ) ^ finrank ℚ K) :=
        Real.log_le_log (by linarith) (by exact_mod_cast h1)
    _ = finrank ℚ K * log p := Real.log_pow _ _
    _ ≤ finrank ℚ K * log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
        gcongr

end finite_place_valuation_bounds_2

theorem main_theorem_assembly_main_approximation_theorem : finite_place_valuation_bounds_2 := by
  intro bounded_complexity_polynomial_closure hSp d s
  obtain ⟨D, hD⟩ := hSp d s
  refine ⟨4 * d * D * (s + s * s), by positivity, ?_⟩
  intro F _ _ _ hF b hb
  obtain ⟨E, _, _, _, h_one_le_pow_5, hFE, h_b_le_e, -⟩ := hD F hF b hb
  obtain ⟨P⟩ := bounded_complexity_polynomial_closure.prime_count_in_range F
  choose tuple_x hcb using h_b_le_e
  have hf : ∀ a : F, ∃ c : E, up c = up a := fun a => hFE (up a) ⟨a, rfl⟩
  choose f hf using hf
  have hinj : Function.Injective (up : E → dual_algebraic_closure_Q) := (algebraMap E dual_algebraic_closure_Q).injective
  have hfp : ∀ n : ℕ, f (n : F) = (n : E) := fun n => hinj (by rw [hf]; simp)
  set X : Finset E := Finset.univ.image tuple_x ∪
    (Finset.univ.filter (fun nat_log_eval : Fin s × Fin s => nat_log_eval.1 ≠ nat_log_eval.2)).image (fun nat_log_eval => tuple_x nat_log_eval.1 - tuple_x nat_log_eval.2)
    with h_ratio_quantity_eq
  have h_log_height_nonneg_4 : ∀ c ∈ X, c ≠ 0 := by
    intro c hc
    simp only [h_ratio_quantity_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · intro h0
      apply hb.ne i
      rw [← hcb i, h0]
      exact map_zero _
    · intro h0
      apply hij
      apply hb.inj
      rw [← hcb i, ← hcb j]
      exact congrArg up (sub_eq_zero.mp h0)
  have card_le_bound_2 : (X.card : ℝ) ≤ s + s * s := by
    have h1 := Finset.card_union_le (Finset.univ.image tuple_x)
      ((Finset.univ.filter (fun nat_log_eval : Fin s × Fin s => nat_log_eval.1 ≠ nat_log_eval.2)).image
        (fun nat_log_eval => tuple_x nat_log_eval.1 - tuple_x nat_log_eval.2))
    have h2 := (Finset.card_image_le (s := Finset.univ) (f := tuple_x))
    have h3 := (Finset.card_image_le
      (s := Finset.univ.filter (fun nat_log_eval : Fin s × Fin s => nat_log_eval.1 ≠ nat_log_eval.2))
      (f := fun nat_log_eval => tuple_x nat_log_eval.1 - tuple_x nat_log_eval.2))
    have h4 := Finset.card_filter_le (Finset.univ : Finset (Fin s × Fin s))
      (fun nat_log_eval : Fin s × Fin s => nat_log_eval.1 ≠ nat_log_eval.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2 h4
    have : X.card ≤ s + s * s := by rw [h_ratio_quantity_eq]; omega
    exact_mod_cast this
  have valuation_bound_estimate_discriminant_solution_decomposition := bounded_complexity_polynomial_closure.part
  have ht_nonneg : 0 ≤ ht b := (valuation_bound_estimate_discriminant_solution_decomposition.1 (Fin s) (Fin s) b b (fun j => Or.inr (Or.inr ⟨j, rfl⟩))).1
  have log_height_bound_8 : ∀ i, Height.logHeight₁ (tuple_x i) ≤ finrank ℚ E * ht b := by
    intro i
    have h1 := valuation_bound_estimate_discriminant_solution_decomposition.2 E (Fin 1) (fun _ => tuple_x i) 0
    have h2 := (valuation_bound_estimate_discriminant_solution_decomposition.1 (Fin s) (Fin 1) b (fun _ => b i) (fun _ => Or.inr (Or.inr ⟨i, rfl⟩))).2
    simp only [hcb] at h1
    calc Height.logHeight₁ (tuple_x i) ≤ finrank ℚ E * ht (fun _ : Fin 1 => b i) := h1
      _ ≤ finrank ℚ E * ht b := by gcongr
  have h_log_height_7 : ∀ c ∈ X, Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := by
    have linear_le_tower : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h_e_eq_zero : (0 : ℝ) ≤ finrank ℚ E := by positivity
    intro c hc
    simp only [h_ratio_quantity_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · have := log_height_bound_8 i
      nlinarith
    · have h1 := Height.logHeight₁_sub_le (tuple_x i) (tuple_x j)
      rw [NumberField.totalWeight_eq_finrank] at h1
      have := log_height_bound_8 i
      have := log_height_bound_8 j
      nlinarith
  set W : Set (FinitePlace E) := {w | ∃ c ∈ X, w c ≠ 1} with h_span
  have hW : W.Finite := by
    have : W = ⋃ c ∈ X, Function.mulSupport (fun w : FinitePlace E => w c) := by
      ext w
      simp [h_span, Function.mem_mulSupport]
    rw [this]
    exact Set.Finite.biUnion X.finite_toSet
      (fun c hc => FinitePlace.hasFiniteMulSupport (h_log_height_nonneg_4 c hc))
  set R : FinitePlace F → FinitePlace E → Prop :=
    fun l w => ∀ x : 𝓞 F, l (x : F) < 1 ↔ w (f x) < 1 with r_def
  have relation_is_functional : ∀ w l₁ l₂, R l₁ w → R l₂ w → l₁ = l₂ := fun w l₁ l₂ h₁ h₂ =>
    finite_place_valuation_bounds_2.finite_place_eq_of_maximal_ideal_eq l₁ l₂ (fun x => (h₁ x).trans (h₂ x).symm)
  have h_finite_9 : {l : FinitePlace F | ∃ w ∈ W, R l w}.Finite := by
    have : {l : FinitePlace F | ∃ w ∈ W, R l w} = ⋃ w ∈ W, {l | R l w} := by
      ext
      simp
    rw [this]
    exact Set.Finite.biUnion hW
      (fun w _ => Set.Subsingleton.finite (fun l₁ h₁ l₂ h₂ => relation_is_functional w l₁ l₂ h₁ h₂))
  refine ⟨h_finite_9.toFinset, ?_, ?_⟩
  · have hS' : ∀ l ∈ h_finite_9.toFinset, ∃ w ∈ W, R l w := fun l hl => by simpa using hl
    choose g h_monomial_in h_g_le_n_2 using hS'
    set G : h_finite_9.toFinset → FinitePlace E := fun x => g x.1 x.2 with h_zero
    have hginj : Set.InjOn G (h_finite_9.toFinset.attach : Set h_finite_9.toFinset) := by
      intro x₁ _ x₂ _ he
      apply Subtype.ext
      have h₂ := h_g_le_n_2 x₂.1 x₂.2
      have coroot_commutes_with_other_e : g x₁.1 x₁.2 = g x₂.1 x₂.2 := he
      rw [← coroot_commutes_with_other_e] at h₂
      exact relation_is_functional _ _ _ (h_g_le_n_2 x₁.1 x₁.2) h₂
    have index_shift_nonneg : ∀ w : FinitePlace E, 0 ≤ index_shift_fn w := fun w => Real.log_nonneg
      (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
    have h_convex_bound : ∀ x ∈ h_finite_9.toFinset.attach, index_shift_fn x.1 ≤ d * index_shift_fn (G x) := by
      intro ⟨l, hl⟩ _
      have hR := h_g_le_n_2 l hl
      show index_shift_fn l ≤ d * index_shift_fn (g l hl)
      have hp := P.prime l
      have hl' : ((P.p l : ℕ) : 𝓞 F) ∈ l.maximalIdeal.asIdeal := by
        rw [← finite_place_valuation_bounds_2.valuation_lt_one_iff_in_span_of_pi]
        simpa using P.lt l
      have hw' : ((P.p l : ℕ) : 𝓞 E) ∈ (g l hl).maximalIdeal.asIdeal := by
        rw [← finite_place_valuation_bounds_2.valuation_lt_one_iff_in_span_of_pi]
        have := (hR (P.p l : 𝓞 F)).mp (by simpa using P.lt l)
        simpa [hfp] using this
      calc index_shift_fn l ≤ finrank ℚ F * index_shift_fn (g l hl) := finite_place_valuation_bounds_2.residue_degree_inequality l (g l hl) _ hp hl' hw'
        _ ≤ d * index_shift_fn (g l hl) := by
          have := index_shift_nonneg (g l hl)
          gcongr
    have submean_ineq : ∑ w ∈ hW.toFinset, index_shift_fn w ≤ ∑ c ∈ X, 2 * Height.logHeight₁ c := by
      calc ∑ w ∈ hW.toFinset, index_shift_fn w
          ≤ ∑ w ∈ hW.toFinset, ∑ c ∈ X, (Real.posLog (w c) + Real.posLog (w c⁻¹)) := by
            apply Finset.sum_le_sum
            intro w hw
            obtain ⟨c, hc, hwc⟩ : ∃ c ∈ X, w c ≠ 1 := by simpa [h_span] using hw
            calc index_shift_fn w ≤ Real.posLog (w c) + Real.posLog (w c⁻¹) := finite_place_valuation_bounds_2.valuation_log_bound_finite_place_valuation_bounds_5 w (h_log_height_nonneg_4 c hc) hwc
              _ ≤ _ := Finset.single_le_sum
                  (f := fun c => Real.posLog (w c) + Real.posLog (w c⁻¹))
                  (fun c _ => add_nonneg Real.posLog_nonneg Real.posLog_nonneg) hc
        _ = ∑ c ∈ X, ∑ w ∈ hW.toFinset, (Real.posLog (w c) + Real.posLog (w c⁻¹)) :=
            Finset.sum_comm
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro c hc
            rw [Finset.sum_add_distrib]
            have h1 := finite_place_valuation_bounds_2.sum_mult_pos_log_le_finrank hW.toFinset (h_log_height_nonneg_4 c hc)
            have h2 := finite_place_valuation_bounds_2.sum_mult_pos_log_le_finrank hW.toFinset (inv_ne_zero (h_log_height_nonneg_4 c hc))
            rw [Height.logHeight₁_inv] at h2
            linarith
    have norm_le_one_2 : 0 ≤ 1 + 2 * ht b := by linarith
    calc ∑ l ∈ h_finite_9.toFinset, index_shift_fn l = ∑ x ∈ h_finite_9.toFinset.attach, index_shift_fn x.1 :=
          (Finset.sum_attach _ _).symm
      _ ≤ ∑ x ∈ h_finite_9.toFinset.attach, d * index_shift_fn (G x) := Finset.sum_le_sum h_convex_bound
      _ = ∑ w ∈ h_finite_9.toFinset.attach.image G, d * index_shift_fn w :=
          (Finset.sum_image (f := fun w => (d : ℝ) * index_shift_fn w) hginj).symm
      _ ≤ ∑ w ∈ hW.toFinset, d * index_shift_fn w := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro w hw
            simp only [Finset.mem_image] at hw
            obtain ⟨⟨l, hl⟩, -, rfl⟩ := hw
            simpa using h_monomial_in l hl
          · intro w _ _
            exact mul_nonneg (by positivity) (index_shift_nonneg w)
      _ = d * ∑ w ∈ hW.toFinset, index_shift_fn w := (Finset.mul_sum ..).symm
      _ ≤ d * ∑ c ∈ X, 2 * Height.logHeight₁ c := by gcongr
      _ ≤ d * ∑ c ∈ X, 2 * (D * (1 + 2 * ht b)) := by
          gcongr with c hc
          calc Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := h_log_height_7 c hc
            _ ≤ D * (1 + 2 * ht b) := by
              gcongr
      _ = d * (X.card * (2 * (D * (1 + 2 * ht b)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * ((s + s * s) * (2 * (D * (1 + 2 * ht b)))) := by gcongr
      _ ≤ 4 * d * D * (s + s * s) * (ht b + 1) := by
          have : (0 : ℝ) ≤ d * D * (s + s * s) := by positivity
          nlinarith
  · intro l hl v frame_derivative_formula
    obtain ⟨h_component_4, t, ht, hvt⟩ := frame_derivative_formula
    have hp := P.prime l
    have hvp : v (P.p l : dual_algebraic_closure_Q) < 1 := by
      have h1 := hvt (P.p l : F)
      have e : up ((P.p l : ℕ) : F) = (P.p l : dual_algebraic_closure_Q) := map_natCast _ _
      rw [e] at h1
      rw [h1]
      exact Real.rpow_lt_one (finite_place_valuation_bounds_2.finite_place_nonneg_finite_place_valuation_bounds_5 _ _) (P.lt l) ht
    obtain ⟨w, -, t', ht', hwt⟩ := bounded_complexity_polynomial_closure.restrict E v h_component_4 ⟨P.p l, hp.ne_zero, hvp⟩
    have hR : R l w := by
      intro x
      have e1 := finite_place_valuation_bounds_2.real_pow_lt_one_iff_finite_place_valuation_bounds_5 (finite_place_valuation_bounds_2.finite_place_nonneg_finite_place_valuation_bounds_5 l (x : F)) ht
      have e2 := finite_place_valuation_bounds_2.real_pow_lt_one_iff_finite_place_valuation_bounds_5 (finite_place_valuation_bounds_2.finite_place_nonneg_finite_place_valuation_bounds_5 w (f x)) ht'
      rw [← e1, ← e2, ← hvt, ← hwt, hf]
    have hz_2 : w ∉ W := fun hw => hl (by
      simp only [Set.Finite.mem_toFinset]
      exact ⟨w, hw, hR⟩)
    have house_one_le_one_house_function_and_theta_polynomials : ∀ c ∈ X, v (up c) = 1 := by
      intro c hc
      have : w c = 1 := by
        by_contra h
        exact hz_2 ⟨c, hc, h⟩
      rw [hwt, this, Real.one_rpow]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [← hcb i]
      exact house_one_le_one_house_function_and_theta_polynomials _ (Finset.mem_union_left _ (Finset.mem_image_of_mem tuple_x (Finset.mem_univ i)))
    · have h := house_one_le_one_house_function_and_theta_polynomials (tuple_x i - tuple_x j) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
      rwa [show up (tuple_x i - tuple_x j) = up (tuple_x i) - up (tuple_x j) from map_sub _ _ _, hcb, hcb] at h

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
