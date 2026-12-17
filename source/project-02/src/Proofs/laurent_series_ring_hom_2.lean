import Proofs.algebraic_integer_height_bound

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
open integral_covering_and_lifting (leading_term_at_k bounded_support_step)
open differential_operator_structure (order_gap_property valuation_bounded_pair_condition coprime_polynomial_existence valuation_hahn_evaluation evaluation_uniqueness_small_ball local_existence_statement)

variable {E : Type} [Field E]

private def hahn_series_map_ring_hom_subalgebra_extension_existence (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
  toFun f := f.map σ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f f' := by
    ext n
    exact congrArg (fun x : ℂ⸨X⸩ => x.coeff n) (HahnSeries.map_mul (x := f) (y := f') σ.toNonUnitalRingHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma hahn_series_map_coeff_subalgebra_extension_existence (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (hahn_series_map_ring_hom_subalgebra_extension_existence σ f).coeff n = σ (f.coeff n) := rfl

private lemma laurent_map_injective (σ : E →+* ℂ) : Function.Injective (hahn_series_map_ring_hom_subalgebra_extension_existence σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [hahn_series_map_coeff_subalgebra_extension_existence] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma laurent_map_commutes_algebra_map (σ : E →+* ℂ) (e : E) :
    hahn_series_map_ring_hom_subalgebra_extension_existence σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, hahn_series_map_coeff_subalgebra_extension_existence]

private lemma algebra_map_laurent_compat {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma laurent_map_commutes_derivative (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (hahn_series_map_ring_hom_subalgebra_extension_existence σ f) = hahn_series_map_ring_hom_subalgebra_extension_existence σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, hahn_series_map_coeff_subalgebra_extension_existence]

private lemma laurent_map_preserves_vanishing_order (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : leading_term_at_k k y) : leading_term_at_k k (hahn_series_map_ring_hom_subalgebra_extension_existence σ y) :=
  ⟨by simp [hahn_series_map_coeff_subalgebra_extension_existence, hy.1], fun n hn => by simp [hahn_series_map_coeff_subalgebra_extension_existence, hy.2 n hn]⟩

private lemma laurent_map_adjoin_mem_subalgebra (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, hahn_series_map_ring_hom_subalgebra_extension_existence σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : hahn_series_map_ring_hom_subalgebra_extension_existence σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [laurent_map_commutes_algebra_map]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma laurent_map_adjoin_mem_subalgebra_extended (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (h_bdd_support : ∀ f, bounded_support_step {a | ‖a‖ ≤ 1} f → f ∈ B)
    (poly_span_vanishing : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : valuation_bounded_pair_condition R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : hahn_series_map_ring_hom_subalgebra_extension_existence σ f ∈ B := by
  obtain ⟨-, -, -, -, hy_witness, h_witness_141, hint⟩ := hp
  have hy : hahn_series_map_ring_hom_subalgebra_extension_existence σ y ∈ B := h_bdd_support _ fun n => hy_witness n
  have hz : hahn_series_map_ring_hom_subalgebra_extension_existence σ z ∈ B := h_bdd_support _ fun n => h_witness_141 n
  have h_choose_7 : ∀ x ∈ Algebra.adjoin E {y}, hahn_series_map_ring_hom_subalgebra_extension_existence σ x ∈ B := fun x hx =>
    laurent_map_adjoin_mem_subalgebra σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have h_adjoin_map : ∀ x ∈ Algebra.adjoin E {y, z}, hahn_series_map_ring_hom_subalgebra_extension_existence σ x ∈ B := fun x hx =>
    laurent_map_adjoin_mem_subalgebra σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine poly_span_vanishing _ ?_ ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ c, h_choose_7 c hc,
    fun h0 => hc0 (laurent_map_injective σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact h_adjoin_map _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((hahn_series_map_ring_hom_subalgebra_extension_existence σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => h_choose_7 x.1 x.2))
    (hahn_series_map_ring_hom_subalgebra_extension_existence σ) (by ext x; rfl) hfi

private lemma laurent_map_algebra_hom_unique_on_adjoin (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) (e e' : B →ₐ[ℂ] ℂ) {S : Set E⸨X⸩}
    (hmem : ∀ f ∈ Algebra.adjoin E S, hahn_series_map_ring_hom_subalgebra_extension_existence σ f ∈ B)
    (hS : ∀ (x : E⸨X⸩) (hx : x ∈ S), e ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ x, hmem x (Algebra.subset_adjoin hx)⟩ =
      e' ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ x, hmem x (Algebra.subset_adjoin hx)⟩)
    {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : e ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ f, hmem f hf⟩ = e' ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ f, hmem f hf⟩ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    have hr : (⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (algebraMap E E⸨X⸩ r), hmem _ (Subalgebra.algebraMap_mem _ r)⟩ : B) =
        algebraMap ℂ B (σ r) := Subtype.ext (laurent_map_commutes_algebra_map σ r)
    rw [hr, AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' ihx h_add_case =>
    have hsum : (⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (x + x'), hmem _ (add_mem hx hx')⟩ : B) =
        ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ x, hmem x hx⟩ + ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ x', hmem x' hx'⟩ := Subtype.ext (map_add _ _ _)
    rw [hsum, map_add, map_add, ihx, h_add_case]
  | mul x x' hx hx' ihx h_add_case =>
    have H_product_rule : (⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (x * x'), hmem _ (mul_mem hx hx')⟩ : B) =
        ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ x, hmem x hx⟩ * ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ x', hmem x' hx'⟩ := Subtype.ext (map_mul _ _ _)
    rw [H_product_rule, map_mul, map_mul, ihx, h_add_case]

private lemma derivative_chain_rule_membership {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), hahn_series_map_ring_hom_subalgebra_extension_existence σ f ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩)
    (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ) {x : E⸨X⸩}
    (hx : x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun a : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (a i).1))) :
    hahn_series_map_ring_hom_subalgebra_extension_existence σ (x * J ^ m) ∈ B := by
  have hι : ∀ a : A, hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι a) ∈ B := fun a => hR _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have left_kernel_of_one_minus_eps : J ^ m = ∏ _i : Fin m, J := by simp
    rw [left_kernel_of_one_minus_eps, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← laurent_map_commutes_derivative]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, map_mul]
    exact B.mul_mem (hR r r.2) hx

private lemma hahn_series_of_power_series_neg_coeff_zero_hahn_series_laurent_diophantine_approximation (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma hahn_series_of_power_series_eq_self (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma hahn_series_single_pow_mul_coeff (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma hahn_series_algebra_map_coeff_hahn_series_laurent_diophantine_approximation (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma hahn_series_single_one_has_sum (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma power_series_norm_lower_bound {c : ℤ → ℂ} {s w : ℂ} (hneg : ∀ n < 0, c n = 0) (h0 : c 0 = 1)
    (hle : ∀ n, ‖c n‖ ≤ 1) (hs : ‖s‖ < 1 / 50) (hw : HasSum (fun n => c n * s ^ n) w) : 48 / 49 ≤ ‖w‖ := by
  set r := ‖s‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℤ => if 0 < n then r ^ n else 0) (r * (1 - r)⁻¹) := by
    have h_sum_bound_21 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · convert h_sum_bound_21 using 1
      ext k
      simp only [Function.comp_apply]
      rw [ite_eq_left (by omega), ← Nat.cast_succ, zpow_natCast, pow_succ, mul_comm]
    · intro n hn
      rw [ite_eq_right]
      intro hpos
      exact hn ⟨(n - 1).toNat, by simp only; omega⟩
  have hdiff : HasSum (fun n => c n * s ^ n - if n = 0 then 1 else 0) (w - 1) := hw.sub (hasSum_ite_eq 0 1)
  have hbound := hdiff.norm_le_of_bounded hg fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hneg n hn, ite_eq_right hn.ne, ite_eq_right (not_lt.mpr hn.le)]
      simp
    · simp [h0]
    · rw [ite_eq_right hn.ne', sub_zero, ite_eq_left hn, norm_mul, norm_zpow]
      exact mul_le_of_le_one_left (zpow_nonneg hr0 _) (hle n)
  have hq : r * (1 - r)⁻¹ ≤ 1 / 49 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have h1 := norm_sub_norm_le (1 : ℂ) w
  rw [norm_sub_rev] at h1
  norm_num at h1
  linarith

private lemma norm_bound_from_enpower {c : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ‖c‖ₑ ^ (2 / m : ℝ) * ENNReal.ofReal ((1 / 50 : ℝ) ^ 2) ≤ 1) : ‖c‖ ≤ 50 ^ m := by
  by_contra hle
  have hlt := not_le.mp hle
  have hpos : (0 : ℝ) < 2 / m := by positivity
  have exponential_inverse_for_level_two : (m : ℝ) * (2 / m) = 2 := by field_simp
  have key : (2500 : ℝ) < ‖c‖ ^ (2 / m : ℝ) := by
    have hlt' := Real.rpow_lt_rpow (by positivity) hlt hpos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), exponential_inverse_for_level_two] at hlt'
    norm_num at hlt'
    exact hlt'
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h
  norm_num at h
  linarith

theorem main_implication_chain_2_hahn_series_main_theorems : main_implication_chain_infinite_place := by
  intro pull convergent evaluation_uniqueness local_existence_main clear F E _ _ _ g n m A adjoin_element_of_sequence σ ι μ η hg hm hr_intro hdisc every_mv_polynomial_is_bounded top_val_eq
  have frame_derivative_formula : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨ball_weighted_finsupp, y, c, N, intertwining_witness, hy_witness, hc, h_eval_lift_zero⟩ := clear F E g n m A adjoin_element_of_sequence (InfinitePlace.mk σ).1 ι μ η hdisc every_mv_polynomial_is_bounded
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, complex_sign_to_zmod2, h_lift_preserves_pair⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg hr_intro ball_weighted_finsupp
  obtain ⟨B, ev, h_bdd_support, poly_span_vanishing, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, top_val_eq⟩ := top_val_eq
  have h_conj_form_structure : valuation_bounded_pair_condition (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y₀ z₀ := by
    have h_set_eq_singleton : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (frame_derivative_formula x))
    exact h_set_eq_singleton ▸ h_lift_preserves_pair
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), hahn_series_map_ring_hom_subalgebra_extension_existence σ f ∈ B :=
    fun f hf => laurent_map_adjoin_mem_subalgebra_extended σ B h_bdd_support poly_span_vanishing h_conj_form_structure hf
  have hι : ∀ x : A, hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι x) ∈ B := fun x => hR _ (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let χ : ℂ → A →+* ℂ := fun s =>
    (ev s : B →+* ℂ).comp (RingHom.codRestrict ((hahn_series_map_ring_hom_subalgebra_extension_existence σ).comp (ι : A →+* E⸨X⸩)) B hι)
  have hχ : ∀ s x, χ s x = ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι x), hι x⟩ := fun _ _ => rfl
  have sep_poly_exists : ∀ s, (χ s).comp (algebraMap F A) = σ.comp (algebraMap F E) := by
    intro s
    ext c
    have : (⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι (algebraMap F A c)), hι _⟩ : B) = algebraMap ℂ B (σ (algebraMap F E c)) := by
      apply Subtype.ext
      change hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι (algebraMap F A c)) = algebraMap ℂ ℂ⸨X⸩ (σ (algebraMap F E c))
      rw [AlgHom.commutes, algebra_map_laurent_compat, laurent_map_commutes_algebra_map]
    show ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι (algebraMap F A c)), hι _⟩ = σ (algebraMap F E c)
    rw [this, AlgHom.commutes]
    rfl
  set U : Set ℂ := ball (0 : ℂ) (1 / 50) \ {0} with hU
  have hUopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have h_mem_set_5 : U ⊆ ball (0 : ℂ) 1 \ {0} :=
    Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hinj : ∀ s ∈ U, ∀ s' ∈ U, χ s = χ s' → s = s' := by
    intro s hs s' hs' hss
    have h_log_height_bound_14 : ∀ f (hf : f ∈ Algebra.adjoin E (Set.range ι)),
        ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ f, hR f hf⟩ = ev s' ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ f, hR f hf⟩ := by
      intro f hf
      refine laurent_map_algebra_hom_unique_on_adjoin σ B (ev s) (ev s') hR ?_ hf
      rintro _ ⟨x, rfl⟩
      exact (hχ s x).symm.trans ((congrArg (fun χ' : A →+* ℂ => χ' x) hss).trans (hχ s' x))
    refine evaluation_uniqueness (2 * g) (hahn_series_map_ring_hom_subalgebra_extension_existence σ y₀) (hahn_series_map_ring_hom_subalgebra_extension_existence σ z₀) s s' (ev s ⟨_, hR y₀ h_conj_form_structure.1⟩)
      (ev s ⟨_, hR z₀ h_conj_form_structure.2.1⟩) (laurent_map_preserves_vanishing_order σ h_conj_form_structure.2.2.1) (laurent_map_preserves_vanishing_order σ h_conj_form_structure.2.2.2.1)
      (fun n => h_conj_form_structure.2.2.2.2.1 n) (fun n => h_conj_form_structure.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y₀ h_conj_form_structure.1⟩).1 t (h_mem_set_5 hs), (hB ⟨_, hR z₀ h_conj_form_structure.2.1⟩).1 t (h_mem_set_5 hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [h_log_height_bound_14 y₀ h_conj_form_structure.1]
        exact (hB ⟨_, hR y₀ h_conj_form_structure.1⟩).1 t (h_mem_set_5 hs')
      · rw [h_log_height_bound_14 z₀ h_conj_form_structure.2.1]
        exact (hB ⟨_, hR z₀ h_conj_form_structure.2.1⟩).1 t (h_mem_set_5 hs')
  obtain ⟨φ', h_remainder_27, h_phi_exists_5⟩ := (hB ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have h_deriv_eq_7 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (h_phi_exists_5 s hs).deriv
  set Hc : ℂ⸨X⸩ := hahn_series_map_ring_hom_subalgebra_extension_existence σ (Ψ η * J ^ m) with h_continuous_on
  obtain ⟨sign_to_zmod2_3, h_alg_indep_apply⟩ := complex_sign_to_zmod2 m η every_mv_polynomial_is_bounded.1
  have h_neg_coeff_zero : ∀ k < 0, Hc.coeff k = 0 := fun k hk => by
    rw [h_continuous_on, hahn_series_map_coeff_subalgebra_extension_existence, sign_to_zmod2_3 k hk, map_zero]
  have h_b_dvd_h : hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b) * Hc = hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι a) * (φ' : ℂ⸨X⸩) ^ m := by
    have H_product_rule : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    rw [h_continuous_on, h_remainder_27, ← hΨ a, ← hΨ b, laurent_map_commutes_derivative, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, H_product_rule]
  set is_bounded_element_bounded_integer_matrix_constructions : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : is_bounded_element_bounded_integer_matrix_constructions ∈ B := h_bdd_support _ fun k => by
    show ‖is_bounded_element_bounded_integer_matrix_constructions.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  have h_place_attained : ∀ k, ‖σ (y.coeff k)‖ ≤ 1 := fun k => by
    have := hy_witness k
    simp only [Set.mem_ofPred_eq, frame_derivative_formula] at this
    exact this
  have hy : hahn_series_map_ring_hom_subalgebra_extension_existence σ y ∈ B := h_bdd_support _ fun k => h_place_attained k
  let full_theorem_hypotheses_bundle : B := ⟨is_bounded_element_bounded_integer_matrix_constructions, hX⟩
  let field_bound_b_exponential : B := ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ y, hy⟩
  set K := 2 * g * n * N with hK
  let algebraic_closure_Q_galois_stabilizer_arithmetic : B := full_theorem_hypotheses_bundle ^ K * (∏ i, (field_bound_b_exponential - algebraMap ℂ B (σ (c i)))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => is_bounded_element_bounded_integer_matrix_constructions ^ (2 * g) * (hahn_series_map_ring_hom_subalgebra_extension_existence σ y - algebraMap ℂ ℂ⸨X⸩ (σ (c i)))
  have hg0 : ((2 * g : ℕ) : ℤ) ≠ 0 := by omega
  have h_neg_coeff_zero_2 : ∀ i, ∀ k < 0, (S i).coeff k = 0 := by
    intro i k hk
    simp only [S]
    rw [hahn_series_single_pow_mul_coeff, HahnSeries.coeff_sub, hahn_series_algebra_map_coeff_hahn_series_laurent_diophantine_approximation, ite_eq_right (by omega), hahn_series_map_coeff_subalgebra_extension_existence,
      intertwining_witness.2 _ (by omega), map_zero, sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [hahn_series_single_pow_mul_coeff, HahnSeries.coeff_sub, hahn_series_algebra_map_coeff_hahn_series_laurent_diophantine_approximation, ite_eq_right (by omega), hahn_series_map_coeff_subalgebra_extension_existence, zero_sub,
      intertwining_witness.1, map_one, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => hahn_series_of_power_series_eq_self _ (h_neg_coeff_zero_2 i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, hp, hS0]
  let power_membership : PowerSeries ℂ := PowerSeries.mk fun k => Hc.coeff k
  have p_le_h : HahnSeries.ofPowerSeries ℤ ℂ power_membership = Hc := hahn_series_of_power_series_eq_self _ h_neg_coeff_zero
  have hQ : (algebraic_closure_Q_galois_stabilizer_arithmetic : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, algebraic_closure_Q_galois_stabilizer_arithmetic, full_theorem_hypotheses_bundle, field_bound_b_exponential]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc (2 * g) n N]
  have h_log_height_nonneg_2 : (algebraic_closure_Q_galois_stabilizer_arithmetic : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, map_pow, map_prod]
    simp [hp0]
  have h_coeff_in_b : hahn_series_map_ring_hom_subalgebra_extension_existence σ ((∏ i, (y - algebraMap E E⸨X⸩ (c i))) ^ N * Ψ η * J ^ m) ∈ B :=
    derivative_chain_rule_membership σ B hderiv ι hR Ψ J hΨ hchain m (h_eval_lift_zero Ψ hΨ)
  let b_value : B := full_theorem_hypotheses_bundle ^ K * ⟨_, h_coeff_in_b⟩
  have h_height_bound_16 : (b_value : ℂ⸨X⸩) = (algebraic_closure_Q_galois_stabilizer_arithmetic : ℂ⸨X⸩) * Hc := by
    simp only [b_value, algebraic_closure_Q_galois_stabilizer_arithmetic, full_theorem_hypotheses_bundle, field_bound_b_exponential, h_continuous_on]
    push_cast
    simp only [map_mul, map_pow, map_prod, map_sub, laurent_map_commutes_algebra_map]
    ring
  have h_hahn_series_eq : (b_value : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * power_membership) := by
    rw [h_height_bound_16, hQ, map_mul, p_le_h]
  have h_coeff_zero_10 : (b_value : ℂ⸨X⸩).coeff 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    rw [h_hahn_series_eq, hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, map_mul, ← hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, ← hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, ← hQ,
      h_log_height_nonneg_2, p_le_h, one_mul, h_continuous_on, hahn_series_map_coeff_subalgebra_extension_existence, h_alg_indep_apply]
  have h_eventually_eq_neg_imag : ∀ s ∈ U, ev s full_theorem_hypotheses_bundle = s := fun s hs => ((hB full_theorem_hypotheses_bundle).1 s (h_mem_set_5 hs)).unique (hahn_series_single_one_has_sum s)
  have h_eventually_eq_4 : ∀ s ∈ U, 1 < ‖ev s field_bound_b_exponential‖ := by
    intro s hs
    have hsr : ‖s‖ < 1 / 50 := mem_ball_zero_iff.mp hs.1
    have hXY : ((full_theorem_hypotheses_bundle ^ (2 * g) * field_bound_b_exponential : B) : ℂ⸨X⸩) = is_bounded_element_bounded_integer_matrix_constructions ^ (2 * g) * hahn_series_map_ring_hom_subalgebra_extension_existence σ y := rfl
    have hw := power_series_norm_lower_bound (c := fun k => ((full_theorem_hypotheses_bundle ^ (2 * g) * field_bound_b_exponential : B) : ℂ⸨X⸩).coeff k) (s := s)
      (fun k hk => by
        simp only [hXY]
        rw [hahn_series_single_pow_mul_coeff, hahn_series_map_coeff_subalgebra_extension_existence, intertwining_witness.2 _ (by omega), map_zero])
      (by simp only [hXY]; rw [hahn_series_single_pow_mul_coeff, hahn_series_map_coeff_subalgebra_extension_existence, zero_sub, intertwining_witness.1, map_one])
      (fun k => by simp only [hXY]; rw [hahn_series_single_pow_mul_coeff, hahn_series_map_coeff_subalgebra_extension_existence]; exact h_place_attained _)
      hsr ((hB (full_theorem_hypotheses_bundle ^ (2 * g) * field_bound_b_exponential)).1 s (h_mem_set_5 hs))
    rw [map_mul, map_pow, h_eventually_eq_neg_imag s hs, norm_mul, norm_pow] at hw
    have house_pow_le_pow_house : ‖s‖ ^ (2 * g) ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    by_contra ht
    rw [not_lt] at ht
    have := mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg s) (2 * g))
    linarith
  have h_ev_nonzero_2 : ∀ s ∈ U, ev s algebraic_closure_Q_galois_stabilizer_arithmetic ≠ 0 := by
    intro s hs
    simp only [algebraic_closure_Q_galois_stabilizer_arithmetic, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, h_eventually_eq_neg_imag s hs]
    refine mul_ne_zero (pow_ne_zero _ hs.2) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_))
    refine sub_ne_zero.mpr fun h => ?_
    have h1 := h_eventually_eq_4 s hs
    have h2 : ‖σ (c i)‖ ≤ 1 := by rw [← frame_derivative_formula]; exact hc i
    rw [h] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB b_value).2.2.2 (fun k hk => by rw [h_hahn_series_eq]; exact hahn_series_of_power_series_neg_coeff_zero_hahn_series_laurent_diophantine_approximation _ hk)
  have hf₂ := (hB algebraic_closure_Q_galois_stabilizer_arithmetic).2.2.2 (fun k hk => by rw [hQ]; exact hahn_series_of_power_series_neg_coeff_zero_hahn_series_laurent_diophantine_approximation _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · b_value) 0 ((b_value : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · algebraic_closure_Q_galois_stabilizer_arithmetic) 0 ((algebraic_closure_Q_galois_stabilizer_arithmetic : ℂ⸨X⸩).coeff 0)
  have f2_nonzero_on_ball : ∀ s ∈ ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, h_log_height_nonneg_2]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact h_ev_nonzero_2 s ⟨hs, h0⟩
  let h : ℂ → ℂ := fun s => f₁ s / f₂ s
  have hsub : ball (0 : ℂ) (1 / 50) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have diff_on_ball : DifferentiableOn ℂ h (ball (0 : ℂ) (1 / 50)) := (hf₁.mono hsub).div (hf₂.mono hsub) f2_nonzero_on_ball
  have h_bounded_height_3n : (⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := laurent_map_injective σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (ball_weighted_finsupp.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ ball_weighted_finsupp.1))
  have morphism_evaluation_at_points := (hB ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩).2.2.1 h_bounded_height_3n
  have coeff_eq_product : (⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩ : B) * b_value = ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι a), hι a⟩ * algebraic_closure_Q_galois_stabilizer_arithmetic * φ' ^ m := by
    apply Subtype.ext
    change hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b) * (b_value : ℂ⸨X⸩) = hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι a) * (algebraic_closure_Q_galois_stabilizer_arithmetic : ℂ⸨X⸩) * (φ' : ℂ⸨X⸩) ^ m
    rw [h_height_bound_16, mul_left_comm, h_b_dvd_h]
    ring
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  have existence_special_eigenvector : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs evaluation_property
    have corollary_Q : ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩ ≠ 0 := fun h0 => evaluation_property ⟨h_mem_set_5 hs, h0⟩
    have hQs := h_ev_nonzero_2 s hs
    have ev_s_congr := congrArg (ev s) coeff_eq_product
    simp only [map_mul, map_pow] at ev_s_congr
    have hHs : h s = ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι a), hι a⟩ / ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      simp only [h, f₁, f₂, Function.update_of_ne (show s ≠ 0 from hs.2)]
      rw [div_mul_eq_mul_div, div_eq_div_iff hQs corollary_Q]
      linear_combination ev_s_congr
    have exponential_inverse_for_level_two : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [G, hHs, h_deriv_eq_7 s (h_mem_set_5 hs)]
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), enorm_pow, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, exponential_inverse_for_level_two, ENNReal.rpow_two]
    rfl
  have phi_differentiable_on : DifferentiableOn ℂ ϕ U :=
    fun s hs => (h_phi_exists_5 s (h_mem_set_5 hs)).differentiableAt.differentiableWithinAt
  have ae_measurable_g : AEMeasurable G (volume.restrict U) := by
    have hcont : ∀ x : A, ContinuousOn (fun s => χ s x) U := fun x s hs =>
      ((hB ⟨_, hι x⟩).2.1.choose_spec.2 s (h_mem_set_5 hs)).continuousAt.continuousWithinAt
    exact (((hcont a).aemeasurable hUopen.measurableSet).div
      ((hcont b).aemeasurable hUopen.measurableSet)).enorm.pow_const _
  have hsum : ∀ T, ∑' s : {s // s ∈ U ∧ ϕ s = T}, G s ≤
      ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) := by
    intro T
    have coeff_zero_injective : Function.Injective (fun s : {s // s ∈ U ∧ ϕ s = T} =>
        (⟨χ s.1, sep_poly_exists s.1, s.2.2⟩ :
          {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T})) :=
      fun s s' hss => Subtype.ext (hinj s.1 s.2.1 s'.1 s'.2.1 (congrArg Subtype.val hss))
    exact ENNReal.tsum_comp_le_tsum_of_injective coeff_zero_injective (fun x => ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))
  have extension_defect : ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 ≤ 1 :=
    (local_existence_main.2 ϕ G U hUopen phi_differentiable_on ae_measurable_g).trans ((lintegral_mono hsum).trans top_val_eq)
  have h_sieve_weight := local_existence_main.1 h (1 / 50) (2 / m) (by norm_num) (by positivity) diff_on_ball
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (morphism_evaluation_at_points.ae_notMem volume)] with s hs evaluation_property
    exact existence_special_eigenvector s hs evaluation_property
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, f₁, f₂, Function.update_self, h_log_height_nonneg_2, h_coeff_zero_10, div_one]
  rw [hball, h0] at h_sieve_weight
  exact norm_bound_from_enpower hm (h_sieve_weight.trans extension_defect)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
