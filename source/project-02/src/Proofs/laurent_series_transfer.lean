import Proofs.subalgebra_extension_existence

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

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
    (hι : ∀ a : A, hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι a) ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩) (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ)
    {η : F⸨X⸩} (hη : η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)) :
    hahn_series_map_ring_hom_subalgebra_extension_existence σ (Ψ η * J ^ m) ∈ B := by
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have left_kernel_of_one_minus_eps : J ^ m = ∏ _i : Fin m, J := by simp
    rw [map_prod, left_kernel_of_one_minus_eps, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← laurent_map_commutes_derivative]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [map_add, add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    have aeval_scaling_homogeneous_norm_and_integral_dependence : Ψ (r • x) * J ^ m = ι r * (Ψ x * J ^ m) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hΨ, mul_assoc]
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence, map_mul]
    exact B.mul_mem (hι r) hx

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

theorem main_result_chain : theorem_chain_3_subalgebra_extension_existence := by
  intro pull convergent evaluation_uniqueness local_existence_main F E _ _ _ g m A σ ι μ η hg hm hr_intro hdisc intertwining_structured_decomposition_partition_3 top_val_eq
  obtain ⟨Ψ, J, y, z, hΨ, hchain, complex_sign_to_zmod2, h_lift_preserves_pair⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg hr_intro hdisc
  obtain ⟨B, ev, h_bdd_support, poly_span_vanishing, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, top_val_eq⟩ := top_val_eq
  have h_conj_form_structure : valuation_bounded_pair_condition (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y z := by
    have frame_derivative_formula : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (InfinitePlace.apply σ x))
    exact frame_derivative_formula ▸ h_lift_preserves_pair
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
    refine evaluation_uniqueness (2 * g) (hahn_series_map_ring_hom_subalgebra_extension_existence σ y) (hahn_series_map_ring_hom_subalgebra_extension_existence σ z) s s' (ev s ⟨_, hR y h_conj_form_structure.1⟩)
      (ev s ⟨_, hR z h_conj_form_structure.2.1⟩) (laurent_map_preserves_vanishing_order σ h_conj_form_structure.2.2.1) (laurent_map_preserves_vanishing_order σ h_conj_form_structure.2.2.2.1)
      (fun n => h_conj_form_structure.2.2.2.2.1 n) (fun n => h_conj_form_structure.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y h_conj_form_structure.1⟩).1 t (h_mem_set_5 hs), (hB ⟨_, hR z h_conj_form_structure.2.1⟩).1 t (h_mem_set_5 hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [h_log_height_bound_14 y h_conj_form_structure.1]
        exact (hB ⟨_, hR y h_conj_form_structure.1⟩).1 t (h_mem_set_5 hs')
      · rw [h_log_height_bound_14 z h_conj_form_structure.2.1]
        exact (hB ⟨_, hR z h_conj_form_structure.2.1⟩).1 t (h_mem_set_5 hs')
  obtain ⟨φ', h_remainder_27, h_phi_exists_5⟩ := (hB ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have h_deriv_eq_7 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (h_phi_exists_5 s hs).deriv
  have hH : hahn_series_map_ring_hom_subalgebra_extension_existence σ (Ψ η * J ^ m) ∈ B :=
    derivative_chain_rule_membership σ B hderiv ι hι Ψ J hΨ hchain m intertwining_structured_decomposition_partition_3.2
  let H : B := ⟨_, hH⟩
  have coeff_eq_product : (⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩ : B) * H = ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι a), hι a⟩ * φ' ^ m := by
    have H_product_rule : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    apply Subtype.ext
    change hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b) * hahn_series_map_ring_hom_subalgebra_extension_existence σ (Ψ η * J ^ m) = hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι a) * (φ' : ℂ⸨X⸩) ^ m
    rw [h_remainder_27, ← hΨ a, ← hΨ b, laurent_map_commutes_derivative, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, H_product_rule]
  have h_bounded_height_3n : (⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := laurent_map_injective σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (hdisc.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ hdisc.1))
  have morphism_evaluation_at_points := (hB ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩).2.2.1 h_bounded_height_3n
  obtain ⟨sign_to_zmod2_3, h_alg_indep_apply⟩ := complex_sign_to_zmod2 m η intertwining_structured_decomposition_partition_3.1
  have diff_on_ball := (hB H).2.2.2 (fun n hn => show σ _ = 0 by rw [sign_to_zmod2_3 n hn, map_zero])
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  let h : ℂ → ℂ := Function.update (fun s => ev s H) 0 ((H : ℂ⸨X⸩).coeff 0)
  have existence_special_eigenvector : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs evaluation_property
    have corollary_Q : ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩ ≠ 0 := fun h0 => evaluation_property ⟨h_mem_set_5 hs, h0⟩
    have ev_s_congr := congrArg (ev s) coeff_eq_product
    simp only [map_mul, map_pow] at ev_s_congr
    have hHs : ev s H = ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι a), hι a⟩ / ev s ⟨hahn_series_map_ring_hom_subalgebra_extension_existence σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      rw [div_mul_eq_mul_div, eq_div_iff corollary_Q, mul_comm]
      exact ev_s_congr
    have exponential_inverse_for_level_two : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [h, G, Function.update_of_ne (show s ≠ 0 from hs.2), hHs, h_deriv_eq_7 s (h_mem_set_5 hs)]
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
  have h_sieve_weight := local_existence_main.1 h (1 / 50) (2 / m) (by norm_num) (by positivity)
    (diff_on_ball.mono (ball_subset_ball (by norm_num)))
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (morphism_evaluation_at_points.ae_notMem volume)] with s hs evaluation_property
    exact existence_special_eigenvector s hs evaluation_property
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, Function.update_self]
    exact congrArg σ h_alg_indep_apply
  rw [hball, h0] at h_sieve_weight
  exact norm_bound_from_enpower hm (h_sieve_weight.trans extension_defect)

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure
