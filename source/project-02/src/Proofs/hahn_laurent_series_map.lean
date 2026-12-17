import Proofs.bivariate_transcendence
import Proofs.laurent_pole_order

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.admissible_growth
open height_bound_conjectures_2 NumberField IntermediateField
open integral_covering_and_lifting (leading_term_at_k bounded_support_step)
open differential_operator_structure (order_gap_property valuation_bounded_pair_condition)
open differential_operator_structure.laurent_pole_base_change
open LaurentSeries (derivative)
open scoped LaurentSeries

section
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


private lemma laurent_series_map_preserves_order (σ : E →+* ℂ) (f : E⸨X⸩) : (hahn_series_map_ring_hom_subalgebra_extension_existence σ f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  refine (hahn_series_order_eq_eventual_arithmetic_properties ?_ fun m hm => ?_).1
  · rw [hahn_series_map_coeff_subalgebra_extension_existence, map_ne_zero]
    rw [← HahnSeries.leadingCoeff_eq]
    exact mt HahnSeries.leadingCoeff_eq_zero.1 hf
  · rw [hahn_series_map_coeff_subalgebra_extension_existence, HahnSeries.coeff_eq_zero_of_lt_order hm, map_zero]

end

private lemma adjoin_preserves_nonpositive_order {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    (ρ : F →+* ℂ) (Φ : F⸨X⸩ →+* ℂ⸨X⸩) (hc : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (ρ c))
    (ho : ∀ a ∈ A, (Φ a).order = a.order) {f : ℂ⸨X⸩} (hf : f ∈ Algebra.adjoin ℂ (Φ '' A)) : f.order ≤ 0 := by
  set V := Submodule.span ℂ ((fun k => Φ (normalized_pole_element A k)) '' {k | has_element_of_pole_order A k}) with hV
  have h1 : ∀ a ∈ A, Φ a ∈ V := by
    intro a ha
    have := mem_span_of_basis_elements hA ha
    clear ha
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul c x _ hx =>
      rw [smul_eq_algebraMap_mul, map_mul, hc, ← smul_eq_algebraMap_mul]
      exact V.smul_mem _ hx
  have h2 : ∀ v ∈ V, f * v ∈ V := by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro v frame_derivative_formula
      induction frame_derivative_formula using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        rw [← map_mul]
        exact h1 _ (A.mul_mem ha (normalized_pole_element_mem A k))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
      | smul c x _ hx =>
        rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul]
        exact V.smul_mem _ hx
    | algebraMap c =>
      intro v frame_derivative_formula
      rw [← smul_eq_algebraMap_mul]
      exact V.smul_mem _ frame_derivative_formula
    | add x y _ _ hx hy => intro v frame_derivative_formula; rw [add_mul]; exact V.add_mem (hx v frame_derivative_formula) (hy v frame_derivative_formula)
    | mul x y _ _ hx hy => intro v frame_derivative_formula; rw [mul_assoc]; exact hx _ (hy v frame_derivative_formula)
  have h3 : f ∈ V := by simpa using h2 _ (h1 1 A.one_mem)
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · simp [rational_in_zmultiples_implies_zero]
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h3
  have kernel_nonzero : l ≠ 0 := by rintro rfl; exact rational_in_zmultiples_implies_zero (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 kernel_nonzero
  have hb : ∀ k ∈ l.support, Φ (normalized_pole_element A k) ≠ 0 ∧ (Φ (normalized_pole_element A k)).order = -k := fun k hk => by
    have hm := nonzero_and_order_of_pole (normalized_pole_element_has_pole (hl hk))
    exact ⟨(map_ne_zero Φ).2 hm.1, (ho _ (normalized_pole_element_mem A k)).trans hm.2⟩
  rw [(order_of_linear_combination_of_poles _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1]
  omega

theorem main_theorem_long_implication_chain : valuation_subring_main_results := by
  intro hG pull convergent clear height_with_iff g m M N hg
  obtain ⟨c, hc1, hc⟩ := height_with_iff (2 * g) m M N (by omega)
  refine ⟨c, hc1, ?_⟩
  intro F K _ _ _ _ h_le_hi E _ _ j n adjoin_element_of_sequence σ ι μ s τ hτ hr_intro hdisc every_mv_polynomial_is_bounded h_cong_lift
  have hgen := ((hG.field_valuation_2 F K).1 _).2 ⟨h_le_hi, rfl⟩
  obtain ⟨hA, -⟩ := hG.main_hypotheses_bundle F K _ j hgen ⟨τ, hτ⟩
  obtain ⟨-, -, hfr⟩ := hG.cardinality_delta_norm_bounds F K _ j hgen ⟨τ, hτ⟩
  have frame_derivative_formula : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨ball_weighted_finsupp, y, a, e, intertwining_witness, hy_witness, ha, h_eval_lift_zero⟩ := clear F E g n m _ adjoin_element_of_sequence (InfinitePlace.mk σ).1 ι μ _ hdisc every_mv_polynomial_is_bounded
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, complex_sign_to_zmod2, h_lift_preserves_pair⟩ := pull F E g _ (InfinitePlace.mk σ).1 ι μ hg hr_intro ball_weighted_finsupp
  obtain ⟨B, ev, hconv⟩ := exists_laurent_subalgebra convergent
  obtain ⟨h_bdd_support, poly_span_vanishing, hB⟩ := id hconv
  have h_set_eq_singleton : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
    ext x
    exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (frame_derivative_formula x))
  rw [h_set_eq_singleton] at h_lift_preserves_pair hy_witness
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), hahn_series_map_ring_hom_subalgebra_extension_existence σ f ∈ B :=
    fun f hf => laurent_map_adjoin_mem_subalgebra_extended σ B h_bdd_support poly_span_vanishing h_lift_preserves_pair hf
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let Φ : F⸨X⸩ →+* ℂ⸨X⸩ := (hahn_series_map_ring_hom_subalgebra_extension_existence σ).comp Ψ
  let Θ : K →+* ℂ⸨X⸩ := Φ.comp (j : K →+* F⸨X⸩)
  have hΘ : ∀ f, Θ f = hahn_series_map_ring_hom_subalgebra_extension_existence σ (Ψ (j f)) := fun _ => rfl
  have forall_degree_cond : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (σ.comp (algebraMap F E) c) := by
    intro c
    have := hΨ (algebraMap F _ c)
    rw [AlgHom.commutes, algebra_map_laurent_compat] at this
    change hahn_series_map_ring_hom_subalgebra_extension_existence σ (Ψ (algebraMap F _ c)) = _
    rw [show Ψ (algebraMap F _ c) = _ from this, laurent_map_commutes_algebra_map]
    rfl
  have hη : Θ s * derivative ℂ (Θ τ) ^ m = hahn_series_map_ring_hom_subalgebra_extension_existence σ (Ψ (j s * derivative F (j τ) ^ m) * J ^ m) := by
    rw [hΘ, hΘ, laurent_map_commutes_derivative, hchain]
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
  obtain ⟨sign_to_zmod2_3, h_alg_indep_apply⟩ := complex_sign_to_zmod2 m _ every_mv_polynomial_is_bounded.1
  have h_embed_fixed : Transcendental F τ := by
    intro halg
    obtain ⟨b, rfl⟩ := h_le_hi.2 τ halg
    have := hr_intro.1 _ ((valuation_adjoin_subalgebra j).algebraMap_mem b)
    rw [AlgHom.commutes] at hτ
    omega
  have hU : ∀ {k : ℕ} {w : E⸨X⸩}, leading_term_at_k k w → bounded_support_step {x | ‖σ x‖ ≤ 1} w → good_laurent_element k (hahn_series_map_ring_hom_subalgebra_extension_existence σ w) :=
    fun h1 h2 => ⟨laurent_map_preserves_vanishing_order σ h1, fun n => h2 n⟩
  have key := hc F K h_le_hi B ev (σ.comp (algebraMap F E)) Θ (hahn_series_map_ring_hom_subalgebra_extension_existence σ y₀) (hahn_series_map_ring_hom_subalgebra_extension_existence σ z₀) s τ hconv
    (RingHom.ext fun b => by
      change Φ (j (algebraMap F K b)) = _
      rw [AlgHom.commutes, forall_degree_cond]; rfl)
    (hU h_lift_preserves_pair.2.2.1 h_lift_preserves_pair.2.2.2.2.1) (hU h_lift_preserves_pair.2.2.2.1 h_lift_preserves_pair.2.2.2.2.2.1) ?_ ?_ h_embed_fixed ?_ h_cong_lift
  · rwa [hη, hahn_series_map_coeff_subalgebra_extension_existence, h_alg_indep_apply] at key
  · intro f hf
    refine adjoin_preserves_nonpositive_order hr_intro.1 _ Φ forall_degree_cond (fun a ha => ?_) (Algebra.adjoin_le ?_ hf)
    · change (hahn_series_map_ring_hom_subalgebra_extension_existence σ (Ψ a)).order = _
      rw [laurent_series_map_preserves_order, hΨ ⟨a, ha⟩, (ball_weighted_finsupp.2.1 _).1]
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), hahn_series_map_ring_hom_subalgebra_extension_existence σ w ∈ Algebra.adjoin ℂ (Φ '' valuation_adjoin_subalgebra j) :=
        fun w hw => laurent_map_adjoin_mem_subalgebra σ _ (by
          rintro _ ⟨b, rfl⟩
          exact Algebra.subset_adjoin ⟨b.1, b.2, congrArg (hahn_series_map_ring_hom_subalgebra_extension_existence σ) (hΨ b)⟩) hw
      rintro _ (rfl | rfl)
      exacts [h _ h_lift_preserves_pair.1, h _ h_lift_preserves_pair.2.1]
  · apply le_antisymm
    · have hyz : ∀ w ∈ Algebra.adjoin E {y₀, z₀}, hahn_series_map_ring_hom_subalgebra_extension_existence σ w ∈ ℂ⟮hahn_series_map_ring_hom_subalgebra_extension_existence σ y₀, hahn_series_map_ring_hom_subalgebra_extension_existence σ z₀⟯ :=
        fun w hw => laurent_map_adjoin_mem_subalgebra σ (ℂ⟮hahn_series_map_ring_hom_subalgebra_extension_existence σ y₀, hahn_series_map_ring_hom_subalgebra_extension_existence σ z₀⟯).toSubalgebra (by
          rintro _ (rfl | rfl)
          exacts [subset_adjoin ℂ _ (Or.inl rfl), subset_adjoin ℂ _ (Or.inr rfl)]) hw
      have hoff : ∀ f, j f ∈ valuation_adjoin_subalgebra j → Θ f ∈ ℂ⟮hahn_series_map_ring_hom_subalgebra_extension_existence σ y₀, hahn_series_map_ring_hom_subalgebra_extension_existence σ z₀⟯ := by
        intro f hf
        obtain ⟨-, d, hd, moller_character_formula, bilinear_form_action_on_basis⟩ := h_lift_preserves_pair.2.2.2.2.2.2 (ι ⟨_, hf⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
        have h1 := hyz _ bilinear_form_action_on_basis
        have h2 := hyz d (Algebra.adjoin_mono (by simp) hd)
        have h3 : Θ f = hahn_series_map_ring_hom_subalgebra_extension_existence σ (d * ι ⟨_, hf⟩) / hahn_series_map_ring_hom_subalgebra_extension_existence σ d := by
          rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 moller_character_formula), ← hΨ, hΘ]
        rw [h3]
        exact div_mem h1 h2
      rw [adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      obtain ⟨d, moller_character_formula, hd, bilinear_form_action_on_basis⟩ := hfr f
      have h3 : Θ f = Θ (d * f) / Θ d := by
        rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 moller_character_formula)]
      rw [h3]
      exact div_mem (hoff _ ((hA _).2 ⟨_, bilinear_form_action_on_basis, rfl⟩)) (hoff _ ((hA _).2 ⟨_, hd, rfl⟩))
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), hahn_series_map_ring_hom_subalgebra_extension_existence σ w ∈ adjoin ℂ (Set.range Θ) :=
        fun w hw => laurent_map_adjoin_mem_subalgebra σ (adjoin ℂ (Set.range Θ)).toSubalgebra (by
          rintro _ ⟨b, rfl⟩
          obtain ⟨f, -, hf⟩ := (hA b.1).1 b.2
          exact subset_adjoin ℂ _ ⟨f, by rw [hΘ, hf, hΨ]⟩) hw
      rw [adjoin_le_iff]
      rintro _ (rfl | rfl)
      exacts [h _ h_lift_preserves_pair.1, h _ h_lift_preserves_pair.2.1]
  · rw [hη]
    refine ⟨fun k hk => by rw [hahn_series_map_coeff_subalgebra_extension_existence, sign_to_zmod2_3 k hk, map_zero], hahn_series_map_ring_hom_subalgebra_extension_existence σ y, n, e, fun i => σ (a i),
      hU intertwining_witness hy_witness, fun i => frame_derivative_formula (a i) ▸ ha i, ?_⟩
    have := derivative_chain_rule_membership σ B hderiv ι hR Ψ J hΨ hchain m (h_eval_lift_zero Ψ hΨ)
    simpa only [map_mul, map_pow, map_prod, map_sub, laurent_map_commutes_algebra_map, mul_assoc] using this

end bounded_height_framework.smooth_proper_integral_curve.admissible_growth
