import Proofs.gauge_data_framework
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open MvPolynomial NumberField derivation_frame_existence ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B

theorem finrank_bound_by.transcendence_basis_from_generic {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ y : Fin n → R, IsTranscendenceBasis k y := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans h)
  exact ⟨_, hs.comp_equiv e.symm⟩

theorem finrank_bound_by.up {N n c c' : ℕ} {B B' : ℝ} {K : Type} [Field K] [NumberField K] {I : Ideal (exponential_map_posdef N K)} (l : c ≤ c') (l' : B ≤ B') :
    bounded_degree_extension_effective_nullstellensatz_framework n c B I → bounded_degree_extension_effective_nullstellensatz_framework n c' B' I := fun ⟨L, R, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, choice_n0_cubic_bound, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, choice_n0_cubic_bound, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => (h α).trans l'⟩

theorem finrank_bound_by.commutation_of_map_and_gen (o : structure_gauge_data) {N : ℕ} {K L J : Type} [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → exponential_map_posdef N K) :
    saturation_2 ((saturation_2 (gen G)).map (map φ)) = saturation_2 (gen (span_2 φ G)) := by
  let _ := φ.toAlgebra
  rw [((o.gen N K J G).2.2.2 L φ).1]
  exact (congrArg saturation_2 (o.field N K L (gen G)).2.1.symm).trans (o.sat N L _).2.1

theorem nine_proposition_implication_chain : structure_gauge_data → inductive_step_statement_effective_nullstellensatz_framework → prime_generation_criterion → ring_homomorphism_transfer_property → computable_height_bound_number_field → height_bound_from_form_property → ideal_generation_and_covering → representable_via main_implication_effective_nullstellensatz_framework_2 → height_bound_from_generators := by
  rintro o ⟨cm, pm, hm⟩ ir bound_card_product_function_space ⟨E, pE, ch, weighted_root_sum, hh⟩ ⟨tuple_x, pb, hb⟩ ⟨r1, ce, perm_cond_apply, r2⟩ predicate_pullback_morphism
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.closure_under_arithmetic_2 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := predicate_pullback_morphism (fun σ k => E (σ + k + k))
    (pE.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) Primrec.snd).to_comp)
  obtain ⟨g, poly_grade, entropy_bound_m, r_log_bound⟩ := o.monotone_majorization_2 ch weighted_root_sum
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, perm_cond_apply.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => tuple_x (s₂ σ) * (g (s₂ σ) + 1), ((o.closure_under_arithmetic_2 _ _).2 (pb.comp p2) (ad (poly_grade.comp p2) (.const 1))).2.1, ?_⟩
  intro σ N n d s M K _ _ G hσ M0 equiv_fin_to_finsupp gt go
  have nN := ((o.f_is_additive N n K _).2 ((o.f_is_additive N n K _).1 d 0 0 equiv_fin_to_finsupp).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, measurable_option_wrap⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have main_complexity_class_axioms_result := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [zero_adjoined_range, Set.image_insert_eq, map_zero, ← Set.range_comp] at main_complexity_class_axioms_result
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have h_exists_18 := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 equiv_fin_to_finsupp
  rw [finrank_bound_by.commutation_of_map_and_gen o] at h_exists_18
  have pr : (saturation_2 (gen (span_2 φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := equiv_fin_to_finsupp.integral ℂ φ
    rwa [← finrank_bound_by.commutation_of_map_and_gen o, ← show P = saturation_2 _ from Ideal.ext b]
  have ga : linear_independence_condition_effective_nullstellensatz_framework n d (cm σ) e (span_2 φ G) := by
    obtain ⟨pair_zero_eq_eq, R, _, _, x, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := gt
    obtain ⟨⟨R', _, _, j, det_valuation⟩, up⟩ := (o.valuation_divisibility_axioms N d K R _ G x pair_zero_eq_eq.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j eta2_over_eta3_cubed det_valuation
    obtain ⟨z, hz⟩ := finrank_bound_by.transcendence_basis_from_generic (det_valuation.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.derivation_axioms_2 ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.valuation_divisibility_axioms N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) h_exists_18 (b.2 analytic_zeta_polynomial_dependence_result) e fun l => ?_
    obtain ⟨q, -, u⟩ := main_complexity_class_axioms_result.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, anticommuting_kernel_product, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), span_2 φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.smooth_case_iff_characterization N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga main_complexity_class_axioms_result
  obtain ⟨τ, rfl, matrix_divisibility_implies_subspace_preservation⟩ := (bound_card_product_function_space _ K ℂ φ _ k p y τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := hh (s₁ σ + k + k) k _ p M K y τ (by omega) M0 matrix_divisibility_implies_subspace_preservation measurable_option_wrap
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine finrank_bound_by.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((r_log_bound (s₁ σ + k + k)).trans (entropy_bound_m (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))

end ideal_saturation_main_theorems.C
