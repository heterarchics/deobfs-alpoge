import Proofs.specialization_height_bounds_2
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B ideal_saturation_main_theorems.C ideal_saturation_main_theorems.K.field_data

namespace ideal_saturation_main_theorems.L

theorem specialization_discriminant_bound_chain : structure_gauge_data → inductive_step_statement_effective_nullstellensatz_framework → prime_generation_criterion → primitive_recursive_height_discriminant → specialization_height_bound_specialization_height_bounds → ideal_generation_and_covering → representable_via polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds → specialization_discriminant_bound_specialization_height_bounds := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, weighted_root_sum, hh⟩ ⟨tuple_x, pb, hb⟩ ⟨r1, ce, perm_cond_apply, r2⟩ predicate_pullback_morphism
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.closure_under_arithmetic_2 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := predicate_pullback_morphism (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, perm_cond_apply.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => tuple_x (s₂ σ) + ch (s₂ σ), ad (pb.comp p2) (weighted_root_sum.comp p2), ?_⟩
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
  obtain ⟨τ, rfl, matrix_divisibility_implies_subspace_preservation⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  exact finrank_bound_by.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (le_of_eq (by rw [pow_add, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ _ (by omega) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast r1)) l1)
      gt c2 (hh (s₂ σ) k p M _ K y τ (by omega) lp M0 matrix_divisibility_implies_subspace_preservation measurable_option_wrap))

end ideal_saturation_main_theorems.L
