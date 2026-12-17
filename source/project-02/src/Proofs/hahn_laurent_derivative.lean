import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

theorem hahn_series_of_power_series_negative_coeff_zero_mordell_heights_and_laurent_derivatives {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem constant_coeff_aeval_shifted_polynomial {k : Type} [Field k] (p : k[X]) (a : k) :
    PowerSeries.constantCoeff (aeval (PowerSeries.C a + PowerSeries.X) p) = p.eval a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp

theorem hahn_series_algebra_map_quotient_coeff {k K : Type} [Field k] [Field K] [Algebra k K] (p : k[X]) (x y : K)
    (a b : k) (j : K →ₐ[k] k⸨X⸩) (h : hahn_series_embedding_condition j x y a b) :
    (∀ n < 0, (j (aeval x p / y)).coeff n = 0) ∧ (j (aeval x p / y)).coeff 0 = p.eval a / b := by
  obtain ⟨hx, hy0, hyb, hb⟩ := h
  set w := (j y).powerSeriesPart with hw
  have hwy : HahnSeries.ofPowerSeries ℤ k w = j y := by
    rw [hw, LaurentSeries.ofPowerSeries_powerSeriesPart, hy0, neg_zero, HahnSeries.single_zero_one,
      one_mul]
  have hw0 : PowerSeries.constantCoeff w = b := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, LaurentSeries.powerSeriesPart_coeff,
      hy0]
    simpa using hyb
  have hxs : j x = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C a + PowerSeries.X) := by
    rw [hx, map_add, HahnSeries.ofPowerSeries_X]
    rfl
  have hpx : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k (aeval (PowerSeries.C a + PowerSeries.X) p) := by
    rw [← Polynomial.aeval_algHom_apply, hxs]
    generalize PowerSeries.C a + PowerSeries.X = q0
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, map_mul, map_pow]
      congr 1
  have hb' : PowerSeries.constantCoeff w ≠ 0 := hw0 ▸ hb
  have inv_log_sq_bound : j (aeval x p / y) = HahnSeries.ofPowerSeries ℤ k
      (aeval (PowerSeries.C a + PowerSeries.X) p * w⁻¹) := by
    rw [map_div₀, hpx, map_mul, div_eq_mul_inv]
    congr 1
    rw [← hwy]
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hb', map_one]
  refine ⟨fun n hn => inv_log_sq_bound ▸ hahn_series_of_power_series_negative_coeff_zero_mordell_heights_and_laurent_derivatives _ n hn, ?_⟩
  rw [inv_log_sq_bound]
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
    (aeval (PowerSeries.C a + PowerSeries.X) p * w⁻¹) 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    hw0, constant_coeff_aeval_shifted_polynomial, div_eq_mul_inv]

theorem laurent_derivative_of_linear_plus_single {k : Type} [Field k] (norm_quotient_bound : Derivation k k⸨X⸩ k⸨X⸩)
    (hD0 : ∀ f, norm_quotient_bound f = LaurentSeries.derivative k f) (a : k) :
    LaurentSeries.derivative k (algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  rw [← hD0, map_add, norm_quotient_bound.map_algebraMap, zero_add, hD0]
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : n + 1 ≠ 1 := by omega
    simp [h1, hn, HahnSeries.coeff_one]

theorem derivative_product_in_span_mordell_heights_and_laurent_derivatives {k : Type} [Field k] (A : Subalgebra k k⸨X⸩) {α β : k⸨X⸩} (hα : α ∈ A)
    (hβ : β ∈ A) : α * LaurentSeries.derivative k β ∈ Submodule.span A
      (Set.range fun a : Fin 1 → A => ∏ i, LaurentSeries.derivative k (a i).1) := by
  have h : LaurentSeries.derivative k β =
      ∏ i : Fin 1, LaurentSeries.derivative k ((fun _ => (⟨β, hβ⟩ : A)) i).1 := by simp
  rw [h]
  exact Submodule.smul_mem _ (⟨α, hα⟩ : A) (Submodule.subset_span ⟨_, rfl⟩)

theorem dedekind_domain_valuation_subring_existence {K : Type} [Field K] (B : Subring K) [IsDedekindDomain B]
    (hfr : ∀ f : K, ∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) (m : Ideal B) [m.IsMaximal] :
    ∃ O : ValuationSubring K, B ≤ O.toSubring ∧ ∀ f ∈ O, ∃ s : B, s ∉ m ∧ f * s ∈ B := by
  by_cases hm : m = ⊥
  · refine ⟨⊤, fun _ _ => trivial, fun f _ => ?_⟩
    obtain ⟨c, hc, hc0, hcf⟩ := hfr f
    refine ⟨⟨c, hc⟩, ?_, by rwa [mul_comm]⟩
    rw [hm, Ideal.mem_bot]
    intro h
    exact hc0 (congrArg Subtype.val h)
  · set L := (LocalSubring.ofPrime B m).toSubring
    have : IsDiscreteValuationRing L :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hm L
    have : IsFractionRing L K := by
      refine IsFractionRing.of_field L K fun z => ?_
      obtain ⟨c, hc, hc0, hcz⟩ := hfr z
      refine ⟨⟨c * z, LocalSubring.le_ofPrime B m hcz⟩, ⟨c, LocalSubring.le_ofPrime B m hc⟩, ?_⟩
      change z = c * z / c
      field_simp
    let O : ValuationSubring K :=
      { toSubring := L
        mem_or_inv_mem' := fun f => (ValuationRing.isInteger_or_isInteger L f).imp
          (fun ⟨y, hy⟩ => hy ▸ y.2) (fun ⟨y, hy⟩ => hy ▸ y.2) }
    refine ⟨O, LocalSubring.le_ofPrime B m, fun f hf => ?_⟩
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.mk'_surjective m.primeCompl (⟨f, hf⟩ : L)
    have hs := IsLocalization.mk'_spec L r s
    simp only at h
    rw [h] at hs
    have hs' : f * ((s : B) : K) = (r : K) := congrArg Subtype.val hs
    exact ⟨s, s.2, hs' ▸ r.2⟩

theorem chain_to_laurent_series_decomposition_holds : chain_to_mordell_heights_and_laurent_derivatives_4 := by
  intro e generalized_eigenspace_mul_pow rev res k K _ _ _ _ g G p x y a b j hG hH hgen h_extra_46 hp
  obtain ⟨norm_quotient_bound, hD0⟩ := generalized_eigenspace_mul_pow k
  have h_admissible_representability := hahn_series_algebra_map_quotient_coeff p x y a b j h_extra_46
  refine ⟨⟨h_admissible_representability.1, ?_⟩, h_admissible_representability.2⟩
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, h_extra_46.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨φ, phi_exists, h_phi_component⟩ := e.has_neg_order_element k K g j hgen ht
  have h_not_in_range_2 : φ ∉ (algebraMap k K).range := by
    rintro ⟨c, rfl⟩
    rw [AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C, HahnSeries.order_C] at h_phi_component
    exact lt_irrefl _ h_phi_component
  obtain ⟨pred_trace, hfd, -⟩ := hgen.2 φ h_not_in_range_2
  obtain ⟨-, h_valuation_elem, fraction_surj, -⟩ := e.closure k K φ pred_trace hfd
  set B : Subring K := (integralClosure (Algebra.adjoin k {φ}) K).toSubring with b_def
  have : IsDedekindDomain B := h_valuation_elem
  have h_field_membership_5 : ∀ f ∈ B, field_membership_via_valuation_subring j f := by
    intro f hf P hk hP
    have aeval_commutes_phi : φ ∈ P := phi_exists P hk hP
    have hsub : ∀ r ∈ Algebra.adjoin k {φ}, r ∈ P := by
      intro r hr
      refine Algebra.adjoin_induction (fun z hz => ?_) (fun c => hk c)
        (fun _ _ _ _ h1 h2 => P.add_mem _ _ h1 h2) (fun _ _ _ _ h1 h2 => P.mul_mem _ _ h1 h2) hr
      rw [Set.mem_singleton_iff.mp hz]
      exact aeval_commutes_phi
    obtain ⟨q, hqm, h_approx_4⟩ := (hf : IsIntegral (Algebra.adjoin k {φ}) f)
    let ι := (algebraMap (Algebra.adjoin k {φ}) K).codRestrict P.toSubring fun r => hsub r.1 r.2
    have hcomp : (algebraMap P K).comp ι = algebraMap (Algebra.adjoin k {φ}) K :=
      RingHom.ext fun _ => rfl
    have hint : IsIntegral P f :=
      ⟨q.map ι, hqm.map ι, by rw [Polynomial.eval₂_map, hcomp]; exact h_approx_4⟩
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hw]
    exact w.2
  have hBA : ∀ f ∈ B, j f ∈ valuation_adjoin_subalgebra j := fun f hf =>
    ((e.main_hypotheses_bundle k K g j hgen ht).1 (j f)).2 ⟨f, h_field_membership_5 f hf, rfl⟩
  have hk : ∀ c : k, algebraMap k K c ∈ B := fun c =>
    (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k {φ})
      (algebraMap (Algebra.adjoin k {φ}) K (algebraMap k _ c)))
  have hfr : ∀ f : K, ∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B := by
    intro f
    obtain ⟨c, hc, hc0, hcf⟩ := fraction_surj f
    exact ⟨c, (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k {φ})
      (algebraMap (Algebra.adjoin k {φ}) K ⟨c, hc⟩)), hc0, hcf⟩
  set A := valuation_adjoin_subalgebra j
  set S := Submodule.span A
    (Set.range fun a : Fin 1 → A => ∏ i, LaurentSeries.derivative k (a i).1) with hS
  set η := j (aeval x p / y) with hη
  let I : Ideal B :=
    { carrier := {c | j c * η ∈ S}
      add_mem' := fun {c d} hc hd => by
        simp only [Set.mem_ofPred_eq, Subring.coe_add, map_add, add_mul] at hc hd ⊢
        exact S.add_mem hc hd
      zero_mem' := by simp
      smul_mem' := fun c d hd => by
        show j ((c * d : B) : K) * η ∈ S
        rw [Subring.coe_mul, map_mul, mul_assoc]
        exact S.smul_mem (⟨j c, hBA c c.2⟩ : A) hd }
  suffices h1 : (1 : B) ∈ I by
    have h_coeff_eq_15 : j ((1 : B) : K) * η ∈ S := h1
    simpa using h_coeff_eq_15
  by_contra h1
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal ((Ideal.ne_top_iff_one I).mpr h1)
  obtain ⟨O, h_subset_13, psi_maps_into_b⟩ := dedekind_domain_valuation_subring_existence B hfr m
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (c : k) (w : k⸨X⸩), algebraMap k k⸨X⸩ c * w = c • w := by
    intro c w
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul]
  let _ : Module K k⸨X⸩ := Module.compHom k⸨X⸩ j.toRingHom
  have : IsScalarTower k K k⸨X⸩ := ⟨fun c f z => by
    show j (c • f) * z = c • (j f * z)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc, aeval_homogeneous_scaling_span_integrality_transcendence]⟩
  let D : Derivation k K k⸨X⸩ := Derivation.mk' (norm_quotient_bound.toLinearMap.comp j.toLinearMap)
    fun f h => by
      show norm_quotient_bound (j (f * h)) = j f * norm_quotient_bound (j h) + j h * norm_quotient_bound (j f)
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hD : ∀ f, D f = LaurentSeries.derivative k (j f) := fun f => by rw [← hD0]; rfl
  have h_forall_b_y : ∀ H : k[X], H.Separable → kernel_vanishing_condition (1 : k) H := by
    intro H hH
    obtain ⟨u, v, huv⟩ := hH
    exact Ideal.mem_span_pair.mpr ⟨u, v, by rw [huv, map_one]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply h_extra_46.2.2.2
    rw [← h_extra_46.2.2.1, map_zero, HahnSeries.coeff_zero]
  obtain ⟨α, hα, β, hβ, u, hu, v, frame_derivative_formula, -, -, heq⟩ := res k K k⸨X⸩ D O g G p 1 x y
    (fun c => h_subset_13 (hk c)) hG.2.2.1.le hp (h_forall_b_y G hG.2.1) (h_forall_b_y _ (rev k K g G hG).1) hy0 hH.2.1
  have heq' : η = j α * LaurentSeries.derivative k (j u) +
      j β * LaurentSeries.derivative k (j v) := by
    have h2 : j (algebraMap k K 1 * aeval x p / y) * D x = j α * D u + j β * D v := heq
    rw [hD, hD, hD, h_extra_46.1, laurent_derivative_of_linear_plus_single norm_quotient_bound hD0, map_one, one_mul, mul_one] at h2
    exact h2
  obtain ⟨property_B_monotone_in_R, hsa, card_le_g_pow⟩ := psi_maps_into_b α hα
  obtain ⟨eval_sum_poly, quadratic_form_bound_by_rank, h_card_le_iterate_2⟩ := psi_maps_into_b β hβ
  obtain ⟨value_group_s, transcendence_basis_implies_intermediate_field_generation, huB⟩ := psi_maps_into_b u hu
  obtain ⟨product_cardinality_term, integrality_under_hasse_derivative_property, h_mu_prop_2⟩ := psi_maps_into_b v frame_derivative_formula
  have hc : property_B_monotone_in_R * eval_sum_poly * value_group_s ^ 2 * product_cardinality_term ^ 2 ∈ m.primeCompl :=
    mul_mem (mul_mem (mul_mem hsa quadratic_form_bound_by_rank) (pow_mem transcendence_basis_implies_intermediate_field_generation 2)) (pow_mem integrality_under_hasse_derivative_property 2)
  apply hc
  apply hIm
  show j ((property_B_monotone_in_R * eval_sum_poly * value_group_s ^ 2 * product_cardinality_term ^ 2 : B) : K) * η ∈ S
  have h_dual_deriv_3 : LaurentSeries.derivative k (j u * j value_group_s) =
      j u * LaurentSeries.derivative k (j value_group_s) + j value_group_s * LaurentSeries.derivative k (j u) := by
    rw [← hD0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD0, hD0]
  have h_etale_chart_2 : LaurentSeries.derivative k (j v * j product_cardinality_term) =
      j v * LaurentSeries.derivative k (j product_cardinality_term) + j product_cardinality_term * LaurentSeries.derivative k (j v) := by
    rw [← hD0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD0, hD0]
  have key : j ((property_B_monotone_in_R * eval_sum_poly * value_group_s ^ 2 * product_cardinality_term ^ 2 : B) : K) * η =
      j eval_sum_poly * j product_cardinality_term ^ 2 * j (α * property_B_monotone_in_R) * j value_group_s * LaurentSeries.derivative k (j (u * value_group_s)) -
        j eval_sum_poly * j product_cardinality_term ^ 2 * j (α * property_B_monotone_in_R) * j (u * value_group_s) * LaurentSeries.derivative k (j value_group_s) +
      (j property_B_monotone_in_R * j value_group_s ^ 2 * j (β * eval_sum_poly) * j product_cardinality_term * LaurentSeries.derivative k (j (v * product_cardinality_term)) -
        j property_B_monotone_in_R * j value_group_s ^ 2 * j (β * eval_sum_poly) * j (v * product_cardinality_term) * LaurentSeries.derivative k (j product_cardinality_term)) := by
    rw [heq']
    simp only [Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, h_dual_deriv_3, h_etale_chart_2]
    ring
  rw [key]
  refine S.add_mem (S.sub_mem ?_ ?_) (S.sub_mem ?_ ?_) <;> apply derivative_product_in_span_mordell_heights_and_laurent_derivatives <;>
    repeat (first | apply Subalgebra.mul_mem | apply pow_mem)
  all_goals first | exact hBA _ (SetLike.coe_mem _) | exact hBA _ ‹_› |
    exact pow_mem (hBA _ (SetLike.coe_mem _)) 2

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
