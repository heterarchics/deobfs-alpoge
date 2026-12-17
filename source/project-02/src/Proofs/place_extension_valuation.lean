import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField adelic_structure

section valuation_transfer_main
variable {E E₁ : Type} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra E E₁]

private theorem place_extension_exists_cone_fundamental_theory (v : FinitePlace E) :
    ∃ v₁ : FinitePlace E₁, v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 E) (𝓞 E₁)) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨P, hP, surj_witness⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E₁)
    v.maximalIdeal.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have kernel_nonzero : P ≠ ⊥ := by
    rintro rfl
    apply v.maximalIdeal.ne_bot
    rw [← surj_witness]
    exact Ideal.comap_bot_of_injective _ hinj
  refine ⟨FinitePlace.mk ⟨P, hP, kernel_nonzero⟩, ?_⟩
  rw [FinitePlace.maximalIdeal_mk]
  exact surj_witness

private theorem place_avoidance_preserved {F : Type} [Field F] [NumberField F] [Algebra F E] [Algebra F E₁]
    [IsScalarTower F E E₁] (S : Set (FinitePlace F)) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) (frame_derivative_formula : v ∉ gen_set_at_j E S) :
    v₁ ∉ gen_set_at_j E₁ S := by
  rintro ⟨w, hw, hw'⟩
  exact frame_derivative_formula ⟨w, hw, by rw [← h, Ideal.under_under]; exact hw'⟩

private theorem place_value_power_relation (hR : iterative_approximation_estimates) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) :
    ∃ k : ℕ, 0 < k ∧ ∀ y : E, v₁ (algebraMap E E₁ y) = v y ^ k := by
  obtain ⟨w, k, hk, ⟨w', hw', hw⟩, house_pow_le_pow_house⟩ := (hR E₁ v₁).2 E
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  obtain rfl : w' = v :=
    (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hw.symm.trans h))
  exact ⟨k, hk, house_pow_le_pow_house⟩
end valuation_transfer_main

section Integers
variable {L : Type} [Field L] [NumberField L]

private def valuation_subring_of_place (v : FinitePlace L) : ValuationSubring L where
  carrier := {y | v y ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le v a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' y := by
    by_cases h : v y ≤ 1
    · exact Or.inl h
    · right
      show v y⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

private theorem valuation_subring_membership_cone_fundamental_theory (v : FinitePlace L) (y : L) : y ∈ valuation_subring_of_place v ↔ v y ≤ 1 := Iff.rfl

private theorem valuation_unit_characterization_cone_fundamental_theory (v : FinitePlace L) (y : L) :
    (valuation_subring_of_place v).valuation y = 1 ↔ v y = 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hO : ∀ t, (valuation_subring_of_place v).valuation t ≤ 1 ↔ v t ≤ 1 := fun t =>
    ((valuation_subring_of_place v).valuation_le_one_iff t).trans (valuation_subring_membership_cone_fundamental_theory v t)
  constructor
  · intro h
    have h1 : v y ≤ 1 := (hO y).1 h.le
    have h2 : v y⁻¹ ≤ 1 := (hO y⁻¹).1 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    have hmul : v y * v y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]
    calc (1 : ℝ) = v y * v y⁻¹ := hmul.symm
      _ ≤ v y * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = v y := mul_one _
  · intro h
    have h1 := (hO y).2 h.le
    have h2 := (hO y⁻¹).2 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    calc (1 : _) = (valuation_subring_of_place v).valuation y * (valuation_subring_of_place v).valuation y⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      _ ≤ (valuation_subring_of_place v).valuation y * 1 := by gcongr
      _ = _ := mul_one _
end Integers

theorem cone_property_1_cone_fundamental_theory_3 : cone_property_1_cone_fundamental_theory_2 := by
  intro _ h_left_kernel_4 h_prop_5 h_boolean_weight_2 Q F E _ _ _ _ _ x x' S hL hM hG v frame_derivative_formula hW
  obtain ⟨h_witt_cond, h_second_component_2, E₁, _, _, _, _, _, _, ν, hν, hx⟩ := hM
  obtain ⟨v₁, hv₁⟩ := place_extension_exists_cone_fundamental_theory (E₁ := E₁) v
  obtain ⟨k, hk, house_pow_le_pow_house⟩ := place_value_power_relation h_prop_5 v v₁ hv₁
  have h_avoidance := place_avoidance_preserved S v v₁ hv₁ frame_derivative_formula
  set ρ := algebraMap E E₁ with hρ
  have v_one_on_w : v₁ (Q.W : E₁) = 1 := by rw [← map_natCast ρ, house_pow_le_pow_house, hW, one_pow]
  obtain ⟨-, -, hS⟩ := h_left_kernel_4 Q E E₁ ρ x' ν hL h_witt_cond hν
  obtain ⟨hsplit, -, -⟩ := hS h_second_component_2
  have scale_step_eq : algebraMap F E₁ ∘ x = Q.loc_scale ν (ρ ∘ x') := hx
  rw [← scale_step_eq] at hsplit
  obtain ⟨μ, hμ, z₁, hz₁, hint, hδ, h_c_prime_3⟩ := hG E₁ hsplit v₁ h_avoidance v_one_on_w
  set μ' := algebraMap F E₁ μ * ν with h_mu_def
  have hμ' : μ' ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hμ) hν
  have homogeneous_scaling_identity : algebraMap F E₁ ∘ Q.loc_scale μ x = Q.loc_scale μ' (ρ ∘ x') := by
    funext q
    have hq := congrFun scale_step_eq q
    simp only [Function.comp_apply, System.loc_scale] at hq ⊢
    rw [map_mul, map_zpow₀, hq, h_mu_def, mul_zpow, mul_assoc]
  rw [homogeneous_scaling_identity] at hz₁
  obtain ⟨h_extra_29, -, hS₁⟩ := h_left_kernel_4 Q E E₁ ρ x' μ' hL h_witt_cond hμ'
  obtain ⟨-, h_bound_97, -⟩ := hS₁ h_second_component_2
  rw [h_bound_97] at hz₁
  obtain ⟨z, hz, rfl⟩ := hz₁
  set O := valuation_subring_of_place v₁
  have complex_sign_to_zmod2 : ∀ y, O.valuation y = 1 ↔ v₁ y = 1 := valuation_unit_characterization_cone_fundamental_theory v₁
  obtain ⟨⟨p, hpd, hp1⟩, hunit⟩ := hL.unit E₁ _ O h_extra_29 ((complex_sign_to_zmod2 _).2 v_one_on_w) _
    (by rw [h_bound_97]; exact ⟨z, hz, rfl⟩)
    (fun q => (valuation_subring_membership_cone_fundamental_theory v₁ _).2 (hint q)) (by obtain ⟨l, hl⟩ := hδ; exact ⟨l, (complex_sign_to_zmod2 _).2 hl⟩)
  rw [complex_sign_to_zmod2] at hp1
  simp only at hp1 hint h_c_prime_3 hunit
  have hwp : 0 < Q.wt p := hL.weights.2.2 p hpd
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Q.wt p = n := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hwp.le).symm⟩
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by rintro rfl; simp at hn; omega
  have v_none_eq_x : v₁ (n : E₁) = 1 := by
    have hdvd : (n : ℤ) ∣ (Q.W : ℤ) := hn ▸ hL.weights.2.1 p hwp.ne'
    obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.1 hdvd
    have hna : IsNonarchimedean (v₁ : E₁ → ℝ) := FinitePlace.add_le v₁
    have h1 : v₁ (n : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    have h2 : v₁ (m : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    rw [hm, Nat.cast_mul, map_mul] at v_one_on_w
    refine le_antisymm h1 ?_
    by_contra hle
    have hlt := lt_of_not_ge hle
    have : v₁ (n : E₁) * v₁ (m : E₁) < 1 := by
      calc v₁ (n : E₁) * v₁ (m : E₁) ≤ v₁ (n : E₁) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ < 1 := by rw [mul_one]; exact hlt
    linarith
  refine ⟨z, hz, p, hpd, fun h0 => ?_, fun a ha => ?_⟩
  · rw [System.loc_scale, Function.comp_apply, h0, map_zero, mul_zero, map_zero] at hp1
    exact zero_ne_one hp1
  set η := μ' * ρ a with eta_def_2
  have eta_pow_eq_scale : η ^ n = Q.loc_scale μ' (ρ ∘ z.2) p := by
    rw [System.loc_scale, Function.comp_apply, ← ha, hn, zpow_natCast, zpow_natCast, eta_def_2, mul_pow, map_pow]
  have eta_le_one_2 : v₁ η = 1 := by
    have h := hp1
    rw [← eta_pow_eq_scale, map_pow] at h
    exact (pow_eq_one_iff_of_nonneg (by positivity) quadratic_form_real_part_nonnegativity).1 h
  have h_cc_nonzero : η ≠ 0 := fun h => by simp [h] at eta_le_one_2
  have h_tsupport_subset_2 : ρ a ≠ 0 := by
    intro h; apply h_cc_nonzero; rw [eta_def_2, h, mul_zero]
  have hz' : ρ ∘ Q.loc_scale a⁻¹ z.2 = Q.loc_scale η⁻¹ (Q.loc_scale μ' (ρ ∘ z.2)) := by
    funext q
    simp only [Function.comp_apply, System.loc_scale, map_mul, map_zpow₀, map_inv₀]
    rw [eta_def_2, ← mul_assoc, ← mul_zpow]
    congr 2
    field_simp
  obtain ⟨l, hl⟩ := hunit η⁻¹ ((complex_sign_to_zmod2 _).2 (by rw [map_inv₀, eta_le_one_2, inv_one]))
  rw [complex_sign_to_zmod2] at hl
  have h_scale : ∀ q, v₁ (Q.loc_scale η⁻¹ (Q.loc_scale μ' (ρ ∘ z.2)) q) = v₁ (Q.loc_scale μ' (ρ ∘ z.2) q) := by
    intro q
    show v₁ (η⁻¹ ^ Q.wt q * Q.loc_scale μ' (ρ ∘ z.2) q) = _
    rw [map_mul, map_zpow₀, map_inv₀, eta_le_one_2, inv_one, one_zpow, one_mul]
  refine ⟨fun q => ?_, ⟨l, ?_⟩, ?_⟩
  · have h1 : v₁ (ρ (Q.loc_scale a⁻¹ z.2 q)) ≤ 1 := by
      rw [show ρ (Q.loc_scale a⁻¹ z.2 q) = (ρ ∘ Q.loc_scale a⁻¹ z.2) q from rfl, hz', h_scale]
      exact hint q
    rw [house_pow_le_pow_house] at h1
    exact (pow_le_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  · have h1 : v₁ (ρ (aeval (Q.loc_scale a⁻¹ z.2) (Q.δ z.1 l))) = 1 := by
      rw [hρ, ← MvPolynomial.aeval_algebraMap_apply, ← hρ, hz']
      exact hl
    rw [house_pow_le_pow_house] at h1
    exact (pow_eq_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  have hc : Q.loc_scale μ' (ρ ∘ z.2) p ∈ IntermediateField.adjoin F (Set.range (Q.loc_scale μ' (ρ ∘ z.2))) :=
    IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  have hT : place_factors_through_base F v₁ (insert η (Set.range (Q.loc_scale μ' (ρ ∘ z.2)))) := by
    refine h_boolean_weight_2 F E₁ v₁ _ η (Polynomial.X ^ n - Polynomial.C (Q.loc_scale μ' (ρ ∘ z.2) p)) h_c_prime_3
      (Polynomial.monic_X_pow_sub_C _ quadratic_form_real_part_nonnegativity) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) quadratic_form_real_part_nonnegativity
      · rw [sub_zero]
        exact ⟨one_mem _, by rw [map_one]⟩
      · rw [zero_sub]
        exact ⟨neg_mem hc, by rw [map_neg_eq_map, hp1]⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, by rw [map_zero]; exact zero_le_one⟩
    · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, eta_pow_eq_scale, sub_self]
    · rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, eta_le_one_2, one_pow,
        mul_one, v_none_eq_x]
  intro b hb
  have h_mem_adjoin_2 : η ∈ IntermediateField.adjoin F (insert η (Set.range (Q.loc_scale μ' (ρ ∘ z.2)))) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hμ0 : algebraMap F E₁ μ ≠ 0 := (map_ne_zero _).2 hμ
  have is_unit_preserved_under_ring_map : IsScalarTower.toAlgHom F E E₁ b ∈
      IntermediateField.adjoin F (insert η (Set.range (Q.loc_scale μ' (ρ ∘ z.2)))) := by
    have hb' : IsScalarTower.toAlgHom F E E₁ b ∈ (IntermediateField.adjoin F
        (Set.range (Fin.append (Q.loc_scale a⁻¹ x') (Q.loc_scale a⁻¹ z.2)))).map (IsScalarTower.toAlgHom F E E₁) :=
      ⟨b, hb, rfl⟩
    rw [IntermediateField.adjoin_map] at hb'
    refine (IntermediateField.adjoin_le_iff.2 ?_) hb'
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · rw [Fin.append_left]
      have hq := congrFun scale_step_eq q
      simp only [Function.comp_apply, System.loc_scale] at hq
      have h_x_in_q : IsScalarTower.toAlgHom F E E₁ (Q.loc_scale a⁻¹ x' q) =
          η⁻¹ ^ Q.wt q * algebraMap F E₁ (μ ^ Q.wt q * x q) := by
        rw [IsScalarTower.toAlgHom_apply, System.loc_scale, map_mul, map_mul, map_zpow₀, map_zpow₀, ← hρ, hq, map_inv₀,
          ← mul_assoc, ← mul_assoc, ← mul_zpow, ← mul_zpow]
        congr 2
        rw [eta_def_2, h_mu_def]
        field_simp
      rw [h_x_in_q]
      exact mul_mem (zpow_mem (inv_mem h_mem_adjoin_2) _) (IntermediateField.algebraMap_mem _ _)
    · rw [Fin.append_right]
      have h_scale_tower : IsScalarTower.toAlgHom F E E₁ (Q.loc_scale a⁻¹ z.2 q) = Q.loc_scale η⁻¹ (Q.loc_scale μ' (ρ ∘ z.2)) q := by
        rw [IsScalarTower.toAlgHom_apply, ← hρ]
        exact congrFun hz' q
      rw [h_scale_tower]
      show η⁻¹ ^ Q.wt q * Q.loc_scale μ' (ρ ∘ z.2) q ∈ _
      exact mul_mem (zpow_mem (inv_mem h_mem_adjoin_2) _)
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨q, rfl⟩))
  obtain ⟨c, hc⟩ := hT _ is_unit_preserved_under_ring_map
  refine ⟨c, ?_⟩
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply F E E₁, ← hρ, house_pow_le_pow_house, house_pow_le_pow_house] at hc
  exact (pow_left_inj₀ (by positivity) (by positivity) hk.ne').1 hc

end bounded_height_framework.height_bound_conjectures_2.Cone
