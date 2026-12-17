import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace discrete_condition_main

open Polynomial

variable {L E : Type} [Field L] [Field E] [Algebra L E]

theorem aeval_fin_bot_in_adjoin (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) {s : E}
    (hs : s ∈ D) (f : L[X]) : aeval s f ∈ D := by
  induction f using Polynomial.induction_on with
  | C a => simpa using hL a
  | add p q hp hq => simpa using D.add_mem _ _ hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact D.mul_mem _ _ h hs

theorem valuation_bound_from_transcendental_valuation_tensor_membership [CharZero L] (s : E) (hs : Transcendental L s)
    (hE : ∀ x : E, ∃ r q : L[X], x = aeval s r / aeval s q)
    (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) (h_pow : s ∈ D)
    (hT : D.valuation (s ^ 6 - 1) < 1) : is_uniformizer_height_valuation_transfer D (s ^ 6 - 1) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ f : L[X], f ≠ 0 → aeval s f ≠ 0 := fun f hf h0 => hs ⟨f, hf, h0⟩
  have hle : ∀ f : L[X], D.valuation (aeval s f) ≤ 1 :=
    fun f => (D.valuation_le_one_iff _).2 (aeval_fin_bot_in_adjoin D hL h_pow f)
  set T : L[X] := X ^ 6 - C 1 with ht_def
  have hTs : aeval s T = s ^ 6 - 1 := by simp [ht_def]
  have valuation_subring_integral_2 : T ≠ 0 := fun h => homogeneous_form_eval_diophantine_approximation_main_2 _ (X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1)
    (by rw [← ht_def, h, map_zero])
  rw [← hTs] at hT ⊢
  obtain ⟨P, hirr, wronskian_vanishing_membership, hP⟩ : ∃ P : L[X], Irreducible P ∧ P ∣ T ∧ D.valuation (aeval s P) < 1 := by
    refine WfDvdMonoid.induction_on_irreducible (motive := fun a : L[X] => a ≠ 0 →
      D.valuation (aeval s a) < 1 → ∃ P : L[X], Irreducible P ∧ P ∣ a ∧
        D.valuation (aeval s P) < 1) T (fun h => absurd rfl h) ?_ ?_ valuation_subring_integral_2 hT
    · intro u hu _ hlt
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h1 : D.valuation (aeval s u) * D.valuation (aeval s w) = 1 := by
        rw [← map_mul, ← map_mul, hw, map_one, map_one]
      exfalso
      have := mul_le_of_le_one_right (zero_le (a := D.valuation (aeval s u))) (hle w)
      rw [h1] at this
      exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)
    · intro a i ha hi ih _ hlt
      by_cases hiv : D.valuation (aeval s i) < 1
      · exact ⟨i, hi, dvd_mul_right i a, hiv⟩
      · have h1 : D.valuation (aeval s i) = 1 := le_antisymm (hle i) (not_lt.1 hiv)
        rw [map_mul, map_mul, h1, one_mul] at hlt
        obtain ⟨P, hP1, hP2, h_theta⟩ := ih ha hlt
        exact ⟨P, hP1, dvd_mul_of_dvd_right hP2 i, h_theta⟩
  have gauss_valuation_on_polynomials : ∀ f : L[X], D.valuation (aeval s f) < 1 → P ∣ f := by
    intro f hf
    by_contra hnd
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
    have h1 : D.valuation (aeval s (a * P + b * f)) < 1 := by
      rw [map_add]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle a)) hP
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle b)) hf
    rw [hab, map_one, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨Q, hQ⟩ := wronskian_vanishing_membership
  have hsq : Squarefree T :=
    (separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
  have h_q_exists_8 : D.valuation (aeval s Q) = 1 := by
    refine le_antisymm (hle Q) (not_lt.1 fun hlt => hirr.not_isUnit (hsq P ?_))
    obtain ⟨R, hR⟩ := gauss_valuation_on_polynomials Q hlt
    exact ⟨R, by rw [hQ, hR, mul_assoc]⟩
  set γ := D.valuation (aeval s P) with hγ
  have valuation_eq_3 : D.valuation (aeval s T) = γ := by rw [hQ, map_mul, map_mul, h_q_exists_8, mul_one]
  have h_diag_bound : 0 < γ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (homogeneous_form_eval_diophantine_approximation_main_2 P hirr.ne_zero))
  have hfac : ∀ f : L[X], f ≠ 0 → ∃ k : ℕ, D.valuation (aeval s f) = γ ^ k := by
    intro f hf
    obtain ⟨k, f', hnd, rfl⟩ := WfDvdMonoid.max_power_factor hf hirr
    refine ⟨k, ?_⟩
    have h1 : D.valuation (aeval s f') = 1 :=
      le_antisymm (hle f') (not_lt.1 fun hlt => hnd (gauss_valuation_on_polynomials f' hlt))
    rw [map_mul, map_mul, h1, mul_one, map_pow, map_pow]
  refine ⟨homogeneous_form_eval_diophantine_approximation_main_2 T valuation_subring_integral_2, fun x => ⟨fun hx => ?_, fun hx => lt_of_le_of_lt hx hT⟩⟩
  rw [valuation_eq_3]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    exact zero_le
  obtain ⟨r, q, hrq⟩ := hE x
  have hq : q ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, div_zero])
  have hr : r ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, zero_div])
  have hmul : x * aeval s q = aeval s r := by rw [hrq, div_mul_cancel₀ _ (homogeneous_form_eval_diophantine_approximation_main_2 q hq)]
  obtain ⟨add_params, h_ker_finrank_eq⟩ := hfac r hr
  obtain ⟨real_inner_product_compatibility, nat_degree_le_k⟩ := hfac q hq
  have complex_sign_to_zmod2 : D.valuation x * γ ^ real_inner_product_compatibility = γ ^ add_params := by rw [← nat_degree_le_k, ← h_ker_finrank_eq, ← map_mul, hmul]
  have h_gamma_bound_6 : γ < 1 := hP
  have hpos : 0 < γ ^ real_inner_product_compatibility := pow_pos h_diag_bound real_inner_product_compatibility
  have hk : real_inner_product_compatibility + 1 ≤ add_params := by
    by_contra hlt
    have h1 : γ ^ real_inner_product_compatibility ≤ γ ^ add_params :=
      (pow_le_pow_iff_right_of_lt_one₀ h_diag_bound h_gamma_bound_6).2 (by omega)
    have h2 : γ ^ add_params < 1 * γ ^ real_inner_product_compatibility := by
      rw [← complex_sign_to_zmod2]
      exact (mul_lt_mul_iff_left₀ hpos).2 hx
    rw [one_mul] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  have h3 : γ ^ add_params ≤ γ ^ (real_inner_product_compatibility + 1) := (pow_le_pow_iff_right_of_lt_one₀ h_diag_bound h_gamma_bound_6).2 hk
  rw [← complex_sign_to_zmod2, pow_succ, mul_comm (γ ^ real_inner_product_compatibility) γ] at h3
  exact (mul_le_mul_iff_left₀ hpos).1 h3


theorem special_subalgebra {D : ValuationSubring E} {c z : E} (hc : c ∈ D) (hz : z ∈ D) :
    is_expressible_over_set L 1 2 (D : Set E)
      (c • (PiTensorProduct.tprod E fun _ : Fin 2 => kaehler_differential_wedge L 1 ![z] : tensor_exterior_power L E 1 2)) :=
  ⟨1, fun _ => c, fun _ _ => ![z], fun _ => hc, fun _ _ j => by fin_cases j; exact hz, by simp⟩

theorem poly_bound_coeff_zero {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ ^ 2 * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp

theorem scaled_inverse_sixth_power_identity {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    t * (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp


variable (L) in
def submodule_2 (s : E) : tensor_exterior_power L E 1 2 := PiTensorProduct.tprod E fun _ : Fin 2 => kaehler_differential_wedge L 1 ![s]

def coeff (s : E) : Fin 2 → E := ![(s ^ 6 - 1)⁻¹, s * (s ^ 6 - 1)⁻¹]

theorem scaled_coeff_tprod_valuation_membership {D : ValuationSubring E} {s : E} (hs : s ∈ D) (valuation_subring_integral_2 : s ^ 6 - 1 ≠ 0)
    (i : Fin 2) : is_expressible_over_set L 1 2 (D : Set E) ((s ^ 6 - 1) ^ 1 • (coeff s i • submodule_2 L s)) := by
  have hmem : (s ^ 6 - 1) ^ 1 * coeff s i ∈ D := by
    fin_cases i
    · simp [coeff, mul_inv_cancel₀ valuation_subring_integral_2]
    · have : (s ^ 6 - 1) * (s * (s ^ 6 - 1)⁻¹) = s := by field_simp
      simpa [coeff, this] using hs
  rw [smul_smul]
  exact special_subalgebra hmem hs

theorem unit_power_coeff_tprod_valuation_membership {D : ValuationSubring E} {s π : E} (hs : s ∈ D) (t_inv_span_singleton : (s ^ 6 - 1)⁻¹ ∈ D)
    (i : Fin 2) : is_expressible_over_set L 1 2 (D : Set E) (π ^ 0 • (coeff s i • submodule_2 L s)) := by
  have hmem : π ^ 0 * coeff s i ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · simpa [coeff] using t_inv_span_singleton
    · simpa [coeff] using mul_mem hs t_inv_span_singleton
  rw [smul_smul]
  exact special_subalgebra hmem hs

theorem tprod_inverse_scaling (s : E) : submodule_2 L s = s ^ 4 • submodule_2 L s⁻¹ := by
  have hd : KaehlerDifferential.D L E s = (-s ^ 2) • KaehlerDifferential.D L E s⁻¹ := by
    have := Derivation.leibniz_inv (KaehlerDifferential.D L E) s⁻¹
    simpa only [inv_inv] using this
  have fin_n_property : kaehler_differential_wedge L 1 ![s] = (-s ^ 2) • kaehler_differential_wedge L 1 ![s⁻¹] := by
    have hf : (fun i : Fin 1 => KaehlerDifferential.D L E (![s] i)) =
        fun i => (fun _ => -s ^ 2) i • KaehlerDifferential.D L E (![s⁻¹] i) := by
      funext i
      fin_cases i
      exact hd
    unfold kaehler_differential_wedge
    rw [hf, AlternatingMap.map_smul_univ]
    simp
  unfold submodule_2
  rw [fin_n_property, MultilinearMap.map_smul_univ (PiTensorProduct.tprod E) (fun _ => -s ^ 2)
    (fun _ : Fin 2 => kaehler_differential_wedge L 1 ![s⁻¹])]
  congr 1
  simp
  ring

theorem inverse_valuation_coeff_tprod_valuation_membership {D : ValuationSubring E} {s π : E} (hs0 : s ≠ 0) (valuation_subring_integral_2 : s ^ 6 - 1 ≠ 0)
    (hs : s⁻¹ ∈ D) (hs1 : D.valuation s⁻¹ < 1) (i : Fin 2) :
    is_expressible_over_set L 1 2 (D : Set E) (π ^ 0 • (coeff s i • submodule_2 L s)) := by
  have h1s : (1 - s⁻¹ ^ 6)⁻¹ ∈ D := by
    refine (D.valuation_le_one_iff _).1 ?_
    rw [map_inv₀, Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le hs1 (by norm_num)), inv_one]
  have hmem : π ^ 0 * coeff s i * s ^ 4 ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · have h := poly_bound_coeff_zero hs0 valuation_subring_integral_2
      simp only [coeff, Fin.zero_eta, Matrix.cons_val_zero] at h ⊢
      rw [h]
      exact mul_mem (pow_mem hs 2) h1s
    · have h := scaled_inverse_sixth_power_identity hs0 valuation_subring_integral_2
      simp only [coeff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
      rw [h]
      exact mul_mem hs h1s
  rw [tprod_inverse_scaling, smul_smul, smul_smul]
  exact special_subalgebra hmem hs

theorem prime_at_least_two {K : Type} [Field K] [Algebra L K] (h_extra_83 : dvr_residue_field_finite) {t : K}
    (hyp : ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) →
      O.valuation (t ^ 6 - 1) < 1 →
        ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2)
    {F : IntermediateField L K} (X : auxiliary_polynomial_system_height_bound_transcendence L K) (D : ValuationSubring F) {t' : F}
    (h_algebra_map_eq_4 : algebraMap F K t' = t) (hU : is_uniformizer_height_valuation_transfer D (t' ^ 6 - 1)) :
    2 ≤ valuation_invariant_height_valuation_transfer X 1 F D := by
  refine le_iInf fun O => le_iInf fun e => le_iInf fun reduced_norm_bound => ?_
  obtain ⟨hO, hcomap, π', u, hπ', hu, he⟩ := reduced_norm_bound
  have effective_transfer_hyp := (h_extra_83 L K X O hO).1
  have hT := hU.uniformizer_valuation_lt_one
  have h_mem_filter : D.valuation (t' ^ 6 - 1) = D.valuation u := hU.eq hu
  rw [← hcomap] at h_mem_filter hT
  have hTK : algebraMap F K (t' ^ 6 - 1) = t ^ 6 - 1 := by
    rw [map_sub, map_pow, map_one, h_algebra_map_eq_4]
  have h1 := (comap_valuation_order_comparison_height_valuation_transfer (algebraMap F K) O _ _).1 h_mem_filter.le
  have h2 := (comap_valuation_order_comparison_height_valuation_transfer (algebraMap F K) O _ _).1 h_mem_filter.ge
  rw [hTK] at h1 h2
  have image_subset_2 : O.valuation (t ^ 6 - 1) < 1 := by
    have := (comap_valuation_lt_one_iff_height_valuation_transfer (algebraMap F K) O _).1 hT
    rwa [hTK] at this
  obtain ⟨ξ, hξ, h_mem_t_2⟩ := hyp O effective_transfer_hyp image_subset_2
  have valuation_le_pi : O.valuation ξ ≤ O.valuation π' := (hπ'.2 ξ).1 hξ
  have hpos : 0 < O.valuation π' := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ'.1)
  have complex_sign_to_zmod2 : O.valuation (u : K) = O.valuation (t ^ 6 - 1) := le_antisymm h2 h1
  have hle : O.valuation π' ^ e ≤ O.valuation π' ^ 2 := by
    rw [← he, complex_sign_to_zmod2]
    exact h_mem_t_2.trans (pow_le_pow_left₀ zero_le valuation_le_pi 2)
  have h2_applied : 2 ≤ e := (pow_le_pow_iff_right_of_lt_one₀ hpos hπ'.uniformizer_valuation_lt_one).1 hle
  simp only [Pi.one_apply, mul_one]
  exact_mod_cast h2_applied

end discrete_condition_main

theorem discrete_condition_main : discrete_condition := by
  intro h_theta_diff h_extra_83 L K _ _ _ _ t ht hyp
  set E := IntermediateField.adjoin L {t} with h_e_def_2
  obtain ⟨t', h_norm_sq_nonneg⟩ : ∃ t' : E, (t' : K) = t :=
    ⟨⟨t, IntermediateField.mem_adjoin_simple_self L t⟩, rfl⟩
  have h_algebra_map_eq_4 : algebraMap E K t' = t := h_norm_sq_nonneg
  have ht' : Transcendental L t' := by
    rw [← h_algebra_map_eq_4] at ht
    exact (transcendental_algebraMap_iff (algebraMap E K).injective).1 ht
  have height_of_finite_family_nonneg : t' ≠ 0 := ht'.ne_zero
  have valuation_subring_integral_2 : t' ^ 6 - 1 ≠ 0 := fun h => ht' ⟨Polynomial.X ^ 6 - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1, by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one]; exact h⟩
  have hE : ∀ x : E, ∃ r q : Polynomial L,
      x = Polynomial.aeval t' r / Polynomial.aeval t' q := by
    intro x
    obtain ⟨r, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff L (x : K)).1 x.2
    refine ⟨r, q, (algebraMap E K).injective ?_⟩
    rw [map_div₀, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, h_algebra_map_eq_4]
    exact h
  have hind : AlgebraicIndependent L ![t'] := algebraicIndependent_unique_type_iff.2 ht'
  have h_aeval_zero_24 : ∀ (S : Subalgebra L E), t' ∈ S → ∀ f : Polynomial L, Polynomial.aeval t' f ∈ S :=
    fun S hS f => Algebra.adjoin_le (Set.singleton_subset_iff.2 hS)
      (Polynomial.aeval_mem_adjoin_singleton L t')
  have htop : IntermediateField.adjoin L (Set.range ![(1 : E), t']) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨r, q, rfl⟩ := hE y
    have hmem : t' ∈ IntermediateField.adjoin L (Set.range ![(1 : E), t']) :=
      IntermediateField.subset_adjoin L _ ⟨1, rfl⟩
    exact div_mem (h_aeval_zero_24 _ hmem r) (h_aeval_zero_24 _ hmem q)
  have pred_trace : IsTranscendenceBasis L ![t'] := by
    refine (AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hind).2 ⟨fun y => ?_⟩
    obtain ⟨r, q, rfl⟩ := hE y
    have h : ∀ f : Polynomial L,
        IsAlgebraic (Algebra.adjoin L (Set.range ![t'])) (Polynomial.aeval t' f) := fun f =>
      isAlgebraic_algebraMap (⟨_, h_aeval_zero_24 _ (show t' ∈ Algebra.adjoin L (Set.range ![t']) from
        Algebra.subset_adjoin ⟨0, rfl⟩) f⟩ :
        Algebra.adjoin L (Set.range ![t']))
    rw [div_eq_mul_inv]
    exact (h r).mul (h q).inv
  obtain ⟨h1, -, h3⟩ := h_theta_diff L E 1
  obtain ⟨valuation_finsupp_type, h_etale_chart_2⟩ := h1 ![t'] hind
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h3 2 valuation_finsupp_type
  have ev_submodule_eq_one : ev (discrete_condition_main.submodule_2 L t') = 1 := by
    have h := homogeneous_form_eval_diophantine_approximation_main_2 fun _ => ![t']
    refine h.trans ?_
    have hD0 : valuation_finsupp_type 0 t' = 1 := by simpa using h_etale_chart_2 0 0
    simp [reindexed_matrix_det, hD0]
  refine ⟨⟨⟨1, ![1, t'], rfl, by intro b; fin_cases b <;> simp [height_of_finite_family_nonneg], htop⟩⟩, 1, one_pos,
    ⟨![t'], pred_trace⟩, fun X Y _ _ _ =>
      ⟨2, fun i => discrete_condition_main.coeff t' i • discrete_condition_main.submodule_2 L t',
      ⟨?_, ![t'], hind, ?_⟩, ?_⟩⟩
  · intro h
    have := congrArg ev h
    rw [map_smul, ev_submodule_eq_one, map_zero, smul_eq_mul, mul_one] at this
    exact inv_ne_zero valuation_subring_integral_2 (by simpa [discrete_condition_main.coeff] using this)
  · intro i
    have hc1 : discrete_condition_main.coeff t' (Fin.succ 0) = ![t'] 0 * discrete_condition_main.coeff t' 0 := by
      simp [discrete_condition_main.coeff]
    rw [Fin.fin_one_eq_zero i]
    beta_reduce
    rw [smul_smul, hc1]
  intro i D hD
  beta_reduce
  obtain ⟨log_ratio_nonneg, π, hπ⟩ := h_extra_83 L E Y D hD
  have hμ1 : 1 ≤ valuation_invariant_height_valuation_transfer X 1 E D := valuation_measure_lower_bound (fun _ => le_rfl) E D
  have valuation_height_bound : ((0 : ℕ) : ENNReal) + ((2 : ℕ) : ENNReal) / valuation_invariant_height_valuation_transfer X 1 E D ≤
      ((2 : ℕ) : ENNReal) := by
    have : (2 : ENNReal) / valuation_invariant_height_valuation_transfer X 1 E D ≤ 2 :=
      ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hμ1)
    simpa using this
  by_cases h_theta_zero : t' ∈ D
  · have h_primes_iff : t' ^ 6 - 1 ∈ D := sub_mem (pow_mem h_theta_zero 6) (one_mem D)
    by_cases hT : D.valuation (t' ^ 6 - 1) < 1
    · have hU := discrete_condition_main.valuation_bound_from_transcendental_valuation_tensor_membership t' ht' hE D log_ratio_nonneg h_theta_zero hT
      have d_pow_ineq := discrete_condition_main.prime_at_least_two h_extra_83 hyp X D h_algebra_map_eq_4 hU
      refine ⟨t' ^ 6 - 1, 1, hU, ?_, discrete_condition_main.scaled_coeff_tprod_valuation_membership h_theta_zero valuation_subring_integral_2 i⟩
      have : (2 : ENNReal) / valuation_invariant_height_valuation_transfer X 1 E D ≤ 1 :=
        ENNReal.div_le_of_le_mul (a := 2) (b := 1) (c := valuation_invariant_height_valuation_transfer X 1 E D)
          (by rw [one_mul]; exact d_pow_ineq)
      have h2 : (1 : ENNReal) + 2 / valuation_invariant_height_valuation_transfer X 1 E D ≤ 2 :=
        calc (1 : ENNReal) + 2 / valuation_invariant_height_valuation_transfer X 1 E D ≤ 1 + 1 := add_le_add le_rfl this
          _ = 2 := one_add_one_eq_two
      simpa using h2
    · have t_inv_span_singleton : (t' ^ 6 - 1)⁻¹ ∈ D := by
        refine (D.valuation_le_one_iff _).1 ?_
        rw [map_inv₀, le_antisymm ((D.valuation_le_one_iff _).2 h_primes_iff) (not_lt.1 hT), inv_one]
      exact ⟨π, 0, hπ.1, valuation_height_bound, discrete_condition_main.unit_power_coeff_tprod_valuation_membership h_theta_zero t_inv_span_singleton i⟩
  · have hs : t'⁻¹ ∈ D := (D.mem_or_inv_mem t').resolve_left h_theta_zero
    have hs1 : D.valuation t'⁻¹ < 1 :=
      (Valuation.one_lt_val_iff _ height_of_finite_family_nonneg).1 (not_le.1 fun h => h_theta_zero ((D.valuation_le_one_iff _).1 h))
    exact ⟨π, 0, hπ.1, valuation_height_bound, discrete_condition_main.inverse_valuation_coeff_tprod_valuation_membership height_of_finite_family_nonneg valuation_subring_integral_2 hs hs1 i⟩

end bounded_height_framework.height_valuation_transfer
