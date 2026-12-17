module
public import Proofs.adjoin_finite_dimensional
public import Proofs.algebraic_element_in_image
public import Proofs.dual_adjoin_finite_dim
public import Proofs.adjoin_evaluation_injectivity
public import Proofs.height_one_valuation_extension
public import Proofs.local_valuation_approx
public import Proofs.smooth_frame_criterion
public import Proofs.valuation_subring_characterization

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_finite_dimensional_adjoin
open NumberField IsDedekindDomain MvPolynomial
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem integral_element_exists_polynomial {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {u : Fin g → K}
    (hu : AlgebraicIndependent L u) {x : K} (hx : IsAlgebraic (IntermediateField.adjoin L (Set.range u)) x) :
    ∃ P : MvPolynomial (Fin g) L, P ≠ 0 ∧ IsIntegral (Algebra.adjoin L (Set.range u)) (aeval u P * x) := by
  have h : IsAlgebraic (Algebra.adjoin L (Set.range u)) x :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin L (Set.range u)) (IntermediateField.adjoin L (Set.range u))
      K).2 hx
  obtain ⟨y, hy, hint⟩ := h.exists_integral_multiple
  have hyr : (y : K) ∈ (MvPolynomial.aeval u : MvPolynomial (Fin g) L →ₐ[L] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact y.2
  obtain ⟨P, hP⟩ := hyr
  replace hP : aeval u P = (y : K) := hP
  refine ⟨P, fun h0 => hy (Subtype.ext ?_), ?_⟩
  · rw [← hP, h0, map_zero]
    rfl
  · rw [hP]
    exact hint

theorem valuation_of_aeval_equals_one {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {w : HeightOneSpectrum (𝓞 L)} {u : Fin g → K} {O : ValuationSubring K} (hu : AlgebraicIndependent L u)
    (hG : height_one_spectrum_integral_condition w u O) (h_extension_5 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1)
    (complex_sign_to_zmod2 : ∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) {P : MvPolynomial (Fin g) L}
    (hle : ∀ d, w.valuation L (P.coeff d) ≤ 1) {d₀ : Fin g →₀ ℕ} (hd₀ : w.valuation L (P.coeff d₀) = 1) :
    O.valuation (aeval u P) = 1 := by
  have padic_val_bound : O.valuation (aeval u P) ≤ 1 := (O.valuation_le_one_iff _).2 ((hG P).2 hle)
  refine le_antisymm padic_val_bound ?_
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hc⟩ := complex_sign_to_zmod2 (aeval u P)
  have kernel_nonzero : aeval u P ≠ 0 := by
    intro h0
    have hP0 : P = 0 := hu (by rw [h0, map_zero])
    rw [hP0] at hd₀
    simp at hd₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at hc
    exact kernel_nonzero hc
  have h_val_nonzero_2 : O.valuation (algebraMap L K c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 hc0
  have hQ : aeval u (C c⁻¹ * P) ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul (aeval u), aeval_C, map_mul O.valuation, hc, map_inv₀ (algebraMap L K),
      map_inv₀ O.valuation, inv_mul_cancel₀ h_val_nonzero_2]
  have h_deg := (hG _).1 hQ d₀
  rw [MvPolynomial.coeff_C_mul, map_mul, hd₀, mul_one] at h_deg
  have hinv : algebraMap L K c⁻¹ ∈ O := (h_extension_5 _).2 h_deg
  rw [← O.valuation_le_one_iff, map_inv₀ (algebraMap L K), map_inv₀ O.valuation, ← hc] at hinv
  have h_nonneg_5 : O.valuation (aeval u P) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact kernel_nonzero
  have h1 : (O.valuation (aeval u P))⁻¹ * O.valuation (aeval u P) ≤ 1 * O.valuation (aeval u P) :=
    mul_le_mul' hinv le_rfl
  rw [inv_mul_cancel₀ h_nonneg_5, one_mul] at h1
  exact absurd (h1.trans_lt hlt) (lt_irrefl 1)

theorem finite_dimensional_via_minic_polynomial {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {v : Fin g → K} {θ : K}
    {f : Polynomial (MvPolynomial (Fin g) L)} (hadj : IntermediateField.adjoin L (Set.range v ∪ {θ}) = ⊤)
    (h_nat_degree_bound_3 : f.Monic) (bounded_integral_power_and_root : f.eval₂ (MvPolynomial.aeval v).toRingHom θ = 0) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range v)) K := by
  set E := IntermediateField.adjoin L (Set.range v)
  let modular_function_lifted_from_index : Fin g → E := fun j => ⟨v j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hcomp : (algebraMap E K).comp (MvPolynomial.aeval (R := L) modular_function_lifted_from_index).toRingHom = (MvPolynomial.aeval (R := L) v).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [modular_function_lifted_from_index]
    · simp [modular_function_lifted_from_index]
  have hθ : IsIntegral E θ := by
    refine ⟨f.map (MvPolynomial.aeval (R := L) modular_function_lifted_from_index).toRingHom, h_nat_degree_bound_3.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact bounded_integral_power_and_root
  have htop : IntermediateField.adjoin E {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective L
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top]
    exact hadj
  have hfin : FiniteDimensional E (IntermediateField.adjoin E {θ}) := IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem aeval_commutes_with_algebra_map_dual_finite_dimensional_adjoin {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
    [Algebra K K'] {b : L →+* L'} (hb : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K)) {g : ℕ}
    (u : Fin g → K) (P : MvPolynomial (Fin g) L) :
    algebraMap K K' (aeval u P) = aeval (algebraMap K K' ∘ u) (P.map b) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map, hb]

theorem valuation_bound_from_exterior_power_coefficient {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (h_witness_97 : dual_kaehler_jacobian_transcendence) {w' : HeightOneSpectrum (𝓞 L')} {O' : Subalgebra (𝓞 L') K'} {T : Fin g → K'} {φ : K'}
    (eventually_near_zero : smooth_frame_approximation_height_bounds.smooth_frame_structure w' O' T) (phi_bound : φ ≠ 0) (hφ' : φ⁻¹ ∈ O') {c : L'}
    (hc : c ∈ smooth_frame_approximation_height_bounds.integral_form_conductor_set L' (𝓞 L')
      (φ • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (T j))) :
    w'.valuation L' c ≤ 1 := by
  have hreg := hc O' eventually_near_zero.smooth fun r => by
    first
    | exact O'.algebraMap_mem r
    | (rw [← IsScalarTower.algebraMap_apply]; exact O'.algebraMap_mem r)
  obtain ⟨G, hG, heq⟩ := exterior_power_derivations.derivative_exterior_power_span O'.toSubring T eventually_near_zero.span _ hreg
  have hι : exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (T j)) ≠ 0 := by
    have := ((h_witness_97 L' K' g T).2.1).1 eventually_near_zero.indep
    simpa [eval_2] using this
  rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at heq
  have h_dim_bound_7 : algebraMap L' K' c * φ = G := sub_eq_zero.1 (heq.resolve_right hι)
  have c_choice : algebraMap L' K' c ∈ O' := by
    have : algebraMap L' K' c = G * φ⁻¹ := by rw [← h_dim_bound_7, mul_assoc, mul_inv_cancel₀ phi_bound, mul_one]
    rw [this]
    exact O'.mul_mem hG hφ'
  exact (eventually_near_zero.above c).1 c_choice

theorem dual_main_result_dual_finite_dimensional_adjoin (hA : algebraic_elements_in_base_range_dual_finite_dimensional_adjoin_2) (hB : adjoin_of_coordinates_finite_dimensional) (h_witness_97 : dual_kaehler_jacobian_transcendence) : dual_finite_dimensional_adjoin := by
  intro L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m
  classical
  have halg := hA L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  set u : Fin g → K := fun j => (m.coord j : K) with hu
  have product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis L u := m.isTranscendenceBasis
  have hind : AlgebraicIndependent L u := product_valuation_bound_relation_valuation_construction.1
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K := hB L K g m
  obtain ⟨θ, f, A, B, D, hadj, h_nat_degree_bound_3, bounded_integral_power_and_root, h_bezout, hD⟩ :=
    local_valuation_approximation_adjoin.primitive_element_separating_local_valuation_approximation_adjoin_2 L K g u hind hfin
  set φ : K := (m.coeff : K) with phi_def
  have hφ : φ ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  obtain ⟨P₁, hP₁, hs₁⟩ := integral_element_exists_polynomial hind (Algebra.IsAlgebraic.isAlgebraic φ)
  obtain ⟨P₂, hP₂, hs₂⟩ := integral_element_exists_polynomial hind (Algebra.IsAlgebraic.isAlgebraic φ⁻¹)
  obtain ⟨d₁, hd₁⟩ := MvPolynomial.ne_zero_iff.1 hP₁
  obtain ⟨d₂, hd₂⟩ := MvPolynomial.ne_zero_iff.1 hP₂
  let s : Fin 2 → K := ![aeval u P₁ * φ, aeval u P₂ * φ⁻¹]
  let e : (P₁.support ⊕ P₂.support) ⊕ Fin 2 → L :=
    Sum.elim (Sum.elim (fun d => P₁.coeff d) (fun d => P₂.coeff d)) ![(P₁.coeff d₁)⁻¹, (P₂.coeff d₂)⁻¹]
  have hint : ∀ i, IsIntegral (Algebra.adjoin L (Set.range u)) (s i) := by
    intro i
    fin_cases i
    · exact hs₁
    · exact hs₂
  obtain ⟨S, hS⟩ := local_valuation_approximation_adjoin.main_result_local_valuation_approximation_adjoin L K g u θ f A B D (Fin 2) _ s e product_valuation_bound_relation_valuation_construction halg hadj bounded_integral_power_and_root hD hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' c hc hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hcomp : commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨aeval_injective, obtain_second_component, h_aeval_zero_14, hf, hB', h_obtain_mid, h_last_3, he, hs⟩ := hS L' K' b (algebraMap K K') hcomp w' hw'
  have h_finite_dim_4 : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) K' :=
    finite_dimensional_via_minic_polynomial obtain_second_component (h_nat_degree_bound_3.map _) h_aeval_zero_14
  obtain ⟨O, obtain_witness_3_2, h_extension_5, hrank⟩ := bounded_height_framework_2.gaussian_theta_transformations.valuation_subring_extension_property_holds L' K' g (algebraMap K K' ∘ u) w' aeval_injective
    (Algebra.IsAlgebraic.of_finite _ _)
  have h_map_mul_add : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) h_bezout
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨complex_sign_to_zmod2, hres⟩ := local_valuation_approximation_adjoin.local_valuation_approximation_unconditional L' K' g (algebraMap K K' ∘ u) (algebraMap K K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O obtain_second_component (h_nat_degree_bound_3.map _) h_aeval_zero_14 h_map_mul_add
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using h_obtain_mid d)
    (by obtain ⟨d, hd⟩ := h_last_3; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    obtain_witness_3_2 h_extension_5 hrank
  obtain ⟨O', ho_prime_exists, eventually_near_zero⟩ := smooth_frame_approximation_height_bounds.valuation_ring_smooth_frame_criterion_smooth_frame_approximation_height_bounds_3 L' K' g w' O (algebraMap K K' ∘ u) aeval_injective h_finite_dim_4 obtain_witness_3_2 complex_sign_to_zmod2 hres
  have h_deg : ∀ (P : MvPolynomial (Fin g) L), (∀ d ∈ P.support, w'.valuation L' (b (P.coeff d)) ≤ 1) →
      ∀ d, w'.valuation L' ((P.map b).coeff d) ≤ 1 := by
    intro P hP d
    rw [MvPolynomial.coeff_map]
    by_cases hd : d ∈ P.support
    · exact hP d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le'
  have hunit : ∀ (x : L), x ≠ 0 → w'.valuation L' (b x) ≤ 1 → w'.valuation L' (b x⁻¹) ≤ 1 →
      w'.valuation L' (b x) = 1 := by
    intro x hx h1 h2
    have H_product_rule : w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
    refine le_antisymm h1 ?_
    calc (1 : _) = w'.valuation L' (b x) * w'.valuation L' (b x⁻¹) := H_product_rule.symm
      _ ≤ w'.valuation L' (b x) * 1 := mul_le_mul' le_rfl h2
      _ = w'.valuation L' (b x) := mul_one _
  have hv₁ : O.valuation (aeval (algebraMap K K' ∘ u) (P₁.map b)) = 1 :=
    valuation_of_aeval_equals_one aeval_injective obtain_witness_3_2 h_extension_5 complex_sign_to_zmod2 (h_deg P₁ fun d hd => he (Sum.inl (Sum.inl ⟨d, hd⟩)))
      (d₀ := d₁) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₁ (he (Sum.inl (Sum.inl ⟨d₁, MvPolynomial.mem_support_iff.2 hd₁⟩))) (he (Sum.inr 0)))
  have hv₂ : O.valuation (aeval (algebraMap K K' ∘ u) (P₂.map b)) = 1 :=
    valuation_of_aeval_equals_one aeval_injective obtain_witness_3_2 h_extension_5 complex_sign_to_zmod2 (h_deg P₂ fun d hd => he (Sum.inl (Sum.inr ⟨d, hd⟩)))
      (d₀ := d₂) (by rw [MvPolynomial.coeff_map]; exact hunit _ hd₂ (he (Sum.inl (Sum.inr ⟨d₂, MvPolynomial.mem_support_iff.2 hd₂⟩))) (he (Sum.inr 1)))
  have hb' : (algebraMap L' K').comp b = (algebraMap K K').comp (algebraMap L K) := hcomp.1.symm
  have hmem : ∀ (P : MvPolynomial (Fin g) L) (x : K), O.valuation (aeval (algebraMap K K' ∘ u) (P.map b)) = 1 →
      algebraMap K K' (aeval u P * x) ∈ O → algebraMap K K' x ∈ O := by
    intro P x ratio_le_sum_cross hx
    rw [map_mul, aeval_commutes_with_algebra_map_dual_finite_dimensional_adjoin hb'] at hx
    rw [← O.valuation_le_one_iff] at hx ⊢
    rwa [map_mul, ratio_le_sum_cross, one_mul] at hx
  have phi_in_o : algebraMap K K' φ ∈ O := hmem P₁ φ hv₁ (hs O obtain_witness_3_2 0)
  have inv_in_o : (algebraMap K K' φ)⁻¹ ∈ O := by
    rw [← map_inv₀]
    exact hmem P₂ φ⁻¹ hv₂ (hs O obtain_witness_3_2 1)
  refine valuation_bound_from_exterior_power_coefficient h_witness_97 eventually_near_zero ((map_ne_zero _).2 hφ)
    (by rw [← SetLike.mem_coe, ho_prime_exists]; exact inv_in_o) ?_
  exact hc

end bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_finite_dimensional_adjoin

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual

public theorem public_dual_conclusion : dual_prop_l_dual_space_heights_3 :=
  dual_finite_dimensional_adjoin.dual_main_result_dual_finite_dimensional_adjoin dual_finite_dimensional_adjoin.algebraic_elements_in_base_range_dual_finite_dimensional_adjoin_3 dual_finite_dimensional_adjoin.dual_adjoin_coordinates_finite_dimensional

end bounded_height_framework_2.gaussian_theta_transformations.Dual
