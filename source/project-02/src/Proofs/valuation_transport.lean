import Proofs.localization_subalgebra

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties NumberField
open scoped ENNReal

namespace bounded_height_framework.height_valuation_transfer

variable {L K : Type} [Field L] [Field K] [Algebra L K]

section Transport
variable {K' : Type} [Field K'] [Algebra L K'] (e : K' ≃ₐ[L] K)

theorem is_valuation_ring_of_chart.reindex_T {X : auxiliary_polynomial_system_height_bound_transcendence L K} {Y : auxiliary_polynomial_system_height_bound_transcendence L K'} (h : ∀ b, ∃ c, ∀ a, a ∈ Y.local_deriv_bound c ↔ e a ∈ X.local_deriv_bound b)
    {O : ValuationSubring K} (hO : is_valuation_ring_of_chart X O) : is_valuation_ring_of_chart Y (O.comap (e : K' →+* K)) := by
  obtain ⟨kernel_nonzero, b, q, hq⟩ := hO
  obtain ⟨c, hc⟩ := h b
  let φ : Y.local_deriv_bound c →+* X.local_deriv_bound b :=
    ((e : K' →+* K).comp (Y.local_deriv_bound c).val.toRingHom).codRestrict (X.local_deriv_bound b) fun a => (hc a).1 a.2
  refine ⟨fun ht => kernel_nonzero (eq_top_iff.2 fun a _ => ?_), c, PrimeSpectrum.comap φ q, Set.ext fun w => ?_⟩
  · have : e.symm a ∈ O.comap (e : K' →+* K) := ht ▸ trivial
    simpa [ValuationSubring.mem_comap] using this
  · change e w ∈ (O : Set K) ↔ _
    rw [hq]
    constructor
    · rintro ⟨s, hs, hw⟩
      refine ⟨⟨e.symm s, (hc _).2 (by simp)⟩, fun hm => hs ?_, (hc _).2 (by simpa using hw)⟩
      have hφ : φ ⟨e.symm s, (hc _).2 (by simp)⟩ = s := Subtype.ext (e.apply_symm_apply s)
      exact hφ ▸ hm
    · rintro ⟨s, hs, hw⟩
      exact ⟨φ s, hs, by have := (hc _).1 hw; rwa [map_mul] at this⟩

def map_3 (X : auxiliary_polynomial_system_height_bound_transcendence L K) : auxiliary_polynomial_system_height_bound_transcendence L K' where
  M := X.M
  x i := e.symm (X.x i)
  x_zero := by rw [X.x_zero, map_one]
  x_ne b := (map_ne_zero _).2 (X.x_ne b)
  adjoin_eq_top_4 := by
    have h := IntermediateField.adjoin_map L (Set.range X.x) (e.symm : K →ₐ[L] K')
    rw [X.adjoin_eq_top_4, ← Set.range_comp] at h
    exact eq_top_iff.2 fun a _ => h ▸ ⟨e a, trivial, e.symm_apply_apply a⟩

theorem transport_membership_iff (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) (a : K') :
    a ∈ (map_3 e X).local_deriv_bound b ↔ e a ∈ X.local_deriv_bound b := by
  have h : (map_3 e X).local_deriv_bound b = (X.local_deriv_bound b).map (e.symm : K →ₐ[L] K') := by
    have h₁ : (fun i => e.symm (X.x i) / e.symm (X.x b)) = (e.symm : K →ₐ[L] K') ∘ fun i => X.x i / X.x b :=
      funext fun i => (map_div₀ e.symm _ _).symm
    change Algebra.adjoin L (Set.range fun i => e.symm (X.x i) / e.symm (X.x b)) = (Algebra.adjoin L _).map _
    rw [AlgHom.map_adjoin, h₁, Set.range_comp]
  rw [h, Subalgebra.mem_map]
  exact ⟨fun ⟨c, hc, hca⟩ => by simpa [← hca] using hc, fun ha => ⟨e a, ha, e.symm_apply_apply a⟩⟩

theorem is_valuation_ring_of_chart.map_3 {X : auxiliary_polynomial_system_height_bound_transcendence L K} {O : ValuationSubring K} (hO : is_valuation_ring_of_chart X O) :
    is_valuation_ring_of_chart (map_3 e X) (O.comap (e : K' →+* K)) :=
  hO.reindex_T (Y := height_valuation_transfer.map_3 e X) e fun b => ⟨b, transport_membership_iff e X b⟩

end Transport

section valuation_box_kernel_set
variable [CharZero L] {E : IntermediateField L K} (e : E ≃ₐ[L] K) (he : ∀ a, e a = a)
include he

theorem lift_valuation_condition_to_extension (differentials : gluing_data_structure_effective_nullstellensatz_projective) (chain : chain_of_boxes) {n m : ℕ} {τ : Fin n → E} {g : E}
    (hτ : IsTranscendenceBasis L τ) {W : ValuationSubring E} (h : is_expressible_over_set L n m
      (W.comap (e.symm : K →+* E) : Set K) (omega_tprod L m (fun i => (τ i : K)) (g : K))) :
    is_expressible_over_set L n m (W : Set E) (omega_tprod L m τ g) := by
  obtain ⟨h_matrix_identity_2, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := differentials L K n
  obtain ⟨D, hD⟩ := h_matrix_identity_2 (fun i => (τ i : K)) (hτ.1.map' (f := E.val) Subtype.val_injective)
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := homogeneous_form_eval_diophantine_approximation_main_2 m D
  have house_one_le_one_house_function_and_theta_polynomials : reindexed_matrix_det D (fun i => (τ i : K)) = 1 := by
    rw [reindexed_matrix_det, show (Matrix.of fun a i => D a (τ i)) = 1 from Matrix.ext fun a i => by simp [hD, Matrix.one_apply],
      Matrix.det_one]
  obtain ⟨t, c, y, hc, hy, hsum⟩ := h
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  choose j hj hj' using fun s r => chain L K E n τ (fun l => e.symm (y s r l)) hτ
  have hj₁ : ∀ s r, reindexed_matrix_det D (y s r) = j s r := fun s r => by simpa only [hs, house_one_le_one_house_function_and_theta_polynomials, mul_one] using hj' s r D
  have complex_sign_to_zmod2 := congrArg ev hsum
  simp only [omega_tprod, map_smul, map_sum, homogeneous_form_eval_diophantine_approximation_main_2, house_one_le_one_house_function_and_theta_polynomials, hj₁, smul_eq_mul, Finset.prod_const_one, mul_one] at complex_sign_to_zmod2
  have h_deg : g = ∑ s, e.symm (c s) * ∏ r, j s r := e.injective (by simpa [he, hs] using complex_sign_to_zmod2)
  refine ⟨t, fun s => e.symm (c s), fun s r l => e.symm (y s r l), hc, hy, ?_⟩
  simp only [omega_tprod, smul_smul, hj, MultilinearMap.map_smul_univ, h_deg, Finset.sum_smul]

theorem transfer_valuation_measure (differentials : gluing_data_structure_effective_nullstellensatz_projective) (chain : chain_of_boxes) {X : auxiliary_polynomial_system_height_bound_transcendence L K}
    {μ : ValuationSubring K → ℝ≥0∞} {n m : ℕ} {τ : Fin n → E} {g : E} (hτ : IsTranscendenceBasis L τ)
    (h : has_good_reduction_property X μ (omega_tprod L m (fun i => (τ i : K)) (g : K))) :
    has_good_reduction_property (map_3 e X) (valuation_invariant_height_valuation_transfer X μ E) (omega_tprod L m τ g) := by
  intro W hW
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨u, a, hu, hle, hreg⟩ := h _ (hW.reindex_T e.symm fun b => ⟨b, fun a => by
    rw [transport_membership_iff e X b, e.apply_symm_apply]⟩)
  refine ⟨e.symm u, a, ⟨(map_ne_zero _).2 hu.1, fun w => ?_⟩, le_trans ?_ hle, ?_⟩
  · have := hu.2 (e w)
    rw [comap_valuation_lt_one_iff_height_valuation_transfer, comap_valuation_order_comparison_height_valuation_transfer] at this
    simpa using this
  · refine add_le_add le_rfl (ENNReal.div_le_div_left (le_iInf fun O => le_iInf fun r => le_iInf fun h => ?_) _)
    obtain rfl : W.comap (e.symm : K →+* E) = O := by
      ext w
      rw [← h.2.1]
      change (e.symm w : K) ∈ O ↔ _
      rw [hs]
    exact le_mul_of_one_le_left' (by exact_mod_cast h.2.to_nat_primrec)
  · rw [omega_tprod, smul_smul] at hreg ⊢
    refine lift_valuation_condition_to_extension e he differentials chain hτ ?_
    rwa [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hs]

omit [CharZero L] in
theorem transport_preserves_equivalence (X : auxiliary_polynomial_system_height_bound_transcendence L K) : compatible_with_intermediate_field X (map_3 e X) := fun O hO => Or.inr <| by
  have h : algebraMap E K = (e : E →+* K) := RingHom.ext fun a => (he a).symm
  rw [h]
  exact hO.map_3 e

omit [CharZero L] in
theorem finite_nonvanishing_specializations.polynomial_nonvanishing_transfer_height_valuation_transfer {X : auxiliary_polynomial_system_height_bound_transcendence L K} {G : MvPolynomial (Fin (X.M + 1)) L} {F : Type} [Field F] [Algebra F L]
    {P : Set (Fin (X.M + 1) → F)} (h : finite_nonvanishing_specializations X (map_3 e X) G P) : finite_scaled_specializations G P := by
  refine Set.Finite.subset h fun Q hQ => ?_
  obtain ⟨y, hy, c, hc⟩ := hQ.2
  refine ⟨hQ.1, y, hy, 1, fun i : Fin (X.M + 1) => C c * .X i, algebraMap L K c, fun i : Fin (X.M + 1) =>
    ⟨(isHomogeneous_X L i).C_mul c, ?_, ?_⟩⟩
  · rw [map_mul, aeval_C, aeval_X, ← he]
    exact congrArg _ (e.apply_symm_apply _).symm
  · rw [map_mul, aeval_C, aeval_X]
    exact (congrFun hc i).symm

end valuation_box_kernel_set

theorem main_result_height_valuation_transfer (differentials : gluing_data_structure_effective_nullstellensatz_projective) (chain : chain_of_boxes) (chain_seven_to_transfer : transfer_property_main_height_valuation_transfer)
    (diagram_relation_equivalence_proof : diagram_relation_equivalence) (finite : homogeneous_polynomial_existence_char_zero) (rings : height_bound_with_finite_places_height_valuation_transfer_2) : auxiliary_height_bound_for_variety := by
  intro L K _ _ _ _ X Δ n hn hΔ ⟨m, ω, hω, hreg⟩
  obtain ⟨E, e, he⟩ : ∃ (E : IntermediateField L K) (e : E ≃ₐ[L] K), ∀ a, e a = a :=
    ⟨⊤, IntermediateField.topEquiv, fun _ => rfl⟩
  have hs : ∀ a, (e.symm a : K) = a := fun a => by rw [← he, e.apply_symm_apply]
  obtain ⟨τ, hτ⟩ := hΔ.1
  choose f hf using fun i => ((differentials L K n).2.1 τ hτ).2 m (ω i)
  have hτ' : IsTranscendenceBasis L fun i => e.symm (τ i) := e.symm.isTranscendenceBasis hτ
  have h_pow_le : joint_solvability_condition Δ n m (fun i => (e.symm (τ i) : K)) fun i => (e.symm (f i) : K) :=
    ⟨hn, by simpa only [hs, ← hf] using hω, fun i b q hq => (hΔ.2.2.2 b q hq).imp fun z => Exists.imp fun ι hz =>
      ⟨hz, chain_seven_to_transfer L K X Δ n n m E _ _ _ b q z ι hΔ (transport_preserves_equivalence e he X) hτ'
        (transfer_valuation_measure e he differentials chain hτ' (by simpa only [hs, ← hf] using hreg i)) hq hz⟩⟩
  obtain ⟨G, g, hG, h_nat_degree_lt, hfin⟩ := finite L K X Δ n m E (map_3 e X) _ _ hΔ.2.1 ⟨_, hτ'⟩
    ((diagram_relation_equivalence_proof L K X Δ n n m _ _ hΔ).1 h_pow_le)
  refine ⟨G, g, hG, fun h0 => h_nat_degree_lt ?_, fun F _ _ _ S => ?_, fun F _ _ _ T hF => (hfin F T hF).polynomial_nonvanishing_transfer_height_valuation_transfer e he⟩
  · exact (comp_aeval_apply X.x (e.symm : K →ₐ[L] E) G).symm.trans
      ((congrArg (e.symm : K →ₐ[L] E) h0).trans (map_zero _))
  · obtain ⟨T, -, hT⟩ := rings F S
    exact ((hfin F T (top_intermediate_field_is_fg F)).polynomial_nonvanishing_transfer_height_valuation_transfer e he).subset fun Q hQ =>
      ⟨hQ.1, hQ.2.imp fun y hy => ⟨hT L K X Δ y hy.1, hy.2⟩⟩

end bounded_height_framework.height_valuation_transfer
