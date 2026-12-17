import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace field_adjoin_height_contradiction
open MvPolynomial IntermediateField Height Filter Module

theorem adjoin_image_eq_top {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω)
    (S : Set M) (h : adjoin K (Subtype.val '' S) = M) : adjoin K S = ⊤ :=
  lift_injective M (by rw [lift_adjoin, IntermediateField.lift_top, h])

theorem map_eval2_commutes_with_ring_hom {ι R S : Type} [CommRing R] [CommRing S] (P : Polynomial (MvPolynomial ι ℤ))
    (W : ι → R) (f : R →+* S) :
    (P.map (eval₂Hom (Int.castRingHom R) W)).map f =
      P.map (eval₂Hom (Int.castRingHom S) fun i => f (W i)) := by
  rw [Polynomial.map_map, comp_eval₂Hom,
    RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem log_height_coefficient_sum_bound {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E)
    (s : Finset (Fin 2 →₀ ℕ)) : ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ sum_log_height_coefficients G := by
  classical
  calc ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ ∑ m ∈ s ∪ G.support, logHeight₁ (G.coeff m) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => zero_le_logHeight₁ _)
    _ = sum_log_height_coefficients G := by
      unfold sum_log_height_coefficients
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro m _ hm
      rw [notMem_support_iff.mp hm, logHeight₁_zero]

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

structure axiomatic_witness_structure (g a : A) (w : B) (n k : ℕ) : Type 1 where
  E : Type
  L : Type
  [lift_to_zmod_p_pow : Field E]
  [param_b_k : NumberField E]
  [fL : Field L]
  [alg_inst_4 : Algebra E L]
  t : A →+* E
  ρ : B →+* L
  z : Fin 2 → L
  G : MvPolynomial (Fin 2) E
  tr : Algebra.Transcendental E L
  gen : is_denominator t ρ
  hw : ρ w ≠ 0
  hg : t g ≠ 0
  pl : quadratic_extension_data n z G
  sigma_tendsto_at_top : (k : ℝ) * (sum_log_height_coefficients G + finrank ℚ E) < logHeight₁ (t a)

attribute [instance] axiomatic_witness_structure.lift_to_zmod_p_pow axiomatic_witness_structure.param_b_k axiomatic_witness_structure.fL axiomatic_witness_structure.alg_inst_4

theorem h_vanishes_on_U (hLE : ultraproduct_charzero_transfer) (hLP : fin_two_finsupp_finiteness) (h_transcendental_eq : ultraproduct_transcendental_adjoin_equality) (h_transfer_14 : countability_condition)
    (option_ext_witt_vector : nonarchimedean_log_bound) (h_poly_identity : log_height_bounds_2) (g a : A) (u w : B) (N n : ℕ)
    (hft : Algebra.FiniteType A B) (total_coeff_degree : log_asymptotic_bound A u w N) (gen_val_le_one : is_special_submodule B g)
    (hb : ∀ k, Nonempty (axiomatic_witness_structure g a w n k)) : False := by
  let X : ∀ k, axiomatic_witness_structure g a w n k := fun k => Classical.choice (hb k)
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨K, _, e, he⟩ := (hLE 𝒰 (fun k => (X k).E)).1
  obtain ⟨Ω, _, ℓ, hℓ⟩ := (hLE 𝒰 (fun k => (X k).L)).1
  obtain ⟨hK0, ψ, hψ⟩ := (hLE 𝒰 (fun k => (X k).L)).2 (fun k => (X k).E) K Ω e ℓ
    (fun k => algebraMap (X k).E (X k).L) he hℓ
  have : CharZero K := hK0 (fun k => inferInstance)
  let _ : Algebra K Ω := ψ.toAlgebra
  have h_step : ∀ v, algebraMap K Ω (e v) = ℓ fun k => algebraMap (X k).E (X k).L (v k) := hψ
  obtain ⟨H, h_alg_indep_apply, h_property_2, h_lp_property, h_weyl⟩ := hLP 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ
    he hℓ h_step n (fun k => (X k).G) (fun k => ⟨(X k).pl.2.1, (X k).pl.2.2.2⟩)
  obtain ⟨⟨j, hj⟩, hadj⟩ := h_transcendental_eq 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ he hℓ h_step
    A B u w N n (fun k => (X k).t) (fun k => (X k).ρ) (fun i k => (X k).z i) (fun k => (X k).G)
    hft total_coeff_degree (fun k => ⟨(X k).tr, (X k).gen, (X k).hw, (X k).pl⟩)
  let ring_hom_comp : B →+* Ω := ℓ.comp (RingHom.pi fun k => (X k).ρ)
  let sc_inv_lam_pow_c : A →+* K := e.comp (RingHom.pi fun k => (X k).t)
  let M : IntermediateField K Ω := adjoin K (Set.range ring_hom_comp)
  have obtain_second_component : M = adjoin K (Set.range fun i => ℓ fun k => (X k).z i) := hadj
  have house_bound_z : ∀ i, (ℓ fun k => (X k).z i) ∈ M := fun i => by
    rw [obtain_second_component]; exact subset_adjoin _ _ ⟨i, rfl⟩
  let gamma_in_level3_implies : Fin 2 → M := fun i => ⟨_, house_bound_z i⟩
  let ρ' : B →+* M := ring_hom_comp.codRestrict M (fun b => subset_adjoin _ _ ⟨b, rfl⟩)
  have hgen : is_denominator sc_inv_lam_pow_c ρ' := by
    refine ⟨RingHom.ext fun x => Subtype.ext ?_, adjoin_image_eq_top M _ ?_⟩
    · have hx := fun k => RingHom.congr_fun (X k).gen.1 x
      show (ℓ fun k => (X k).ρ (algebraMap A B x)) = algebraMap K Ω (e fun k => (X k).t x)
      rw [h_step]
      congr 1
      funext k
      exact hx k
    · rw [← Set.range_comp]
      rfl
  have h_swap_eq_sum : quadratic_extension_data n gamma_in_level3_implies H := by
    refine ⟨adjoin_image_eq_top M _ ?_, h_alg_indep_apply, ?_, h_property_2⟩
    · rw [← Set.range_comp]
      exact obtain_second_component.symm
    · apply Subtype.val_injective
      have h1 := comp_aeval_apply gamma_in_level3_implies M.val H
      have h2 := h_weyl (fun i k => (X k).z i)
      have h3 : (fun k => aeval (fun i => (X k).z i) (X k).G) = 0 := funext fun k => (X k).pl.2.2.1
      show M.val (aeval gamma_in_level3_implies H) = M.val 0
      rw [h1, map_zero]
      exact h2.trans (by rw [h3, map_zero])
  have pred_trace : Algebra.Transcendental K M :=
    ⟨⟨gamma_in_level3_implies j, fun h => hj ((isAlgebraic_algHom_iff M.val Subtype.val_injective).mpr h)⟩⟩
  have divisibility_property_for_object : sc_inv_lam_pow_c g ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := ((he.2 _).1 h).exists
    exact (X k).hg hk
  let ι := (↑H.support : Type)
  let W : ι → ∀ k, (X k).E := fun m k => ((X k).G).coeff m.1
  let index_map_apply : ι → K := fun m => e (W m)
  let ceil_t_pow : Subfield K := Subfield.closure (Set.range index_map_apply)
  have hcoeff : ∀ m, H.coeff m ∈ ceil_t_pow := by
    intro m
    by_cases hm : m ∈ H.support
    · rw [h_lp_property m]
      exact Subfield.subset_closure ⟨⟨m, hm⟩, rfl⟩
    · rw [notMem_support_iff.mp hm]
      exact zero_mem _
  have halg := h_transfer_14 A B K M g a sc_inv_lam_pow_c ρ' n gamma_in_level3_implies H ceil_t_pow gen_val_le_one pred_trace divisibility_property_for_object hgen h_swap_eq_sum hcoeff
  obtain ⟨P, hP0, h_vanishing_poly⟩ := option_ext_witt_vector ι K index_map_apply (sc_inv_lam_pow_c a) halg
  obtain ⟨c, hc⟩ := h_poly_identity ι P
  let Q := P.map (eval₂Hom (Int.castRingHom (∀ k, (X k).E)) W)
  have hQe : P.map (eval₂Hom (Int.castRingHom K) index_map_apply) = Q.map e := (map_eval2_commutes_with_ring_hom P W e).symm
  have h_top_le_preimage : ∀ k, Q.map (Pi.evalRingHom (fun k => (X k).E) k) =
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) := fun k =>
    map_eval2_commutes_with_ring_hom P W _
  let T : ∀ k, (X k).E := fun k => (X k).t a
  have bounded_integral_power_and_root : ∀ᶠ k in (𝒰 : Filter ℕ),
      (P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k)).IsRoot ((X k).t a) := by
    rw [hQe] at h_vanishing_poly
    have h0 : e (Q.eval T) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact h_vanishing_poly
    filter_upwards [(he.2 _).1 h0] with k hk
    rw [← h_top_le_preimage k, Polynomial.IsRoot, Polynomial.eval_map]
    show Polynomial.eval₂ (Pi.evalRingHom _ k) (Pi.evalRingHom _ k T) Q = 0
    rw [Polynomial.eval₂_at_apply]
    exact hk
  have hnz : ∀ᶠ k in (𝒰 : Filter ℕ),
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) ≠ 0 := by
    rw [hQe] at hP0
    obtain ⟨i, hi⟩ : ∃ i, (Q.map e).coeff i ≠ 0 := by
      by_contra hh
      apply hP0
      ext i
      rw [Polynomial.coeff_zero]
      by_contra h'
      exact hh ⟨i, h'⟩
    rw [Polynomial.coeff_map] at hi
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ k in 𝒰, ¬ Q.coeff i k = 0 :=
      Ultrafilter.eventually_not.mpr fun hh => hi ((he.2 _).2 hh)
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with k hk house_zero_eq_zero_house_function_and_theta_polynomials
    apply hk
    have := congrArg (fun p => Polynomial.coeff p i) ((h_top_le_preimage k).trans house_zero_eq_zero_house_function_and_theta_polynomials)
    simpa [Polynomial.coeff_map] using this
  have h_vanishing_graded : ∀ᶠ k : ℕ in (𝒰 : Filter ℕ), |c| < (k : ℝ) :=
    Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_gt_atTop |c|)
  obtain ⟨k, from_membership, transfer_prop_a, k_at_least_three⟩ := (bounded_integral_power_and_root.and (hnz.and h_vanishing_graded)).exists
  have hb1 := hc (X k).E (fun m => W m k) ((X k).t a) transfer_prop_a from_membership
  have hb2 := (X k).sigma_tendsto_at_top
  have hS : ∑ i : ι, logHeight₁ (W i k) ≤ sum_log_height_coefficients (X k).G := by
    have := log_height_coefficient_sum_bound (X k).G H.support
    rwa [← Finset.sum_coe_sort H.support] at this
  have hS0 : 0 ≤ ∑ i : ι, logHeight₁ (W i k) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hd : (1 : ℝ) ≤ finrank ℚ (X k).E := Nat.one_le_cast.mpr finrank_pos
  have e1 : c * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have e2 : |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (sum_log_height_coefficients (X k).G + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
  have eval_one_neg_three_sum_twelve : |c| * (sum_log_height_coefficients (X k).G + finrank ℚ (X k).E) <
      k * (sum_log_height_coefficients (X k).G + finrank ℚ (X k).E) :=
    mul_lt_mul_of_pos_right k_at_least_three (by linarith)
  linarith

end

end field_adjoin_height_contradiction

theorem field_adjoin_height_contradiction : ultraproduct_valuation_chain_proposition := by
  intro _ hLE hLP h_transcendental_eq h_transfer_14 option_ext_witt_vector h_poly_identity A B _ _ _ g a u w N n hft total_coeff_degree gen_val_le_one
  by_contra kernel_nonzero
  refine _root_.bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data.field_adjoin_height_contradiction.h_vanishes_on_U hLE hLP h_transcendental_eq h_transfer_14 option_ext_witt_vector h_poly_identity
    g a u w N n hft total_coeff_degree gen_val_le_one fun k => ?_
  by_contra hk
  apply kernel_nonzero
  refine ⟨k, fun E L _ _ _ _ t ρ z G pred_trace hgen hw hg intertwining_structured_decomposition_partition_3 => ?_⟩
  by_contra hlt
  exact hk ⟨⟨E, L, t, ρ, z, G, pred_trace, hgen, hw, hg, intertwining_structured_decomposition_partition_3, not_le.mp hlt⟩⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
