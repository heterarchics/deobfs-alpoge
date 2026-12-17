import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

theorem fiber_ring_is_noetherian {L K : Type} [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
    (b : Fin (X.M + 1)) : IsNoetherianRing (X.local_deriv_bound b) := by
  classical
  apply isNoetherianRing_of_fg
  have h : Set.range (fun i => X.x i / X.x b) =
      ((Finset.univ.image fun i => X.x i / X.x b : Finset K) : Set K) := by
    simp
  unfold auxiliary_polynomial_system_height_bound_transcendence.local_deriv_bound
  rw [h]
  exact Subalgebra.fg_adjoin_finset _

theorem valuation_subring_is_noetherian_height_valuation_transfer {L K : Type} [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
    (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.local_deriv_bound b)) (O : ValuationSubring K)
    (hO : (O : Set K) = X.stalk_image_subring b q) : IsNoetherianRing O := by
  have := fiber_ring_is_noetherian X b
  have hmem : ∀ y ∈ X.stalk_image_subring b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  have eventually_near_zero_2 : ∀ a ∈ X.local_deriv_bound b, a ∈ O := fun a ha => hmem a (element_in_localization_at_prime q ha)
  let f : X.local_deriv_bound b →+* O :=
    { toFun := fun a => ⟨a, eventually_near_zero_2 a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine isNoetherianRing_iff.2 ⟨fun I => ?_⟩
  have hI : I = Ideal.map f (Ideal.comap f I) := by
    refine le_antisymm (fun a ha => ?_) Ideal.map_comap_le
    have main_implication_one_holds_number_theoretic_transfer : (a : K) ∈ X.stalk_image_subring b q := by rw [← hO]; exact a.2
    obtain ⟨s, hs, hsa⟩ := main_implication_one_holds_number_theoretic_transfer
    let c : X.local_deriv_bound b := ⟨(s : K) * a, hsa⟩
    have hfc : f c = f s * a := rfl
    have hc : c ∈ Ideal.comap f I := by
      rw [Ideal.mem_comap, hfc]; exact Ideal.mul_mem_left I _ ha
    have hinv : (s : K)⁻¹ ∈ O := hmem _ (inverse_outside_prime_in_localization hs)
    have hs0 : (s : K) ≠ 0 := not_in_span_implies_nonzero hs
    have ha' : a = (⟨(s : K)⁻¹, hinv⟩ : O) * f c := by
      apply Subtype.ext
      change (a : K) = (s : K)⁻¹ * ((s : K) * a)
      rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    rw [ha']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f hc)
  rw [hI]
  exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap f I)) f

theorem valuation_factorization_main_result : dvr_residue_field_finite := by
  intro L K _ _ _ X O ⟨kernel_nonzero, b, q, hO⟩
  have hmem : ∀ y ∈ X.stalk_image_subring b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  refine ⟨fun a => hmem _ (element_in_localization_at_prime q ((X.local_deriv_bound b).algebraMap_mem a)), ?_⟩
  have := valuation_subring_is_noetherian_height_valuation_transfer X b q O hO
  have subfield_membership : IsLocalRing.maximalIdeal O ≠ ⊥ := by
    intro h
    apply kernel_nonzero
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have norm_sq_eq_3 : (⟨x⁻¹, hinv⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      apply hx
      have : x = (w : K) := by
        have hw' : x⁻¹ * (w : K) = 1 := congrArg Subtype.val hw
        field_simp at hw'
        exact hw'.symm
      rw [this]; exact w.2
    rw [h, Ideal.mem_bot] at norm_sq_eq_3
    exact inv_ne_zero hx0 (congrArg Subtype.val norm_sq_eq_3)
  have : IsDiscreteValuationRing O :=
    { (inferInstance : IsPrincipalIdealRing O), (inferInstance : IsLocalRing O) with
      not_a_field' := subfield_membership }
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h_deformation := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have h_varpi_ne_zero : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have h_val_lt_one_15 : O.valuation (ϖ : K) < 1 := by
    rw [← ValuationSubring.valuation_lt_one_iff, h_deformation]
    exact Ideal.mem_span_singleton_self ϖ
  refine ⟨ϖ, ⟨h_varpi_ne_zero, fun a => ⟨fun ha => ?_, fun ha => lt_of_le_of_lt ha h_val_lt_one_15⟩⟩,
    fun a ha0 => ?_⟩
  · have h_aeval_integral : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have hm : (⟨a, h_aeval_integral⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O ⟨a, h_aeval_integral⟩).2 ha
    rw [h_deformation, Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    have hc' : a = (c : K) * ϖ := (congrArg Subtype.val hc).symm
    rw [hc', map_mul]
    exact mul_le_of_le_one_left' (O.valuation_le_one c)
  · rcases O.mem_or_inv_mem a with h_aeval_integral | h_aeval_integral
    · have h_measure_bound : (⟨a, h_aeval_integral⟩ : O) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_measure_bound hϖ
      refine ⟨n, ?_⟩
      have hu' : a = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul, zpow_natCast]
    · have h_measure_bound : (⟨a⁻¹, h_aeval_integral⟩ : O) ≠ 0 := fun h =>
        inv_ne_zero ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_measure_bound hϖ
      refine ⟨-(n : ℤ), ?_⟩
      have hu' : a⁻¹ = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      have frame_derivative_formula : O.valuation a⁻¹ = O.valuation (ϖ : K) ^ n := by
        rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul]
      rw [map_inv₀] at frame_derivative_formula
      rw [zpow_neg, zpow_natCast, ← frame_derivative_formula, inv_inv]

end bounded_height_framework.height_valuation_transfer
