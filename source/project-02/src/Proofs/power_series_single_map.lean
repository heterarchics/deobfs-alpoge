import Proofs.hahn_series_lifting
import Proofs.dedekind_ring_hom_extension
import Proofs.valuation_morphism_preservation

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open HahnSeries (single)

theorem single_neg_one_mul_single_one_eq_id {R : Type} [CommRing R] (d : ℕ) (y : R⸨X⸩) :
    single (-1 : ℤ) (1 : R) ^ d * (single (1 : ℤ) (1 : R) ^ d * y) = y := by
  rw [← mul_assoc, ← mul_pow, HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one,
    one_pow, one_mul]

theorem map_single_valuation_ring_integral_closure {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S) (n : ℤ) (a : R) :
    power_series_map_add_monoid_hom τ (single n a) = single n (τ a) := HahnSeries.map_single τ.toAddMonoidHom.toZeroHom

theorem field_implication_six_hypotheses_result : field_implication_six_hypotheses_to := by
  intro c cl pl m_theorem on pa F K _ _ _ _ g D j hj
  obtain ⟨s, u, h_rs_bound, h_u_in_r, hs1, -, hu1, hR⟩ := pa F K g D j hj
  have ideal_restriction_norm_bound : ∀ n < 1, (j s).coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hs1 ▸ hn)
  have hμ : (j s).coeff 1 ≠ 0 := hs1 ▸ HahnSeries.coeff_order_eq_zero.not.2 fun h => by simp [h] at hs1
  obtain ⟨Ψ, ⟨hΨ, cont_diff_eventually⟩, -⟩ := c.height_with_iff.unique_aut_unit_jacobian F (Units.mk0 _ hμ) (j s) rfl ideal_restriction_norm_bound
  have hΦ := (((c.height_with_iff.jacobian_groupoid_props F).2 _).2 Ψ hΨ).1
  have hΦs : Ψ.symm (j s) = single 1 1 := by rw [← cont_diff_eventually, Ψ.symm_apply_apply]
  generalize Ψ.symm = Φ at hΦ hΦs
  have hconst : ∀ a : F, Φ (j (algebraMap F K a)) = single 0 a := fun a => by
    rw [j.commutes, Φ.commutes, hahn_algebra_map_single_zero]
  have complex_sign_to_zmod2 : ∀ f ∈ D.ring D.φ.1, (Φ (j f)).coeff 0 = (j f).coeff 0 := fun f hf => const_coeff_preserved_under_frobenius_equiv hΦ (hR f hf).1
  have hunit : IsUnit (⟨_, (hR u h_u_in_r).2.1⟩ : D.O) := (D.is_unit_subring_iff _).2 hu1
  obtain ⟨e, he⟩ := hunit.exists_left_inv
  obtain ⟨E, hE⟩ := taylor_expansion_upto_n ((Φ : F⸨X⸩ →+* F⸨X⸩).comp (j : K →+* F⸨X⸩)) D.O (D.ring D.φ.1) hΦs h_u_in_r
    ⟨e, e.2, (congrArg (e.1 * ·) (complex_sign_to_zmod2 u h_u_in_r)).trans (congrArg Subtype.val he)⟩
    (fun f hf => ⟨(order_preserved_under_frobenius_equiv hΦ _).symm ▸ (hR f hf).1, (complex_sign_to_zmod2 f hf).symm ▸ (hR f hf).2.1⟩)
    (fun a ha => ⟨_, (D.ring_contains_psi_and_O _).2 ⟨a, ha⟩, hconst a⟩)
    (fun f hf h => (hR f hf).2.2 ((complex_sign_to_zmod2 f hf).symm.trans h))
  replace hE : ∀ f, power_series_map_add_monoid_hom D.O.subtype (E f) = Φ (j f) := hE
  have co_intertwining : ∀ f n, ((E f).coeff n : F) = (Φ (j f)).coeff n := fun f n => congrArg (·.coeff n) (hE f)
  have hinj : Function.Injective (power_series_map_add_monoid_hom D.O.subtype) := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (congrArg (·.coeff n) h))
  have h_trans_3 : E ⟨s, h_rs_bound⟩ = single 1 1 := hinj (by rw [hE, map_single_valuation_ring_integral_closure]; exact hΦs)
  have h_special_derivation : ∀ a : D.O, E ⟨_, (D.ring_contains_psi_and_O _).2 a⟩ = single 0 a := fun a =>
    hinj (by rw [hE, map_single_valuation_ring_integral_closure]; exact hconst a)
  have add_order_eq_n : ∀ f, 0 ≤ (power_series_map_add_monoid_hom D.τ (E f)).order := fun f => by
    by_contra h
    have h0 : (E f).coeff (power_series_map_add_monoid_hom D.τ (E f)).order = 0 := Subtype.ext <| (co_intertwining f _).trans <|
      HahnSeries.coeff_eq_zero_of_lt_order ((not_le.1 h).trans_le ((order_preserved_under_frobenius_equiv hΦ _).symm ▸ (hR f f.2).1))
    have h1 : (power_series_map_add_monoid_hom D.τ (E f)).coeff (power_series_map_add_monoid_hom D.τ (E f)).order = 0 := (congrArg D.τ h0).trans (map_zero _)
    simp [HahnSeries.coeff_order_eq_zero.1 h1] at h
  have hs' : power_series_map_add_monoid_hom D.τ (E ⟨s, h_rs_bound⟩) = single 1 1 := by rw [h_trans_3, map_single_valuation_ring_integral_closure, map_one]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D.O
  obtain ⟨hD, fraction_surj⟩ := D.is_dedekind_and_fraction_field cl m_theorem on
  obtain ⟨j₀, sieve_bound⟩ := lift_derivation_to_base D.subgroup_map fraction_surj ((power_series_map_add_monoid_hom D.τ).comp E) (fun f hf => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (D.kernel_is_principal_ideal_adjoin_valuation_ring_extension m_theorem hπ ▸ RingHom.mem_ker.2 hf)
      have hτ : D.τ π = 0 := not_not.1 fun h => hπ.not_isUnit ((surj_ring_map_unit_iff D.tau_surjective π).1 h)
      rw [RingHom.comp_apply, map_mul, map_mul, h_special_derivation, map_single_valuation_ring_integral_closure, hτ, map_zero, zero_mul])
    ⟨s, h_rs_bound⟩ (by rw [RingHom.comp_apply, hs']; simp) fun r h => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hs'] at h
      have h1 := congrArg HahnSeries.order h
      rw [HahnSeries.order_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_one] at h1
      linarith [add_order_eq_n r]
  replace sieve_bound : ∀ f, j₀ (D.subgroup_map f) = power_series_map_add_monoid_hom D.τ (E f) := sieve_bound
  let j' : D.L →ₐ[D.κ] D.κ⸨X⸩ := ⟨j₀, fun a => by
    obtain ⟨a, rfl⟩ := D.tau_surjective a
    rw [hahn_algebra_map_single_zero, ← map_single_valuation_ring_integral_closure, ← h_special_derivation, ← sieve_bound, D.tau_commutes_with_rho]
    rfl⟩
  have hj' : ∀ f, j' (D.subgroup_map f) = power_series_map_add_monoid_hom D.τ (E f) := sieve_bound
  have hs'' : (j' (D.subgroup_map ⟨s, h_rs_bound⟩)).order = 1 := by rw [hj', hs', HahnSeries.order_single one_ne_zero]
  refine ⟨_, Φ, D.τ, j', hΦ, D.tau_surjective, ⟨_, hs''⟩, fun f hf => ⟨?_, ?_⟩⟩
  · refine D.valuation_preservation_under_morphism cl pl m_theorem on j hj j' ⟨s, h_rs_bound⟩ ⟨u, h_u_in_r⟩
      (fun f => hj' f ▸ ⟨add_order_eq_n f, (E f).coeff 0, ((co_intertwining f 0).trans (complex_sign_to_zmod2 f f.2)).symm, rfl⟩) (hs'' ▸ one_pos) ?_
      (fun f hf => (hR f hf).2.2) f hf
    have h0 : (E ⟨u, h_u_in_r⟩).coeff 0 = ⟨_, (hR u h_u_in_r).2.1⟩ := Subtype.ext ((co_intertwining _ 0).trans (complex_sign_to_zmod2 u h_u_in_r))
    rw [hj']
    exact (surj_ring_map_unit_iff D.tau_surjective _).2 (h0 ▸ hunit)
  · obtain ⟨d, hd⟩ := D.power_of_linear_factor_in_subalgebra pl m_theorem j hj.1 (Or.inl rfl) h_rs_bound (fun _ => ideal_restriction_norm_bound 0 one_pos) f.2 hf
    have h_main_bound_4 : D.subgroup_map ⟨_, hd⟩ = D.subgroup_map ⟨s, h_rs_bound⟩ ^ d * D.ρ f := by
      rw [extension_data_valuation_ring_integral_closure.subgroup_map, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, ← map_mul]
      rfl
    refine ⟨single (-1) 1 ^ d * E ⟨_, hd⟩, ?_, ?_⟩
    · rw [← hahn_series_map_eq_map, map_mul, map_pow, map_single_valuation_ring_integral_closure, map_one, hE, map_mul, map_mul, map_pow, map_pow, hΦs,
        single_neg_one_mul_single_one_eq_id]
    · rw [← hahn_series_map_eq_map, map_mul, map_pow, map_single_valuation_ring_integral_closure, map_one, ← hj', h_main_bound_4, map_mul, map_pow, hj', hs',
        single_neg_one_mul_single_one_eq_id]

end bounded_height_framework.height_bound_conjectures_2.Field
