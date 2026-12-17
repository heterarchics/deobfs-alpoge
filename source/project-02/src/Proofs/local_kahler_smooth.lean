import Proofs.diophantine_tuple_repackage
import Proofs.schneider_height_inequality
import Proofs.invertible_ideal_sheaf
import Proofs.filtration_specialization_iso
import Proofs.kaehler_smooth_valuation
import Proofs.graded_ring_proj_spec
import Proofs.localized_ideal_generation
import Proofs.integrally_closed_height_one
import Proofs.height_one_prime_valuation
import Proofs.regular_integrally_closed
import Background.going_down_krull_dim

noncomputable section

open AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.main_multivariable_approximation bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness IsLocalRing

namespace bounded_height_framework.height_valuation_transfer

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (X.M + 1)}

theorem mass_distribution_refinement_exists : exists_smooth_refinement := by
  intro L K _ _ _ _ Y
  obtain ⟨X₀, f₀, ι₀, h_complexity_nn, hc₀⟩ := existence_of_scheme_covering_main_multivariable_approximation_2 L K Y
  obtain ⟨t₀, ht₀, smoothness_result⟩ := exists_smooth_point_kaehler_differential_smoothness cone_bound_implication_chain.iterated_kernel_preserves_property_cone_bound_implication_chain ⟨ι₀, h_complexity_nn, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, -, hch₁⟩ := cone_bound_implication_chain.ideal_generation_implies_chart_cover_refinement_cone_bound_implication_chain_2 ideal_generation_property_holds L K Y X₀ f₀ h_complexity_nn t₀ ⟨ι₀, hc₀⟩ ht₀
  exact ⟨Y₁, fun b => algebra_smooth_from_smooth hc₁ smoothness_result b, hch₁⟩

theorem localization_map_characterizes_maximal_ideal (q : PrimeSpectrum (X.local_deriv_bound b)) (t : Localization.AtPrime q.asIdeal) :
    localization_at_prime_to_field (X.local_deriv_bound b) q t ∈ localization_set X b q ↔ t ∈ maximalIdeal (Localization.AtPrime q.asIdeal) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (localization_at_prime_to_field (X.local_deriv_bound b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, localization_lift_respects_algebra_map, localization_lift_respects_algebra_map] at h
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff _ q.asIdeal]
  refine ⟨fun ⟨s', a', hs', ha', h'⟩ => ?_, fun ha => ⟨s, a, s.2, ha, h⟩⟩
  have e : s' * a = s * a' := Subtype.ext (by push_cast; rw [← h, ← h']; ring)
  exact (q.isPrime.mem_or_mem (e ▸ q.asIdeal.mul_mem_left _ ha')).resolve_left hs'

theorem localization_map_injective_height_valuation_transfer (q : PrimeSpectrum (X.local_deriv_bound b)) : Function.Injective (localization_at_prime_to_field (X.local_deriv_bound b) q) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (localization_at_prime_to_field (X.local_deriv_bound b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, ht, mul_zero, localization_lift_respects_algebra_map] at h
  rw [show a = 0 from Subtype.ext h.symm]
  exact IsLocalization.mk'_zero _

theorem span_image_eq_maximal_ideal_iff (q : PrimeSpectrum (X.local_deriv_bound b)) {n : ℕ} (z : Fin n → Localization.AtPrime q.asIdeal) :
    span_closed (X.stalk_image_subring b q) (fun i => localization_at_prime_to_field (X.local_deriv_bound b) q (z i)) = localization_set X b q ↔
      Ideal.span (Set.range z) = maximalIdeal (Localization.AtPrime q.asIdeal) := by
  have key : ∀ t, localization_at_prime_to_field (X.local_deriv_bound b) q t ∈ span_closed (X.stalk_image_subring b q) (fun i => localization_at_prime_to_field (X.local_deriv_bound b) q (z i)) ↔
      t ∈ Ideal.span (Set.range z) := fun t => by
    rw [Ideal.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc, h⟩
      choose c' hc' using fun i => (membership_in_valuation_ring X b q _).1 (hc i)
      exact ⟨c', localization_map_injective_height_valuation_transfer q (by simp [h, hc'])⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun i => localization_at_prime_to_field _ q (c i), fun i => (membership_in_valuation_ring X b q _).2 ⟨_, rfl⟩, by simp⟩
  constructor
  · intro h
    ext t
    rw [← key, h, localization_map_characterizes_maximal_ideal]
  · intro h
    ext w
    constructor
    · rintro ⟨c, hc, hw⟩
      have hR : w ∈ center_subring q := hw ▸ sum_mem fun i _ => (center_subring q).mul_mem (hc i) ((membership_in_valuation_ring X b q _).2 ⟨_, rfl⟩)
      obtain ⟨t, rfl⟩ := (membership_in_valuation_ring X b q _).1 hR
      rw [localization_map_characterizes_maximal_ideal, ← h, ← key]
      exact ⟨c, hc, hw⟩
    · intro hw
      obtain ⟨t, rfl⟩ := (membership_in_valuation_ring X b q _).1 (valuation_subring_in_localization q hw)
      rwa [key, h, ← localization_map_characterizes_maximal_ideal]

theorem simultaneous_bounds_inequalities_hold : conjunction_of_bounds := by
  intro L K _ _ _ _ X n b q hn hX hq
  have := hX b
  have := finite_type_of_fiber X b
  have : IsNoetherianRing (X.local_deriv_bound b) := Algebra.FiniteType.isNoetherianRing L _
  obtain ⟨s, hs, h_deformation⟩ := (IsNoetherian.noetherian
    (maximalIdeal (Localization.AtPrime q.asIdeal))).exists_span_finset_card_eq_spanFinrank
  rw [maximal_ideal_span_finrank_eq_n X hn b q hq] at hs
  refine ⟨_, (span_image_eq_maximal_ideal_iff q fun i => ((s.equivFinOfCardEq hs).symm i : Localization.AtPrime q.asIdeal)).2 ?_⟩
  rw [← h_deformation]
  congr 1
  exact (Set.range_comp Subtype.val _).trans (by simp)

theorem local_kahler_spanning_instance : local_kahler_spanning := by
  intro L K _ _ _ _ X n b q z hq hz w hw
  choose z' hz' using fun i => (membership_in_valuation_ring X b q _).1 (valuation_subring_in_localization q (hz ▸ coordinate_in_adjoin_height_valuation_transfer q z i))
  obtain rfl : (fun i => localization_at_prime_to_field (X.local_deriv_bound b) q (z' i)) = z := funext hz'
  obtain ⟨t, rfl⟩ := (membership_in_valuation_ring X b q _).1 hw
  obtain ⟨c, hc⟩ := kaehler_differential_decomposition X b q hq z' ((span_image_eq_maximal_ideal_iff q z').1 hz) t
  exact ⟨_, fun i => (membership_in_valuation_ring X b q _).2 ⟨c i, rfl⟩, hc⟩

theorem coordinate_ring_property_assertion : coordinate_ring_property := by
  intro L K _ _ _ _ X n hn hX b
  refine ⟨(Subalgebra.fg_iff_finiteType _).2 (finite_type_of_fiber X b), elements_are_fractions X b, fun q => ?_, fun q => ?_⟩
  · have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap L (X.local_deriv_bound b)))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (hX b))
    have := ideal_sheaf_smooth_resolution.smooth_map_stalk_regular
      (Spec.map (CommRingCat.ofHom (algebraMap L (X.local_deriv_bound b)))) (show Spec (CommRingCat.of (X.local_deriv_bound b)) from q)
    exact IsRegularLocalRing.of_ringEquiv (R := (Spec (CommRingCat.of (X.local_deriv_bound b))).presheaf.stalk q)
      (StructureSheaf.stalkIso (X.local_deriv_bound b) q).toRingEquiv.symm
  · obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    have hle : X.stalk_image_subring b ⟨m, hm.isPrime⟩ ⊆ center_subring q := localization_antitone_in_prime hqm
    obtain ⟨z, hz⟩ := simultaneous_bounds_inequalities_hold L K X n b ⟨m, hm.isPrime⟩ hn hX hm
    have hD := local_kahler_spanning_instance L K X n b _ z hm hz
    refine ⟨z, fun i => hle (valuation_subring_in_localization _ (hz ▸ coordinate_in_adjoin_height_valuation_transfer _ z i)), ?_⟩
    rintro w ⟨s, hs, ha⟩
    obtain ⟨c, hc, hca⟩ := hD _ (element_in_localization_at_prime _ ha)
    obtain ⟨c', hc', hcs⟩ := hD _ (element_in_localization_at_prime _ s.2)
    refine ⟨fun i => (s : K)⁻¹ * (c i - w * c' i), fun i => (center_subring q).mul_mem (inverse_outside_prime_in_localization hs)
      ((center_subring q).sub_mem (hle (hc i)) ((center_subring q).mul_mem ⟨s, hs, ha⟩ (hle (hc' i)))), ?_⟩
    have hL := (KaehlerDifferential.D L K).leibniz (s : K) w
    rw [hca, hcs] at hL
    have : KaehlerDifferential.D L K w = (s : K)⁻¹ • ((s : K) • KaehlerDifferential.D L K w) := by
      rw [smul_smul, inv_mul_cancel₀ (not_in_span_implies_nonzero hs), one_smul]
    rw [this, eq_sub_of_add_eq hL.symm, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← sub_smul, smul_smul]

theorem monomial_instance : boundary_divisor_structure where
  exists_smooth_refinement_2 := mass_distribution_refinement_exists
  resultant_jacobian_embedding := coordinate_ring_property_assertion
  parameters := simultaneous_bounds_inequalities_hold
  generate := local_kahler_spanning_instance
  is_valuation_subring := height_one_prime_is_valuation_subring_theorem
  height_one_valuation_membership_2 := integrally_closed_implies_height_one_valuation_kahler_differential_scheme_theory_3 integrally_closed_instance
  valuation_bound_11 := fun L K _ _ _ _ X Δ =>
    schneider_transcendence_height.namespace_schneider_transcendence_height schneider_transcendence_height.valuation_wronskian_bound_main_schneider_transcendence_height schneider_transcendence_height.wronskian_linear_map_proof L K X Δ.repackage_diophantine_tuple
  differentials := fun L K _ _ _ _ p => ⟨schneider_transcendence_height.formal_smoothness_dual_derivations.derivation_basis_with_identity_matrix, fun _ hτ =>
    ⟨schneider_transcendence_height.kahler_differential_homogenization.kaehler_differential_span_top hτ, schneider_transcendence_height.kahler_differential_homogenization.kaehler_differential_form_from_transcendence_basis hτ⟩,
      (schneider_transcendence_height.wronskian_linear_map_proof L K p).2⟩

end bounded_height_framework.height_valuation_transfer
