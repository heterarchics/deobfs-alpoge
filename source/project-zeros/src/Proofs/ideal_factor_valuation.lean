import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.congruence_unit_subgroup

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem principal_ideal_not_in_factors (z : 𝓞 K) (P : Ideal (𝓞 K)) (hz : z ∉ P) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hz
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h
  rw [Ideal.dvd_iff_le] at hd
  exact hd (Ideal.mem_span_singleton_self z)

private theorem non_maximal_not_in_factors (I P : Ideal (𝓞 K)) (hP : ¬ P.IsMaximal) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hP
  have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P h
  have kernel_nonzero_2 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h
  exact ((Ideal.prime_iff_isPrime kernel_nonzero_2).mp hpr).isMaximal kernel_nonzero_2

theorem unit_lift_from_valuation (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (V : Kˣ →* Multiplicative (S → ℤ))
    (hV : ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {x}) p.1 : ℤ))
    (y : Kˣ) (hy : y ∈ artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S) (h_busemann_retraction : V y = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (y : K) := by
  classical
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (y : K)
  have hab' : (a : K) / (b : K) = (y : K) := hab
  have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have h_derivative_bound_2 : (b : K) ≠ 0 := by exact_mod_cast corollary_Q
  have haK : (a : K) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab'
    exact y.ne_zero hab'.symm
  have ha0 : a ≠ 0 := by
    intro h0
    apply haK
    rw [h0]
    simp
  have h_deriv_intbl : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have pairing_le_b : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have y_in_icc : y = Units.mk0 (a : K) haK * (Units.mk0 (b : K) h_derivative_bound_2)⁻¹ := by
    ext
    simp [← hab', div_eq_mul_inv]
  have v_eq_units : V (Units.mk0 (a : K) haK) = V (Units.mk0 (b : K) h_derivative_bound_2) := by
    rw [y_in_icc, map_mul, map_inv, mul_inv_eq_one] at h_busemann_retraction
    exact h_busemann_retraction
  have hfac : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) =
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}) := by
    ext P
    by_cases p_eq_maximal_ideal : P.IsMaximal
    · by_cases h_weighted_homog_sum : P ∈ S
      · have h1 := hV a (Units.mk0 (a : K) haK) rfl ⟨P, h_weighted_homog_sum⟩
        have h2 := hV b (Units.mk0 (b : K) h_derivative_bound_2) rfl ⟨P, h_weighted_homog_sum⟩
        rw [v_eq_units, h2] at h1
        have h3 : artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {b}) P = artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {a}) P := by
          exact_mod_cast h1
        unfold artin_l_frobenius.congruence_subgroups_units.summand_weight at h3
        convert h3.symm
      · have : P.IsPrime := p_eq_maximal_ideal.isPrime
        have h_y_exists_4 : y ∈ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K P 0 := by
          simp only [artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup, Subgroup.mem_iInf] at hy
          exact hy P ⟨p_eq_maximal_ideal, h_weighted_homog_sum⟩
        obtain ⟨x, z, hx, hz, hyz, -⟩ := (artin_l_frobenius.congruence_subgroups_units.unit_membership_in_congruence_subgroup P 0 y).mp h_y_exists_4
        have hE : a * z = b * x := by
          apply IsFractionRing.injective (𝓞 K) K
          have e1 : algebraMap (𝓞 K) K x = (y : K) * algebraMap (𝓞 K) K z := hyz.symm
          have h_alg_map_ne_zero : algebraMap (𝓞 K) K b ≠ 0 := h_derivative_bound_2
          rw [map_mul, map_mul, e1, ← hab]
          field_simp
        have hI : Ideal.span {a} * Ideal.span {z} = Ideal.span {b} * Ideal.span {x} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hE]
        have norm_nonneg_z : z ≠ 0 := fun h => hz (h ▸ P.zero_mem)
        have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
        have h_ideal_leq : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have h_fx : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hc := congrArg (fun I => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)) hI
        simp only [UniqueFactorizationMonoid.normalizedFactors_mul h_deriv_intbl h_ideal_leq,
          UniqueFactorizationMonoid.normalizedFactors_mul pairing_le_b h_fx, Multiset.count_add,
          principal_ideal_not_in_factors z P hz, principal_ideal_not_in_factors x P hx,
          add_zero] at hc
        exact hc
    · rw [non_maximal_not_in_factors _ P p_eq_maximal_ideal, non_maximal_not_in_factors _ P p_eq_maximal_ideal]
  have associated_of_dvd_x : Associated (Ideal.span {a}) (Ideal.span {b}) :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors h_deriv_intbl pairing_le_b).mpr hfac
  have h_deformation : Ideal.span {b} = Ideal.span {a} := (associated_iff_eq.mp associated_of_dvd_x).symm
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp h_deformation
  refine ⟨w, ?_⟩
  rw [← hab', ← hw]
  push_cast
  field_simp

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
