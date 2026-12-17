import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace adic_completion_dvr

open IsLocalRing

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

abbrev zmod_equidistribution_main : Type := AdicCompletion (maximalIdeal O) O

lemma maximal_ideal_maps_to_completion : maximalIdeal (zmod_equidistribution_main O) = (maximalIdeal O).map (algebraMap O (zmod_equidistribution_main O)) :=
  AdicCompletion.maximalIdeal_eq_map

lemma inj : Function.Injective (algebraMap O (zmod_equidistribution_main O)) := by
  intro a b h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at h
  simpa using AdicCompletion.of_injective (maximalIdeal O) O h

lemma irreducible_maps_to_nonzero_in_completion {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) : algebraMap O (zmod_equidistribution_main O) ϖ ^ k ≠ 0 := by
  rw [← map_pow, ← map_zero (algebraMap O (zmod_equidistribution_main O))]
  exact (inj O).ne (pow_ne_zero _ hϖ.ne_zero)

lemma maximal_ideal_is_span_of_uniformizer {ϖ : O} (hϖ : Irreducible ϖ) :
    maximalIdeal (zmod_equidistribution_main O) = Ideal.span {algebraMap O (zmod_equidistribution_main O) ϖ} := by
  have e : (Ideal.span {ϖ}).map (algebraMap O (zmod_equidistribution_main O)) =
      Ideal.span {algebraMap O (zmod_equidistribution_main O) ϖ} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← e, ← hϖ.maximalIdeal_eq, maximal_ideal_maps_to_completion]

lemma preimmersion_lift_exists {ϖ : O} (hϖ : Irreducible ϖ) (x : zmod_equidistribution_main O) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : zmod_equidistribution_main O), IsUnit u ∧ x = u * algebraMap O (zmod_equidistribution_main O) ϖ ^ k := by
  have house_pow_le_pow_house : ∀ k, maximalIdeal (zmod_equidistribution_main O) ^ k = Ideal.span {algebraMap O (zmod_equidistribution_main O) ϖ ^ k} := by
    intro k; rw [maximal_ideal_is_span_of_uniformizer O hϖ, Ideal.span_singleton_pow]
  have hex : ∃ n, x ∉ maximalIdeal (zmod_equidistribution_main O) ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hx
    apply IsHausdorff.haus (I := maximalIdeal (zmod_equidistribution_main O)) inferInstance x
    intro n
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
    exact h n
  classical
  obtain ⟨n, hn, exists_orthogonal_nilpotent_element⟩ : ∃ n, x ∉ maximalIdeal (zmod_equidistribution_main O) ^ n ∧
      ∀ m < n, x ∈ maximalIdeal (zmod_equidistribution_main O) ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl; apply hn; rw [pow_zero, Ideal.one_eq_top]; trivial
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero quadratic_form_real_part_nonnegativity
  have hxk := exists_orthogonal_nilpotent_element k (Nat.lt_succ_self k)
  rw [house_pow_le_pow_house, Ideal.mem_span_singleton'] at hxk
  obtain ⟨u, rfl⟩ := hxk
  refine ⟨k, u, ?_, rfl⟩
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hu
  apply hn
  rw [house_pow_le_pow_house, pow_succ, Ideal.mem_span_singleton]
  rw [maximal_ideal_is_span_of_uniformizer O hϖ, Ideal.mem_span_singleton] at hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨c, by ring⟩

lemma adic_completion_is_domain : IsDomain (zmod_equidistribution_main O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : NoZeroDivisors (zmod_equidistribution_main O) := ⟨fun {a b} hab => by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    obtain ⟨i, u, hu, rfl⟩ := preimmersion_lift_exists O hϖ a ha
    obtain ⟨j, w, hw, rfl⟩ := preimmersion_lift_exists O hϖ b hb
    have : (u * w) * (algebraMap O (zmod_equidistribution_main O) ϖ ^ (i + j)) = 0 := by rw [← hab]; ring
    exact irreducible_maps_to_nonzero_in_completion O hϖ (i + j) ((hu.mul hw).mul_right_eq_zero.mp this)⟩
  exact NoZeroDivisors.to_isDomain _

lemma adic_completion_is_dvr [IsDomain (zmod_equidistribution_main O)] : IsDiscreteValuationRing (zmod_equidistribution_main O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨algebraMap O (zmod_equidistribution_main O) ϖ, ?_, fun {x} hx => ?_⟩
  · have h0 : algebraMap O (zmod_equidistribution_main O) ϖ ≠ 0 := by simpa using irreducible_maps_to_nonzero_in_completion O hϖ 1
    have hp : Prime (algebraMap O (zmod_equidistribution_main O) ϖ) := by
      rw [← Ideal.span_singleton_prime h0, ← maximal_ideal_is_span_of_uniformizer O hϖ]
      exact (maximalIdeal.isMaximal _).isPrime
    exact hp.irreducible
  · obtain ⟨k, u, hu, rfl⟩ := preimmersion_lift_exists O hϖ x hx
    exact ⟨k, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

lemma approx (n : ℕ) (y : zmod_equidistribution_main O) :
    ∃ x, y - algebraMap O (zmod_equidistribution_main O) x ∈ maximalIdeal (zmod_equidistribution_main O) ^ n := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (maximalIdeal O) O n y)
  refine ⟨x, ?_⟩
  have hfg : (maximalIdeal O).FG := IsNoetherian.noetherian _
  have h : y - algebraMap O (zmod_equidistribution_main O) x ∈ (maximalIdeal O ^ n • ⊤ : Submodule O (zmod_equidistribution_main O)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, ← hx,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, Submodule.mkQ_apply, sub_self]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, ← maximal_ideal_maps_to_completion] at h
  exact h

end adic_completion_dvr

theorem adic_completion_dvr : adic_completion_exists := by
  intro O _ _ _
  have := adic_completion_dvr.adic_completion_is_domain O
  have := AdicCompletion.flat_of_isNoetherian (IsLocalRing.maximalIdeal O)
  refine ⟨adic_completion_dvr.zmod_equidistribution_main O, inferInstance, inferInstance, adic_completion_dvr.adic_completion_is_dvr O,
    inferInstance, inferInstance, (adic_completion_dvr.maximal_ideal_maps_to_completion O).symm,
    Module.FaithfullyFlat.of_flat_of_isLocalHom, adic_completion_dvr.approx O⟩

end bounded_height_framework.smooth_proper_integral_curve
