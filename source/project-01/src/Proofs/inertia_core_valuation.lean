import Mathlib
import Proofs.elliptic_curve_torsion_height

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open NumberField IsDedekindDomain

namespace elliptic_torsion_conjecture.F.inertia_and_core_valuation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem unramified_if_inertia_trivial (ackermann_13 : IntermediateField ℚ L)
    (P : Ideal (𝓞 ackermann_13)) [P.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P]
    (h : ∀ τ ∈ Ideal.inertia Gal(L/ℚ) Q, ∀ x ∈ ackermann_13, τ x = x) :
    P.ramificationIdx ℤ = 1 := by
  let H := _root_.fixingSubgroup Gal(L/ℚ) (ackermann_13 : Set L)
  have : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  have : IsGaloisGroup H (𝓞 ackermann_13) (𝓞 L) := IsGaloisGroup.of_isFractionRing H (𝓞 ackermann_13) (𝓞 L) ackermann_13 L
  have hle : Ideal.inertia Gal(L/ℚ) Q ≤ H := fun τ hτ =>
    (mem_fixingSubgroup_iff _).2 (fun y hy => h τ hτ y hy)
  have : PerfectField (Q.under ℤ).ResidueField := inferInstance
  have : PerfectField P.ResidueField := inferInstance
  have e1 : Nat.card (Ideal.inertia Gal(L/ℚ) Q) = Q.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Q.under ℤ) Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under ℤ) Q Gal(L/ℚ)]
  have e2 : Nat.card (Ideal.inertia H Q) = Q.ramificationIdx (𝓞 ackermann_13) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn P Q, Ideal.ramificationIdxIn_eq_ramificationIdx P Q H]
  have phi_preserves_sum_condition : Nat.card (Ideal.inertia H Q) = Nat.card (Ideal.inertia Gal(L/ℚ) Q) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have ht := Ideal.ramificationIdx_tower (R := ℤ) P Q
  have hpos : 0 < Q.ramificationIdx (𝓞 ackermann_13) := Ideal.ramificationIdx_pos Q (𝓞 ackermann_13)
  rw [← e1, ← phi_preserves_sum_condition, e2] at ht
  have := ht
  nlinarith [Ideal.ramificationIdx_pos P ℤ]


theorem discr_div_implies_nontrivial_inertia (μ : L) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ discr (IntermediateField.adjoin ℚ {μ})) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ (p : 𝓞 L) ∈ Q ∧
      ∃ τ ∈ Ideal.inertia Gal(L/ℚ) Q, τ μ ≠ μ := by
  set ackermann_13 := IntermediateField.adjoin ℚ {μ}
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hnot : ¬ ∀ (P : Ideal (𝓞 ackermann_13)) (_ : P.IsPrime), ((p : ℤ) : 𝓞 ackermann_13) ∈ P →
      Algebra.IsUnramifiedAt ℤ P := fun cubic_diophantine_bound_for_helper_fn => (not_dvd_discr_iff_forall_mem ackermann_13 (𝓞 ackermann_13) hp').2 cubic_diophantine_bound_for_helper_fn hd
  simp only [not_forall] at hnot
  obtain ⟨P, hPp, hpP, h_diff_det_hyp⟩ := hnot
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpP
    have : ((p : ℤ) : 𝓞 ackermann_13) ≠ 0 := by
      exact_mod_cast hp.ne_zero
    exact this hpP
  have : P.IsMaximal := hPp.isMaximal hP0
  obtain ⟨Q, h_witness_exists_2, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  refine ⟨Q, h_witness_exists_2, ?_, ?_⟩
  · have h1 : ((p : ℤ) : 𝓞 ackermann_13) ∈ Q.under (𝓞 ackermann_13) := hQ.over ▸ hpP
    rw [Ideal.under, Ideal.mem_comap, map_intCast] at h1
    exact_mod_cast h1
  · by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    apply h_diff_det_hyp
    rw [← Ideal.ramificationIdx_eq_one_iff]
    apply unramified_if_inertia_trivial ackermann_13 P Q
    intro τ hτ x hx
    have hmem : μ ∈ IntermediateField.fixedField (Subgroup.zpowers τ) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro f hf
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have hst : τ ∈ MulAction.stabilizer Gal(L/ℚ) μ := by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
        exact hno τ hτ
      have := (MulAction.stabilizer Gal(L/ℚ) μ).zpow_mem hst n
      rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    have := (IntermediateField.adjoin_simple_le_iff.2 hmem) hx
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this τ (Subgroup.mem_zpowers τ)


section Abs

variable {L : Type} [Field L] [NumberField L]

theorem core_lt_one_iff_in_ideal (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    Core.adic_abv_on_spectrum w (r : L) < 1 ↔ r ∈ w.asIdeal :=
  w.adicAbv_coe_lt_one_iff (K := L) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) r

theorem core_eq_one_iff_not_in_ideal (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    Core.adic_abv_on_spectrum w (r : L) = 1 ↔ r ∉ w.asIdeal :=
  w.adicAbv_coe_eq_one_iff (K := L) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) r

theorem core_norm_le_one_iff_valuation_le_one (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Core.adic_abv_on_spectrum w x ≤ 1 ↔ w.valuation L x ≤ 1 := by
  rw [Core.adic_abv_on_spectrum, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem core_map_mul (w : HeightOneSpectrum (𝓞 L)) (x y : L) :
    Core.adic_abv_on_spectrum w (x * y) = Core.adic_abv_on_spectrum w x * Core.adic_abv_on_spectrum w y := map_mul _ _ _

theorem inertia_element_decreases_core (w : HeightOneSpectrum (𝓞 L)) (σ : Gal(L/ℚ))
    (hσ : σ ∈ Ideal.inertia Gal(L/ℚ) w.asIdeal) (a : L) (ha : Core.adic_abv_on_spectrum w a ≤ 1) :
    Core.adic_abv_on_spectrum w (σ a - a) < 1 := by
  have ratio_le_sum_cross : w.valuation L a ≤ 1 := (core_norm_le_one_iff_valuation_le_one w a).1 ha
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (v := w) (x := a) ratio_le_sum_cross
  have opaque_X_property_from_group_data : ∀ x : 𝓞 L, σ • x - x ∈ w.asIdeal := hσ
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have theorem_aux : σ • (d : 𝓞 L) ∉ w.asIdeal := by
    intro h
    apply hd
    have := w.asIdeal.sub_mem h (opaque_X_property_from_group_data d)
    simpa using this
  have hnum : (σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) ∈ w.asIdeal := by
    have e : (σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) =
        (σ • n - n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L) - d) := by ring
    rw [e]
    exact w.asIdeal.sub_mem (w.asIdeal.mul_mem_right _ (opaque_X_property_from_group_data n)) (w.asIdeal.mul_mem_left _ (opaque_X_property_from_group_data d))
  have h_not_diff : a * ((d : 𝓞 L) : L) = ((n : 𝓞 L) : L) := hnd
  have hsnd : σ a * σ ((d : 𝓞 L) : L) = σ ((n : 𝓞 L) : L) := by
    rw [← map_mul, h_not_diff]
  have key : (σ a - a) * (((σ • (d : 𝓞 L) : 𝓞 L) : L) * ((d : 𝓞 L) : L)) =
      (((σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) : 𝓞 L) : L) := by
    push_cast
    simp only [AlgEquiv.smul_def]
    linear_combination ((d : 𝓞 L) : L) * hsnd - σ ((d : 𝓞 L) : L) * h_not_diff
  have h1 := congrArg (Core.adic_abv_on_spectrum w) key
  rw [core_map_mul, core_map_mul, (core_eq_one_iff_not_in_ideal w _).2 theorem_aux, (core_eq_one_iff_not_in_ideal w _).2 hd,
    mul_one, mul_one] at h1
  rw [h1]
  exact (core_lt_one_iff_in_ideal w _).2 hnum

end Abs

theorem discr_div_preserved_under_ring_hom {E : Type} [Field E] [NumberField E] (lam : E) {L : Type} [Field L]
    [NumberField L] (ι : E →+* L) (p : ℤ) (h : p ∣ discr (adjoin_singleton_over_rat lam)) :
    p ∣ discr (IntermediateField.adjoin ℚ {ι lam}) := by
  have heq : IntermediateField.map ι.toRatAlgHom (adjoin_singleton_over_rat lam) = IntermediateField.adjoin ℚ {ι lam} := by
    rw [adjoin_singleton_over_rat, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have e : adjoin_singleton_over_rat lam ≃ₐ[ℚ] IntermediateField.adjoin ℚ {ι lam} :=
    ((adjoin_singleton_over_rat lam).equivMap ι.toRatAlgHom).trans (IntermediateField.equivOfEq heq)
  rwa [← discr_eq_discr_of_algEquiv _ e]

end elliptic_torsion_conjecture.F.inertia_and_core_valuation

namespace elliptic_torsion_conjecture.F

open NumberField IsDedekindDomain

theorem prime_discriminant_height_or_galois : prime_discriminant_height_or_galois_condition := by
  intro E _ _ lam L _ _ _ ι p hp hp2 hdvd
  have hd' := inertia_and_core_valuation.discr_div_preserved_under_ring_hom lam ι (p : ℤ) hdvd
  by_cases h1 : ∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
      (Core.adic_abv_on_spectrum v (ι lam) ≠ 1 ∨ Core.adic_abv_on_spectrum v (1 - ι lam) ≠ 1)
  · exact Or.inl h1
  right
  simp only [not_exists, not_and, not_or, not_not] at h1
  obtain ⟨Q, h_witness_exists_2, hpQ, τ, hτ, kernel_nonzero⟩ := inertia_and_core_valuation.discr_div_implies_nontrivial_inertia (ι lam) p hp hd'
  have hp0 : (p : 𝓞 L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_log_height_nonneg_2 : Q ≠ ⊥ := fun h => hp0 (by rw [h, Ideal.mem_bot] at hpQ; exact hpQ)
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, h_witness_exists_2.isPrime, h_log_height_nonneg_2⟩
  have h2 : Core.adic_abv_on_spectrum w (2 : L) = 1 := by
    have e2 : ((2 : 𝓞 L) : L) = (2 : L) := rfl
    rw [← e2, inertia_and_core_valuation.core_eq_one_iff_not_in_ideal]
    intro q_pow_ten_ge_two
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hpk : ((p : ℕ) : 𝓞 L) = 2 * (k : 𝓞 L) + 1 := by rw [hk]; push_cast; ring
    have h_q_ge_one : (1 : 𝓞 L) ∈ Q := by
      have := Q.sub_mem hpQ (Q.mul_mem_right (k : 𝓞 L) q_pow_ten_ge_two)
      rwa [hpk, add_sub_cancel_left] at this
    exact h_witness_exists_2.ne_top ((Ideal.eq_top_iff_one Q).2 h_q_ge_one)
  refine ⟨τ.toRingEquiv, kernel_nonzero, w, hpQ, ⟨h2, (h1 w hpQ).1, (h1 w hpQ).2, ?_⟩, fun a ha => ?_⟩
  · exact inertia_and_core_valuation.inertia_element_decreases_core w τ hτ (ι lam) (h1 w hpQ).1.le
  · exact inertia_and_core_valuation.inertia_element_decreases_core w τ hτ a ha

end elliptic_torsion_conjecture.F
