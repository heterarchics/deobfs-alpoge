import Proofs.algebraic_extension_transfer
import Proofs.valuation_adjoin_integrality
import Proofs.valuation_subring_integrality

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth.flattening_exists
open MvPolynomial IntermediateField bounded_height_and_index
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

theorem prime_ideal_extends_to_valuation_subring (A : Subring Ω) (Q : Ideal A) [Q.IsPrime] : ∃ O' : ValuationSubring Ω, (∀ a ∈ A, a ∈ O') ∧
    ∀ a : A, O'.valuation (a : Ω) < 1 ↔ a ∈ Q := by
  let K := AlgebraicClosure (FractionRing (A ⧸ Q))
  obtain ⟨O', h1, ξ, h2, h3⟩ := valuation_subring_extension_alg_closed A (((algebraMap (FractionRing (A ⧸ Q)) K).comp
    (algebraMap (A ⧸ Q) _)).comp (Ideal.Quotient.mk Q))
  refine ⟨O', h1, fun a => (h3 ⟨a, h1 a.2⟩).symm.trans ?_⟩
  rw [h2, RingHom.comp_apply, RingHom.comp_apply, map_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

theorem ring_hom_pullback_prime_ideal {A : Type} [CommRing A] (f : A →+* Ω) (h : ∀ a, f a ∈ O) :
    ∃ P : Ideal A, P.IsPrime ∧ ∀ a, a ∈ P ↔ O.valuation (f a) < 1 :=
  ⟨(IsLocalRing.maximalIdeal O).comap (f.codRestrict O h), Ideal.comap_isPrime _ _,
    fun a => O.valuation_lt_one_iff ⟨f a, h a⟩⟩

theorem integral_element_preserved_by_ring_endomorphism {A : Type} [CommRing A] [Algebra A Ω] (ρ : Ω →+* Ω) (h : ∀ a, ρ (algebraMap A Ω a) ∈ O) {b : Ω}
    (hb : IsIntegral A b) : ρ b ∈ O := by
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hb.map_of_comp_eq ((ρ.comp (algebraMap A Ω)).codRestrict O h) ρ rfl)
  exact (show (c : Ω) = ρ b from hc) ▸ c.2

theorem gt_implies_trivial_gt [IsAlgClosed Ω] (R : Subalgebra k Ω) (hR : IsIntegrallyClosed R) (ha : Algebra.IsAlgebraic R Ω)
    (hV : ∀ a ∈ R, a ∈ V) (hO : ∀ a ∈ R, a ∈ O) (h : ∀ a ∈ R, V.valuation a < 1 → O.valuation a < 1) :
    ∃ τ : Ω ≃ₐ[k] Ω, (∀ a ∈ R, τ a = a) ∧ ∀ a, IsIntegral R a → V.valuation a < 1 → O.valuation (τ a) < 1 := by
  obtain ⟨ι, t, rfl⟩ : ∃ (ι : Type) (t : ι → Ω), m_theorem k t = R :=
    ⟨R, Subtype.val, (congrArg (Algebra.adjoin k) Subtype.range_coe).trans (Algebra.adjoin_eq R)⟩
  obtain ⟨P, h1, h2⟩ := ring_hom_pullback_prime_ideal (O := V) (integralClosure (m_theorem k t) Ω).val.toRingHom
    fun b => integral_element_preserved_by_ring_endomorphism (RingHom.id Ω) (fun a => hV _ a.2) b.2
  obtain ⟨q, h3, h4⟩ := ring_hom_pullback_prime_ideal (O := O) (m_theorem k t).val.toRingHom fun a => hO _ a.2
  obtain ⟨Q, h5, reduction_coordinate_height_dichotomy, h7⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q P
    fun a ha => (h4 a).2 (h a a.2 ((h2 _).1 ha))
  obtain ⟨O', z_sub_x_ne_zero, h_sub_ne_zero⟩ := @prime_ideal_extends_to_valuation_subring Ω _ (integralClosure (m_theorem k t) Ω).toSubring Q reduction_coordinate_height_dichotomy
  obtain ⟨D, -, hD⟩ := ring_hom_pullback_prime_ideal (O := O) (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom
    fun P => hO _ (aeval_in_adjoin_valuation_adjoin_integrality_automorphism_3 t P)
  have ht : ∀ i, t i ∈ m_theorem k t := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  obtain ⟨τ, a1, a2⟩ := valuation_subring_equivalence_via_prime (O := O) (O' := O') (D := D) ⟨fun a => isAlgebraic_adjoin_iff.2 (ha.1 a)⟩ hR
    ⟨fun c => hO _ ((m_theorem k t).algebraMap_mem c), fun i => hO _ (ht i), hD⟩
    ⟨fun c => z_sub_x_ne_zero _ (adjoin_elements_integral_valuation_adjoin_integrality_automorphism ((m_theorem k t).algebraMap_mem c)), fun i => z_sub_x_ne_zero _ (adjoin_elements_integral_valuation_adjoin_integrality_automorphism (ht i)), fun P =>
      (hD P).trans ((h4 ⟨_, aeval_in_adjoin_valuation_adjoin_integrality_automorphism_3 t P⟩).symm.trans (h7 ▸ (h_sub_ne_zero ⟨_, aeval_is_integral_valuation_adjoin_integrality_automorphism t P⟩).symm))⟩
  exact ⟨τ, fun a ha => fixes_adjoin_pointwise a1 (algebra_adjoin_le_adjoin _ _ ha), fun a ha h' =>
    (a2 a ha).1 ((h_sub_ne_zero ⟨a, ha⟩).2 (h5 ((h2 ⟨a, ha⟩).2 h')))⟩

theorem exists_integral_scaling_element_galois_automorphism_kernel_invariance (R : Subalgebra k Ω) (hR : ∀ a, a ∈ R ↔ a ∈ E ∧ a ∈ V) {a : Ω} (ha : a ∈ V) (ha' : IsAlgebraic E a) :
    ∃ s, V.valuation s = 1 ∧ IsIntegral R s ∧ IsIntegral R (s * a) := by
  classical
  by_cases h0 : a = 0
  · exact ⟨1, by simp, isIntegral_one, by rw [h0, mul_zero]; exact isIntegral_zero⟩
  obtain ⟨p, hp, h1⟩ := ha'
  obtain ⟨i₀, h2, h3⟩ := (Finset.range (p.natDegree + 1)).exists_max_image (fun i => V.valuation (p.coeff i : Ω))
    ⟨0, by simp⟩
  have h4 : 0 < V.valuation (p.coeff i₀ : Ω) := lt_of_lt_of_le ((Valuation.pos_iff _).2 fun h =>
    hp (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))) (h3 p.natDegree (by simp))
  let c : ℕ → Ω := fun i => p.coeff i / p.coeff i₀
  have h5 : ∀ i < p.natDegree + 1, V.valuation (c i) ≤ 1 := fun i hi => by
    rw [map_div₀, div_le_one₀ h4]; exact h3 i (Finset.mem_range.2 hi)
  have reduction_coordinate_height_dichotomy : ∀ i < p.natDegree + 1, c i ∈ R := fun i hi =>
    (hR _).2 ⟨div_mem (p.coeff i).2 (p.coeff i₀).2, (V.valuation_le_one_iff _).1 (h5 i hi)⟩
  have h7 : ∑ i ∈ Finset.range (p.natDegree + 1), c i * a ^ i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at h1
    rw [← zero_div (p.coeff i₀ : Ω), ← h1, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  obtain ⟨j, z_sub_x_ne_zero, h_sub_ne_zero⟩ := ((Finset.range (p.natDegree + 1)).filter fun i => V.valuation (c i) = 1).exists_max_image id
    ⟨i₀, Finset.mem_filter.2 ⟨h2, by rw [map_div₀, div_self h4.ne']⟩⟩
  simp only [Finset.mem_filter, Finset.mem_range, id] at z_sub_x_ne_zero h_sub_ne_zero
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_lt z_sub_x_ne_zero.1
  rw [hM, add_assoc, Finset.sum_range_add] at h7
  set s := ∑ i ∈ Finset.range (M + 1), c (j + i) * a ^ i with hs
  have a1 : s * a = -∑ i ∈ Finset.range j, c i * a⁻¹ ^ (j - (i + 1)) := by
    refine mul_left_cancel₀ (pow_ne_zero j h0) ?_
    have box_power : a ^ j * s = ∑ i ∈ Finset.range (M + 1), c (j + i) * a ^ (j + i) := by
      rw [hs, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [← mul_assoc, box_power, eq_neg_of_add_eq_zero_right h7, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, neg_inj]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hi)
    rw [Nat.add_sub_cancel_left, inv_pow, Nat.succ_eq_add_one]
    field_simp
    ring
  have a2 : ∀ W : ValuationSubring Ω, (∀ x ∈ R, x ∈ W) → s ∈ W ∧ s * a ∈ W := fun W hW => by
    rcases W.mem_or_inv_mem a with h | h
    · have : s ∈ W := sum_mem fun i hi =>
        mul_mem (hW _ (reduction_coordinate_height_dichotomy _ (by have := Finset.mem_range.1 hi; omega))) (pow_mem h _)
      exact ⟨this, mul_mem this h⟩
    · have : s * a ∈ W := a1 ▸ neg_mem (sum_mem fun i hi =>
        mul_mem (hW _ (reduction_coordinate_height_dichotomy _ (by have := Finset.mem_range.1 hi; omega))) (pow_mem h _))
      exact ⟨mul_inv_cancel_right₀ h0 s ▸ mul_mem this h, this⟩
  refine ⟨s, ?_, compatible_tau_lie.integral_criterion_valuation_subrings R fun W _ hW => (a2 W hW).1, compatible_tau_lie.integral_criterion_valuation_subrings R fun W _ hW => (a2 W hW).2⟩
  rw [hs, Finset.sum_range_succ', pow_zero, mul_one, add_zero, V.valuation.map_add_eq_of_lt_right, z_sub_x_ne_zero.2]
  rw [z_sub_x_ne_zero.2]
  refine V.valuation.map_sum_lt one_ne_zero fun i hi => ?_
  have box_power : j + (i + 1) < p.natDegree + 1 := by have := Finset.mem_range.1 hi; omega
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le (lt_of_le_of_ne (h5 _ box_power) fun h => by have := h_sub_ne_zero _ ⟨box_power, h⟩; omega)
    ((V.valuation_le_one_iff _).2 (pow_mem ha _))

theorem extend_integral_closure_equiv_alg_closed [IsAlgClosed Ω] (hV : Over k V) (hE : Algebra.IsAlgebraic E Ω) (ρ : Ω ≃ₐ[k] Ω)
    (h : ∀ a ∈ E, a ∈ V → V.valuation (ρ a - a) < 1) :
    ∃ η : Ω ≃ₐ[k] Ω, (∀ a ∈ E, η a = a) ∧ ∀ a ∈ V, V.valuation (ρ (η a) - a) < 1 := by
  let R : Subalgebra k Ω := { E.toSubring ⊓ V.toSubring with algebraMap_mem' := fun c => ⟨E.algebraMap_mem c, hV c⟩ }
  have hf : ∀ a ∈ V, _ := fun a ha => exists_integral_scaling_element_galois_automorphism_kernel_invariance (V := V) R (fun _ => Iff.rfl) ha (hE.1 a)
  have h1 : ∀ b, IsIntegral R b → b ∈ V := fun b hb => integral_element_preserved_by_ring_endomorphism (RingHom.id Ω) (fun a => a.2.2) hb
  have h2 : ∀ b, IsIntegral R b → ρ b ∈ V := fun b hb => integral_element_preserved_by_ring_endomorphism (ρ : Ω →+* Ω) (fun a => by
    have := add_mem ((V.valuation_le_one_iff _).1 (h a a.2.1 a.2.2).le) a.2.2
    rwa [sub_add_cancel] at this) hb
  haveI : IsIntegrallyClosed R.toSubring := integrally_closed_from_subalgebra_intermediate_field R E (fun x hx => hx.1) fun x hx hi => ⟨hx, h1 x hi⟩
  have h3 : ∀ a ∈ V, IsAlgebraic R a := fun a ha => by
    obtain ⟨s, a1, a2, a3⟩ := hf a ha
    have a_le_t_minus_invR_times_J_with_Q : s ≠ 0 := fun h => by simp [h] at a1
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero a_le_t_minus_invR_times_J_with_Q) a2.isAlgebraic a3.isAlgebraic
  haveI : Algebra.IsAlgebraic R.toSubring Ω := ⟨fun a => (V.mem_or_inv_mem a).elim (h3 a)
    fun h => IsAlgebraic.inv_iff.1 (h3 _ h)⟩
  have h4 : ∀ x y : V, IsLocalRing.residue V x = IsLocalRing.residue V y ↔ V.valuation ((x : Ω) - y) < 1 :=
    fun x y => by rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]; rfl
  obtain ⟨τ, hτ⟩ := conj R.toSubring ((IsLocalRing.residue V).comp (((ρ : Ω →+* Ω).comp
      (integralClosure R.toSubring Ω).val.toRingHom).codRestrict V fun b => h2 _ b.2))
    ((IsLocalRing.residue V).comp ((integralClosure R.toSubring Ω).val.toRingHom.codRestrict V fun b => h1 _ b.2))
    fun a => (h4 _ _).2 (h a a.2.1 a.2.2)
  have h5 : ∀ b, IsIntegral R b → V.valuation (ρ (τ b) - b) < 1 := fun b hb =>
    (h4 _ _).1 (hτ ⟨b, hb⟩ ⟨τ b, IsIntegral.map (R := R.toSubring) τ hb⟩ rfl).symm
  refine ⟨{ (τ : Ω ≃+* Ω) with commutes' := fun c => τ.commutes ⟨_, R.algebraMap_mem c⟩ }, fun a ha => ?_,
    fun b hb => ?_⟩
  · show τ a = a
    rcases V.mem_or_inv_mem a with h | h
    · exact τ.commutes ⟨a, ha, h⟩
    · exact inv_injective ((map_inv₀ τ a).symm.trans (τ.commutes ⟨a⁻¹, E.inv_mem ha, h⟩))
  · show V.valuation (ρ (τ b) - b) < 1
    obtain ⟨s, a1, a2, a3⟩ := hf b hb
    have z_sub_x_ne_zero := h5 s a2
    have h_sub_ne_zero : V.valuation (ρ (τ s)) = 1 := by
      rw [← a1]; exact V.valuation.map_eq_of_sub_lt (a1 ▸ z_sub_x_ne_zero)
    have : ρ (τ s) * (ρ (τ b) - b) = (ρ (τ (s * b)) - s * b) - (ρ (τ s) - s) * b := by rw [map_mul, map_mul]; ring
    rw [← one_mul (V.valuation _), ← h_sub_ne_zero, ← map_mul, this, h_sub_ne_zero]
    refine V.valuation.map_sub_lt (h5 _ a3) ?_
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le z_sub_x_ne_zero ((V.valuation_le_one_iff b).2 hb)

theorem algebraic_independent_subset_from_integral {κ : Type} [Field κ] (R : Subring κ) {x : Fin m → κ} (t : ι → κ)
    (h1 : AlgebraicIndependent R x) (h : ∀ a, IsIntegral (Algebra.adjoin R (Set.range t)) (x a)) :
    ∃ s : Fin m → ι, AlgebraicIndependent R (t ∘ s) := by
  haveI : FaithfulSMul R κ := (faithfulSMul_iff_algebraMap_injective R κ).2 Subtype.val_injective
  have h2 : Set.range x ⊆ (AlgebraicIndependent.matroid R κ).closure (Set.range t) := by
    rintro _ ⟨a, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (h a).isAlgebraic
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid R κ).exists_isBasis' (Set.range t)
  have h3 := Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid R κ) h1.to_subtype_range h2
  rw [Matroid.eRk_closure_eq, ← hB.encard_eq_eRk] at h3
  obtain ⟨f, hf, hf'⟩ := (Set.finite_range _).exists_injOn_of_encard_le h3
  choose s hs using fun a : Fin m => hB.subset (hf ⟨a, rfl⟩)
  have h4 : AlgebraicIndependent R fun b : B => (b : κ) := hB.indep
  have h5 := h4.comp (fun a : Fin m => ⟨f _, hf ⟨a, rfl⟩⟩) fun a b hab =>
    h1.injective (hf' ⟨a, rfl⟩ ⟨b, rfl⟩ (congrArg Subtype.val hab))
  exact ⟨s, (funext hs : t ∘ s = _) ▸ h5⟩

theorem coeff_in_W_of_sum_mem (hV : Over k V) {w : Fin m → Ω} (hw : valuation_congruence_condition_reduction_valuation_roth V E w) {x : ι → Ω} (hx : ∀ i, x i ∈ V)
    (hi : ∀ a, IsIntegral (m_theorem k x) (w a)) : ∃ u : Fin m → ι, valuation_congruence_condition_reduction_valuation_roth V E (x ∘ u) := by
  let e : V.comap (algebraMap E Ω) →+* V :=
    ((algebraMap E Ω).comp (V.comap (algebraMap E Ω)).subtype).codRestrict V fun c => c.2
  let R := ((IsLocalRing.residue V).comp e).range
  let h_flat_case_cond : ι → V := fun i => ⟨x i, hx i⟩
  let mem_valuation_subring : Fin m → V := fun a => ⟨w a, integral_element_in_valuation_subring_derivation_conductor_valuation hV hx (hi a)⟩
  let tb := fun i => IsLocalRing.residue V (h_flat_case_cond i)
  have h1 : AlgebraicIndependent R fun a => IsLocalRing.residue V (mem_valuation_subring a) := (algebraic_independent_residue_equiv E V e (fun _ => rfl) mem_valuation_subring).1 hw
  obtain ⟨s, hs⟩ := algebraic_independent_subset_from_integral R tb h1 fun a => by
    obtain ⟨p, hp, hp'⟩ := hi a
    let g : m_theorem k x →+* V := (m_theorem k x).val.toRingHom.codRestrict V fun c => integral_element_in_valuation_subring_derivation_conductor_valuation hV hx (adjoin_elements_integral_valuation_adjoin_integrality_automorphism c.2)
    have hg : ∀ c, ((IsLocalRing.residue V).comp g) c ∈ Algebra.adjoin R (Set.range tb) := by
      rintro ⟨c, hc⟩
      refine Algebra.adjoin_induction (p := fun c hc => ((IsLocalRing.residue V).comp g) ⟨c, hc⟩ ∈
        Algebra.adjoin R (Set.range tb)) ?_ ?_ ?_ ?_ hc
      · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
      · exact fun c => Subalgebra.algebraMap_mem _ (⟨_, ⟨algebraMap k E c, hV c⟩, rfl⟩ : R)
      · exact fun a b ha hb h1 h2 => (map_add ((IsLocalRing.residue V).comp g) ⟨a, ha⟩ ⟨b, hb⟩).symm ▸ add_mem h1 h2
      · exact fun a b ha hb h1 h2 => (map_mul ((IsLocalRing.residue V).comp g) ⟨a, ha⟩ ⟨b, hb⟩).symm ▸ mul_mem h1 h2
    have h3 : p.eval₂ g (mem_valuation_subring a) = 0 := Subtype.ext ((Polynomial.hom_eval₂ p g V.subtype (mem_valuation_subring a)).trans hp')
    refine ⟨p.map (((IsLocalRing.residue V).comp g).codRestrict _ hg), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ p g (IsLocalRing.residue V) (mem_valuation_subring a)).symm.trans (by rw [h3, map_zero])
  exact ⟨s, (algebraic_independent_residue_equiv E V e (fun _ => rfl) (h_flat_case_cond ∘ s)).2 hs⟩

theorem aeval_in_subring_galois_automorphism_kernel_invariance (A : Subring Ω) {w : ι → Ω} (hw : ∀ i, w i ∈ A) {P : MvPolynomial ι E}
    (hP : ∀ α, (P.coeff α : Ω) ∈ A) : aeval w P ∈ A := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun α _ => mul_mem (hP α) (prod_mem fun i _ => pow_mem (hw i) _)

theorem factor_aeval_with_unit_valuation {w : ι → Ω} (hw : valuation_congruence_condition_reduction_valuation_roth V E w) (hw' : ∀ a, w a ∈ V) (P : MvPolynomial ι E) :
    ∃ (c : E) (Q : MvPolynomial ι E), (∀ α, (Q.coeff α : Ω) ∈ V) ∧ V.valuation (aeval w Q) = 1 ∧
      aeval w P = c * aeval w Q := by
  classical
  by_cases h : P = 0
  · refine ⟨0, 1, fun α => ?_, by simp, by simp [h]⟩
    rw [coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  obtain ⟨α, h1, h2⟩ := P.support.exists_max_image (fun α => V.valuation (P.coeff α : Ω)) (support_nonempty.2 h)
  have h3 : P.coeff α ≠ 0 := mem_support_iff.1 h1
  have h_g3_fixed : (P.coeff α : Ω) ≠ 0 := fun h => h3 (Subtype.ext h)
  have h4 : ∀ β, ((C (P.coeff α)⁻¹ * P).coeff β : Ω) ∈ V := fun β => by
    rw [coeff_C_mul, ← V.valuation_le_one_iff]
    push_cast
    rw [map_mul, map_inv₀, inv_mul_le_one₀ ((Valuation.pos_iff _).2 h_g3_fixed)]
    by_cases hβ : β ∈ P.support
    · exact h2 β hβ
    · simp [notMem_support_iff.1 hβ]
  refine ⟨P.coeff α, _, h4, le_antisymm ((V.valuation_le_one_iff _).2 (aeval_in_subring_galois_automorphism_kernel_invariance V.toSubring hw' h4))
    (not_lt.1 fun h5 => ?_), ?_⟩
  · have := hw _ h4 h5 α
    rw [coeff_C_mul, inv_mul_cancel₀ h3] at this
    simp at this
  · rw [map_mul, algHom_C, map_inv₀, IntermediateField.algebraMap_apply, mul_inv_cancel_left₀ h_g3_fixed]

theorem element_as_scalar_times_unit_ratio {w : ι → Ω} (hw : valuation_congruence_condition_reduction_valuation_roth V E w) (hw' : ∀ a, w a ∈ V) {a : Ω}
    (ha : a ∈ (E ⊔ fderiv_comp_T_n k w : IntermediateField k Ω)) : ∃ c ∈ E, ∃ P Q : MvPolynomial ι E,
      (∀ α, (P.coeff α : Ω) ∈ V) ∧ (∀ α, (Q.coeff α : Ω) ∈ V) ∧ V.valuation (aeval w Q) = 1 ∧
      a = c * (aeval w P * (aeval w Q)⁻¹) ∧ V.valuation a = V.valuation c := by
  have h1 : (E ⊔ fderiv_comp_T_n k w : IntermediateField k Ω) ≤ (adjoin E (Set.range w)).restrictScalars k :=
    sup_le (fun x hx => (adjoin E (Set.range w)).algebraMap_mem ⟨x, hx⟩) (adjoin_mono_base E _)
  obtain ⟨P, Q, h2⟩ := (mem_adjoin_range_iff E w a).1 (h1 ha)
  obtain ⟨c, P', a1, a2, a3⟩ := factor_aeval_with_unit_valuation hw hw' P
  obtain ⟨c', Q', box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := factor_aeval_with_unit_valuation hw hw' Q
  have h3 : a = (c / c' : Ω) * (aeval w P' * (aeval w Q')⁻¹) := by rw [h2, a3, card_le_two_pow_threshold]; ring
  exact ⟨c / c', div_mem c.2 c'.2, P', Q', a1, box_power, box_scalar_multiple, h3, by
    rw [h3, map_mul, map_mul, map_inv₀, a2, box_scalar_multiple, inv_one, mul_one, mul_one]⟩

theorem valuation_realized_by_algebraic_element [IsAlgClosed E] {w : ι → Ω} (hw : valuation_congruence_condition_reduction_valuation_roth V E w) (hw' : ∀ a, w a ∈ V)
    (ha : Algebra.IsAlgebraic (E ⊔ fderiv_comp_T_n k w : IntermediateField k Ω) Ω) (a : Ω) :
    ∃ θ ∈ E, V.valuation a = V.valuation θ := by
  classical
  by_cases h0 : a = 0
  · exact ⟨0, zero_mem _, by rw [h0]⟩
  obtain ⟨p, hp, h1⟩ := ha.1 a
  have key : ∀ i j, i < j → V.valuation ((p.coeff j : Ω) * a ^ j) ≠ 0 →
      V.valuation ((p.coeff i : Ω) * a ^ i) = V.valuation ((p.coeff j : Ω) * a ^ j) →
      ∃ θ ∈ E, V.valuation a = V.valuation θ := fun i j hij h2 h3 => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    obtain ⟨c, hc, -, -, -, -, -, -, h4⟩ := element_as_scalar_times_unit_ratio hw hw' (div_mem (p.coeff i).2 (p.coeff (i + d + 1)).2)
    obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hc⟩ : E) d.succ_pos
    refine ⟨θ, θ.2, (pow_left_inj₀ (by simp) (by simp) d.succ_ne_zero).1 ?_⟩
    rw [map_mul] at h2
    rw [← map_pow _ (θ : Ω), show (θ : Ω) ^ d.succ = c from congrArg Subtype.val hθ, ← h4, map_div₀,
      eq_div_iff (left_ne_zero_of_mul h2)]
    refine mul_right_cancel₀ ((Valuation.ne_zero_iff V.valuation).2 (pow_ne_zero i h0)) ?_
    rw [← map_mul _ _ (a ^ i), h3, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    rw [Nat.succ_eq_add_one]; ring
  obtain ⟨i, h2, h3⟩ := p.support.exists_max_image (fun i => V.valuation ((p.coeff i : Ω) * a ^ i))
    (Polynomial.support_nonempty.2 hp)
  have h4 : V.valuation ((p.coeff i : Ω) * a ^ i) ≠ 0 := (Valuation.ne_zero_iff _).2
    (mul_ne_zero (fun h => Polynomial.mem_support_iff.1 h2 (Subtype.ext h)) (pow_ne_zero _ h0))
  by_contra hc
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, ← Finset.add_sum_erase _ _ h2] at h1
  have h5 := V.valuation.map_sum_lt (s := p.support.erase i) (f := fun j => (p.coeff j : Ω) * a ^ j) h4
    fun j hj => lt_of_le_of_ne (h3 j (Finset.mem_of_mem_erase hj)) fun h => by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with reduction_coordinate_height_dichotomy | reduction_coordinate_height_dichotomy
      · exact hc (key j i reduction_coordinate_height_dichotomy h4 h)
      · exact hc (key i j reduction_coordinate_height_dichotomy (h ▸ h4) h.symm)
  rw [show ∑ j ∈ p.support.erase i, (p.coeff j : Ω) * a ^ j = -((p.coeff i : Ω) * a ^ i) from
    eq_neg_of_add_eq_zero_right h1, Valuation.map_neg] at h5
  exact lt_irrefl _ h5

theorem automorphism_preserves_valuation_on_adjoined_field {w : ι → Ω} (hw : valuation_congruence_condition_reduction_valuation_roth V E w) (hw' : ∀ a, w a ∈ V) (ρ : Ω ≃ₐ[k] Ω) (hρ : ∀ a ∈ E, ρ a = a)
    (h : ∀ i, V.valuation (ρ (w i) - w i) < 1) :
    ∀ a ∈ (E ⊔ fderiv_comp_T_n k w : IntermediateField k Ω), a ∈ V → V.valuation (ρ a - a) < 1 := by
  let A : Subring Ω :=
    { carrier := {a | a ∈ V ∧ V.valuation (ρ a - a) < 1}
      zero_mem' := ⟨zero_mem _, by simp⟩
      one_mem' := ⟨one_mem _, by simp⟩
      neg_mem' := fun {a} ha => ⟨neg_mem ha.1, by rw [map_neg, neg_sub_neg, Valuation.map_sub_swap]; exact ha.2⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by
        rw [map_add, add_sub_add_comm]; exact V.valuation.map_add_lt ha.2 hb.2⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [map_mul, show ∀ x y z w : Ω, x * y - z * w = (x - z) * (y - w) + ((x - z) * w + (y - w) * z) from
          fun _ _ _ _ => by ring]
        refine V.valuation.map_add_lt ?_ (V.valuation.map_add_lt ?_ ?_) <;> rw [map_mul]
        · exact mul_lt_one_of_lt_of_le ha.2 hb.2.le
        · exact mul_lt_one_of_lt_of_le ha.2 ((V.valuation_le_one_iff _).2 hb.1)
        · exact mul_lt_one_of_lt_of_le hb.2 ((V.valuation_le_one_iff _).2 ha.1)⟩ }
  have h1 : ∀ c ∈ E, c ∈ V → c ∈ A := fun c hc hc' => ⟨hc', by simp [hρ c hc]⟩
  have h2 : ∀ b ∈ A, V.valuation b = 1 → b⁻¹ ∈ A := fun b hb hb' => by
    have h3 : V.valuation (ρ b) = 1 := by rw [← hb']; exact V.valuation.map_eq_of_sub_lt (hb' ▸ hb.2)
    have h4 : b ≠ 0 := fun h => by simp [h] at hb'
    refine ⟨by rw [← V.valuation_le_one_iff, map_inv₀, hb', inv_one], ?_⟩
    rw [map_inv₀, inv_sub_inv ((map_ne_zero ρ).2 h4) h4, map_div₀, map_mul, h3, hb', mul_one, div_one,
      Valuation.map_sub_swap]
    exact hb.2
  intro a ha ha'
  obtain ⟨c, hc, P, Q, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := element_as_scalar_times_unit_ratio hw hw' ha
  have h3 : ∀ P : MvPolynomial ι E, (∀ α, (P.coeff α : Ω) ∈ V) → aeval w P ∈ A := fun P hP =>
    aeval_in_subring_galois_automorphism_kernel_invariance A (fun i => ⟨hw' i, h i⟩) fun α => h1 _ (P.coeff α).2 (hP α)
  rw [← V.valuation_le_one_iff, iterated_double_bound_ackermann_five, V.valuation_le_one_iff] at ha'
  exact (show a ∈ A from a_le_t_minus_invR_times_J_with_Q ▸ mul_mem (h1 c hc ha') (mul_mem (h3 P a1) (h2 _ (h3 Q a2) a3))).2

theorem fixed_point_of_contractive_automorphism (hV : Over k V) (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ a, a ≠ 0 → V.valuation (τ a - a) < V.valuation a) {x : Ω} {r : ℕ}
    (hr : (r : k) ≠ 0) (hx : (τ ^ r) x = x) : τ x = x := by
  by_contra h
  have h0 : V.valuation (τ x - x) ≠ 0 := (Valuation.ne_zero_iff _).2 (sub_ne_zero.2 h)
  have h1 : ∀ i : ℕ, V.valuation ((τ ^ i) (τ x - x) - (τ x - x)) < V.valuation (τ x - x) := fun i => by
    induction i with
    | zero => rw [pow_zero, AlgEquiv.one_apply, sub_self, map_zero]; exact zero_lt_iff.2 h0
    | succ i ih =>
      have h2 := V.valuation.map_eq_of_sub_lt ih
      have h3 := hτ ((τ ^ i) (τ x - x)) ((Valuation.ne_zero_iff _).1 (h2 ▸ h0))
      have h4 := V.valuation.map_add_lt (h2 ▸ h3) ih
      rwa [sub_add_sub_cancel, ← AlgEquiv.mul_apply, ← pow_succ'] at h4
  have h2 := V.valuation.map_sum_lt (s := Finset.range r) h0 fun i _ => h1 i
  have h3 : ∑ i ∈ Finset.range r, (τ ^ i) (τ x - x) = 0 := by
    have := Finset.sum_range_sub (fun i => (τ ^ i) x) r
    rw [hx, pow_zero, AlgEquiv.one_apply, sub_self] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [map_sub, pow_succ, AlgEquiv.mul_apply]
  rw [Finset.sum_sub_distrib, h3, zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  refine absurd h2 (not_lt.2 ?_)
  have h4 : τ x - x = algebraMap k Ω (r : k)⁻¹ * (r * (τ x - x)) := by
    rw [← map_natCast (algebraMap k Ω), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul]
  conv_lhs => rw [h4, map_mul]
  exact mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hV _))


end
end reduction_valuation_roth.flattening_exists
