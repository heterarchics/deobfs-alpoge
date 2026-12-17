import Mathlib
import Proofs.weighted_norm_convergence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.B.good_configuration_one_point_action_gl_transform

noncomputable section

theorem ghost_is_polynomial_aeval {V : Type} (eisenstein_lambert_series : Finset V) (j : V) (hj : j ∉ eisenstein_lambert_series) (G : MvPolynomial V ℂ)
    (hG : G ∈ MvPolynomial.supported ℂ (insert j (↑eisenstein_lambert_series : Set V))) (h_min_spec : G ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial eisenstein_lambert_series ℂ), Q ≠ 0 ∧ Q.natDegree ≤ MvPolynomial.degreeOf j G ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j))
          (Q.map (φ.comp (MvPolynomial.rename (Subtype.val : eisenstein_lambert_series → V)).toRingHom)) = φ G := by
  classical
  let W := {v : V // v ≠ j}
  let e : Option W ≃ V := Equiv.optionSubtypeNe j
  let E : MvPolynomial V ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    (MvPolynomial.renameEquiv ℂ e.symm).trans (MvPolynomial.optionEquivLeft ℂ W)
  have den_inverse : E (MvPolynomial.X j) = Polynomial.X := by
    have h1 : e.symm j = none := e.symm_apply_eq.2 rfl
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h1,
      MvPolynomial.optionEquivLeft_X_none]
  let incl : eisenstein_lambert_series → W := fun i => ⟨i.1, fun h => hj (h ▸ i.2)⟩
  have h_incl_injective : Function.Injective incl := by
    intro a b h
    exact Subtype.ext (by simpa [incl] using congrArg Subtype.val h)
  have h_eisenstein_data : ∀ i : eisenstein_lambert_series, E (MvPolynomial.X i.1) = Polynomial.C (MvPolynomial.X (incl i)) := by
    intro i
    have kernel_nonzero : i.1 ≠ j := fun h => hj (h ▸ i.2)
    simp [E, e, Equiv.optionSubtypeNe_symm_of_ne kernel_nonzero, MvPolynomial.optionEquivLeft_X_some, incl]
  let ρ : MvPolynomial eisenstein_lambert_series ℂ →ₐ[ℂ] MvPolynomial W ℂ := MvPolynomial.rename incl
  let Φ : Polynomial (MvPolynomial eisenstein_lambert_series ℂ) →ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    Polynomial.mapAlgHom ρ
  have hmem : E G ∈ Φ.range := by
    have hle : MvPolynomial.supported ℂ (insert j (↑eisenstein_lambert_series : Set V)) ≤
        Φ.range.comap E.toAlgHom := by
      rw [MvPolynomial.supported_eq_adjoin_X, Algebra.adjoin_le_iff]
      rintro _ ⟨v, ratio_le_sum_cross, rfl⟩
      rcases ratio_le_sum_cross with rfl | ratio_le_sum_cross
      · exact ⟨Polynomial.X, by simp [Φ, den_inverse]⟩
      · refine ⟨Polynomial.C (MvPolynomial.X ⟨v, ratio_le_sum_cross⟩), ?_⟩
        have := h_eisenstein_data ⟨v, ratio_le_sum_cross⟩
        simp [Φ, ρ, this]
    exact hle hG
  obtain ⟨Q, hQ⟩ := hmem
  have map_q_eq_eg : Q.map ρ.toRingHom = E G := by
    rw [← hQ]; simp [Φ]
  have h_rename_injective : Function.Injective ρ.toRingHom := MvPolynomial.rename_injective incl h_incl_injective
  refine ⟨Q, ?_, ?_, ?_⟩
  · rintro rfl
    apply h_min_spec
    have : E G = 0 := by rw [← map_q_eq_eg]; simp
    simpa using this
  · rw [← Polynomial.natDegree_map_eq_of_injective h_rename_injective, map_q_eq_eg]
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.natDegree_optionEquivLeft]
    have h1 : (none : Option W) = e.symm j := (Equiv.optionSubtypeNe_symm_self j).symm
    rw [MvPolynomial.renameEquiv_apply, h1, MvPolynomial.degreeOf_rename_of_injective e.symm.injective]
  · intro B _ φ
    let ψ : Polynomial (MvPolynomial W ℂ) →+* B := φ.comp E.symm.toRingEquiv.toRingHom
    have hψ : ψ = Polynomial.eval₂RingHom (ψ.comp Polynomial.C) (φ (MvPolynomial.X j)) := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        simp [ψ, ← den_inverse]
    have hcomp : (ψ.comp Polynomial.C).comp ρ.toRingHom =
        φ.comp (MvPolynomial.rename (Subtype.val : eisenstein_lambert_series → V)).toRingHom := by
      have : (E.symm.toAlgHom.comp ((Polynomial.CAlgHom (R := ℂ)).comp ρ)) =
          MvPolynomial.rename (Subtype.val : eisenstein_lambert_series → V) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
        change E.symm _ = _
        rw [AlgEquiv.symm_apply_eq, h_eisenstein_data i]
        simp [ρ]
      have hC : ∀ p : ℂ, E.symm (Polynomial.C (MvPolynomial.C p)) = MvPolynomial.C p := by
        intro p
        rw [AlgEquiv.symm_apply_eq]
        simp [E, MvPolynomial.optionEquivLeft_C]
      ext p
      · simp only [RingHom.comp_apply]
        simp [ψ, ρ, hC]
      · simp only [RingHom.comp_apply]
        rw [← this]; simp [ψ]
    have key : φ G = ψ (Q.map ρ.toRingHom) := by
      rw [map_q_eq_eg]; simp [ψ]
    rw [key, hψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hcomp, Polynomial.eval_map]

abbrev slash_automatic_continuation_factor {V : Type} (eisenstein_lambert_series : Finset V) : Type := FractionRing (MvPolynomial eisenstein_lambert_series ℂ)

abbrev morphism_data_spectral_diophantine_framework {V : Type} (eisenstein_lambert_series : Finset V) : Type := AlgebraicClosure (slash_automatic_continuation_factor eisenstein_lambert_series)

theorem algMap_to_algebraicClosure_injective {V : Type} (eisenstein_lambert_series : Finset V) :
    Function.Injective (algebraMap (MvPolynomial eisenstein_lambert_series ℂ) (morphism_data_spectral_diophantine_framework eisenstein_lambert_series)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial eisenstein_lambert_series ℂ) (slash_automatic_continuation_factor eisenstein_lambert_series) (morphism_data_spectral_diophantine_framework eisenstein_lambert_series)]
  exact (algebraMap (slash_automatic_continuation_factor eisenstein_lambert_series) (morphism_data_spectral_diophantine_framework eisenstein_lambert_series)).injective.comp (IsFractionRing.injective _ _)


theorem alg_algebraic_extension_into_algClosed (R S M : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Field M] [IsAlgClosed M] [Algebra R M]
    (hS : Function.Injective (algebraMap R S)) (hM : Function.Injective (algebraMap R M))
    (halg : Algebra.IsAlgebraic R S) :
    ∃ ψ : S →ₐ[R] M, Function.Injective ψ := by
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hS
  haveI : Module.IsTorsionFree R M := Module.isTorsionFree_iff_algebraMap_injective.2 hM
  let alg_closed_lift : S →ₐ[R] M := IsAlgClosed.lift
  refine ⟨alg_closed_lift, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra kernel_nonzero
  have hc := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker alg_closed_lift) kernel_nonzero
    (RingHom.mem_ker.2 hx) (halg.isAlgebraic x)
  apply hc
  rw [eq_bot_iff]
  intro y hy
  rw [Ideal.mem_comap, RingHom.mem_ker] at hy
  have e1 : algebraMap R M y = 0 := by
    rw [← alg_closed_lift.commutes]; exact hy
  rw [Ideal.mem_bot]
  exact hM (by rw [e1, map_zero])

theorem surjective_mv_poly_alg_is_alg {V : Type} (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] (g : MvPolynomial V ℂ →+* S) (hg : Function.Surjective g)
    (hC : ∀ c : ℂ, ∃ r : R, algebraMap R S r = g (MvPolynomial.C c))
    (hX : ∀ v, IsAlgebraic R (g (MvPolynomial.X v))) : Algebra.IsAlgebraic R S := by
  constructor
  intro a
  obtain ⟨f, rfl⟩ := hg a
  have hf : g f ∈ Subalgebra.algebraicClosure R S := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨r, hr⟩ := hC c
      rw [← hr]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact mul_mem hp ((Subalgebra.mem_algebraicClosure _ _).2 (hX v))
  exact (Subalgebra.mem_algebraicClosure _ _).1 hf

theorem tensor_lift_to_omega {V : Type} (eisenstein_lambert_series : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ)
    (hG : ∀ j, j ∉ eisenstein_lambert_series → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑eisenstein_lambert_series : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ)
    (𝔭 : Ideal (MvPolynomial V ℂ)) (h_intro_var_16 : 𝔭 ∈ prime_avoidance_ideal_set eisenstein_lambert_series G) :
    ∃ ψ : MvPolynomial V ℂ →+* morphism_data_spectral_diophantine_framework eisenstein_lambert_series, RingHom.ker ψ = 𝔭 ∧
      ψ.comp (MvPolynomial.rename (Subtype.val : eisenstein_lambert_series → V)).toRingHom =
        algebraMap (MvPolynomial eisenstein_lambert_series ℂ) (morphism_data_spectral_diophantine_framework eisenstein_lambert_series) := by
  classical
  obtain ⟨hprime, h_prime_data, third_component_7⟩ := h_intro_var_16
  haveI := hprime
  letI : Algebra (MvPolynomial eisenstein_lambert_series ℂ) (MvPolynomial V ℂ ⧸ 𝔭) :=
    ((Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : eisenstein_lambert_series → V)).toRingHom).toAlgebra
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ p, algebraMap (MvPolynomial eisenstein_lambert_series ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p =
      Ideal.Quotient.mk 𝔭 (MvPolynomial.rename (Subtype.val : eisenstein_lambert_series → V) p) := fun p => rfl
  have inj : Function.Injective (algebraMap (MvPolynomial eisenstein_lambert_series ℂ) (MvPolynomial V ℂ ⧸ 𝔭)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Ideal.Quotient.eq_zero_iff_mem] at hp
    have hs : MvPolynomial.rename (Subtype.val : eisenstein_lambert_series → V) p ∈
        MvPolynomial.supported ℂ (↑eisenstein_lambert_series : Set V) := by
      rw [MvPolynomial.supported_eq_range_rename]; exact ⟨p, rfl⟩
    have h0 := third_component_7 _ hs hp
    exact MvPolynomial.rename_injective _ Subtype.val_injective (by rw [map_zero]; exact h0)
  have hX : ∀ v, IsAlgebraic (MvPolynomial eisenstein_lambert_series ℂ)
      (Ideal.Quotient.mk 𝔭 (MvPolynomial.X v : MvPolynomial V ℂ)) := by
    intro v
    by_cases ratio_le_sum_cross : v ∈ eisenstein_lambert_series
    · have e1 : Ideal.Quotient.mk 𝔭 (MvPolynomial.X v) =
          algebraMap (MvPolynomial eisenstein_lambert_series ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (MvPolynomial.X ⟨v, ratio_le_sum_cross⟩) := by
        rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
        exact (congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_X Subtype.val ⟨v, ratio_le_sum_cross⟩)).symm
      rw [e1]; exact isAlgebraic_algebraMap _
    · obtain ⟨h0, hs, -⟩ := hG v ratio_le_sum_cross
      obtain ⟨Q, h_log_height_nonneg_2, -, aeval_homogeneous_scaling_independence_valuation⟩ := ghost_is_polynomial_aeval eisenstein_lambert_series v ratio_le_sum_cross (G v) hs h0
      refine ⟨Q, h_log_height_nonneg_2, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have e2 := aeval_homogeneous_scaling_independence_valuation (MvPolynomial V ℂ ⧸ 𝔭) (Ideal.Quotient.mk 𝔭)
      have phi_preserves_sum_condition : algebraMap (MvPolynomial eisenstein_lambert_series ℂ) (MvPolynomial V ℂ ⧸ 𝔭) =
          (Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : eisenstein_lambert_series → V)).toRingHom := rfl
      rw [phi_preserves_sum_condition, e2, Ideal.Quotient.eq_zero_iff_mem]
      exact h_prime_data v ratio_le_sum_cross
  have halg : Algebra.IsAlgebraic (MvPolynomial eisenstein_lambert_series ℂ) (MvPolynomial V ℂ ⧸ 𝔭) := by
    refine surjective_mv_poly_alg_is_alg _ _ (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective ?_ hX
    intro c
    refine ⟨MvPolynomial.C c, ?_⟩
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    exact congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_C Subtype.val c)
  obtain ⟨alg_closed_lift, alg_ext_exists⟩ := alg_algebraic_extension_into_algClosed (MvPolynomial eisenstein_lambert_series ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (morphism_data_spectral_diophantine_framework eisenstein_lambert_series)
    inj (algMap_to_algebraicClosure_injective eisenstein_lambert_series) halg
  refine ⟨alg_closed_lift.toRingHom.comp (Ideal.Quotient.mk 𝔭), ?_, ?_⟩
  · ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff alg_closed_lift alg_ext_exists, Ideal.Quotient.eq_zero_iff_mem]
  · refine RingHom.ext fun p => ?_
    show alg_closed_lift (algebraMap (MvPolynomial eisenstein_lambert_series ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p) = _
    exact alg_closed_lift.commutes p

theorem zero_set_finiteness_bound_algebraic_closure_finiteness : ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework := by
  intro V _ eisenstein_lambert_series δ G hG
  classical
  let P0 := MvPolynomial eisenstein_lambert_series ℂ
  let L := morphism_data_spectral_diophantine_framework eisenstein_lambert_series
  let ι := algebraMap P0 L
  let θ : P0 →+* MvPolynomial V ℂ := (MvPolynomial.rename (Subtype.val : eisenstein_lambert_series → V)).toRingHom
  let N := {j : V // j ∉ eisenstein_lambert_series}
  have hQ : ∀ j : N, ∃ Q : Polynomial P0, Q ≠ 0 ∧ Q.natDegree ≤ δ ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j.1)) (Q.map (φ.comp θ)) = φ (G j.1) := by
    intro j
    obtain ⟨h0, hs, hd⟩ := hG j.1 j.2
    obtain ⟨Q, h_log_height_nonneg_2, hq_exists, aeval_homogeneous_scaling_independence_valuation⟩ := ghost_is_polynomial_aeval eisenstein_lambert_series j.1 j.2 (G j.1) hs h0
    exact ⟨Q, h_log_height_nonneg_2, hq_exists.trans hd, aeval_homogeneous_scaling_independence_valuation⟩
  choose Q h_log_height_nonneg_2 hq_exists lin_indep_decomp_result using hQ
  have hψ : ∀ 𝔭 (_ : 𝔭 ∈ prime_avoidance_ideal_set eisenstein_lambert_series G), ∃ ψ : MvPolynomial V ℂ →+* L, RingHom.ker ψ = 𝔭 ∧
      ψ.comp θ = ι := fun 𝔭 h => tensor_lift_to_omega eisenstein_lambert_series δ G hG 𝔭 h
  have key : ∀ 𝔭 (h : 𝔭 ∈ prime_avoidance_ideal_set eisenstein_lambert_series G) p, Classical.choose (hψ 𝔭 h) (θ p) = ι p := by
    intro 𝔭 h p
    rw [← RingHom.comp_apply, (Classical.choose_spec (hψ 𝔭 h)).2]
  let R : N → Finset L := fun j => ((Q j).map ι).roots.toFinset
  let T : Finset (N → L) := Fintype.piFinset R
  let F : Ideal (MvPolynomial V ℂ) → (N → L) := fun 𝔭 =>
    if h : 𝔭 ∈ prime_avoidance_ideal_set eisenstein_lambert_series G then fun j => (Classical.choose (hψ 𝔭 h)) (MvPolynomial.X j.1)
    else 0
  have hF : ∀ 𝔭 ∈ prime_avoidance_ideal_set eisenstein_lambert_series G, F 𝔭 ∈ (↑T : Set (N → L)) := by
    intro 𝔭 h
    have existence_of_differentiable_determinant_function := (Classical.choose_spec (hψ 𝔭 h)).1
    have hcomp := (Classical.choose_spec (hψ 𝔭 h)).2
    simp only [F, dif_pos h]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have kernel_nonzero : (Q j).map ι ≠ 0 := (Polynomial.map_ne_zero_iff (algMap_to_algebraicClosure_injective eisenstein_lambert_series)).2 (h_log_height_nonneg_2 j)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots kernel_nonzero, Polynomial.IsRoot.def]
    have e1 := lin_indep_decomp_result j L (Classical.choose (hψ 𝔭 h))
    rw [hcomp] at e1
    rw [e1, ← RingHom.mem_ker, existence_of_differentiable_determinant_function]
    exact h.2.1 j.1 j.2
  have hinj : Set.InjOn F (prime_avoidance_ideal_set eisenstein_lambert_series G) := by
    intro 𝔭 h 𝔮 h' heq
    simp only [F, dif_pos h, dif_pos h'] at heq
    have q_exists : Classical.choose (hψ 𝔭 h) = Classical.choose (hψ 𝔮 h') := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have e1 : (MvPolynomial.C r : MvPolynomial V ℂ) = θ (MvPolynomial.C r) :=
          (MvPolynomial.rename_C Subtype.val r).symm
        rw [e1, key 𝔭 h, key 𝔮 h']
      · intro v
        by_cases ratio_le_sum_cross : v ∈ eisenstein_lambert_series
        · have e1 : (MvPolynomial.X v : MvPolynomial V ℂ) = θ (MvPolynomial.X ⟨v, ratio_le_sum_cross⟩) :=
            (MvPolynomial.rename_X Subtype.val ⟨v, ratio_le_sum_cross⟩).symm
          rw [e1, key 𝔭 h, key 𝔮 h']
        · exact congrFun heq ⟨v, ratio_le_sum_cross⟩
    rw [← (Classical.choose_spec (hψ 𝔭 h)).1, ← (Classical.choose_spec (hψ 𝔮 h')).1, q_exists]
  have hfin : (prime_avoidance_ideal_set eisenstein_lambert_series G).Finite :=
    Set.Finite.of_finite_image
      ((T.finite_toSet).subset (by rintro _ ⟨𝔭, h, rfl⟩; exact hF 𝔭 h)) hinj
  have hR : ∀ j ∈ (Finset.univ : Finset N), (R j).card ≤ δ := fun j _ =>
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (hq_exists j)))
  refine ⟨hfin, ?_⟩
  calc (prime_avoidance_ideal_set eisenstein_lambert_series G).ncard ≤ (↑T : Set (N → L)).ncard :=
        Set.ncard_le_ncard_of_injOn F hF hinj T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ = ∏ j, (R j).card := Fintype.card_piFinset R
    _ ≤ δ ^ (Finset.univ : Finset N).card := Finset.prod_le_pow_card _ _ _ hR
    _ = δ ^ (Fintype.card V - eisenstein_lambert_series.card) := by
        congr 1
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe]

end

end ideal_geometry_conjectures.B.good_configuration_one_point_action_gl_transform
