module
public import Proofs.height_one_valuation_tower
public import Proofs.neron_model_factorization
public import Proofs.perfect_field_artinian_smooth
public import Proofs.derivation_basis_conjecture
public import Proofs.separable_derivation_basis
public import Proofs.alg_indep_adjoin_basis
public import Proofs.derivation_localization_lift
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.Over

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
open NumberField IsDedekindDomain Module MvPolynomial KaehlerDifferential IsLocalRing

section Independence
variable {L K ι : Type} [Field L] [Field K] [Algebra L K]

private theorem derivation_commutes_with_aeval {M : Type} [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower L K M] [Fintype ι] (δ : Derivation L K M)
    (T : ι → K) (P : MvPolynomial ι L) :
    δ (aeval T P) = ∑ i, aeval T (pderiv i P) • δ (T i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [δ.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ i, aeval T (pderiv i (p * X n)) =
        aeval T (pderiv i p) * T n + if n = i then aeval T p else 0 := by
      intro i
      rw [pderiv_mul, pderiv_X]
      by_cases h : n = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h, h]
    simp only [h1, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [map_mul, aeval_X, δ.leibniz, hp, Finset.smul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

private theorem all_pderivs_zero_implies_constant_valuation_height_one_bounds [CharZero L] (P : MvPolynomial ι L) (h : ∀ i, pderiv i P = 0) :
    P = C (P.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra H
      push_neg at H
      exact hm (Finsupp.ext fun i => (H i).symm)
    have h2 : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [h i]; rfl
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h2
    exact (mul_eq_zero.mp h2).resolve_right (Nat.cast_add_one_ne_zero _)

private theorem total_degree_pderiv_le (P : MvPolynomial ι L) (i : ι) {n : ℕ} (hP : P.totalDegree ≤ n + 1) :
    (pderiv i P).totalDegree ≤ n := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h := (le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))).trans hP
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h
  omega

private theorem algebraic_independent_of_jacobian [CharZero L] [Fintype ι] [DecidableEq ι] (T : ι → K) (δ : ι → Derivation L K K)
    (hδ : ∀ i j, δ j (T i) = if i = j then 1 else 0) : AlgebraicIndependent L T := by
  classical
  rw [algebraicIndependent_iff]
  suffices H : ∀ n (P : MvPolynomial ι L), P.totalDegree ≤ n → aeval T P = 0 → P = 0 from
    fun P hP => H _ P le_rfl hP
  have hconst : ∀ P : MvPolynomial ι L, P = C (P.coeff 0) → aeval T P = 0 → P = 0 := by
    intro P hC h0
    rw [hC, aeval_C, map_eq_zero_iff _ (algebraMap L K).injective] at h0
    rw [hC, h0, map_zero]
  intro n
  induction n with
  | zero => exact fun P hP => hconst P (totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP))
  | succ n ih =>
    intro P hP h0
    refine hconst P (all_pderivs_zero_implies_constant_valuation_height_one_bounds P fun j => ih _ (total_degree_pderiv_le P j hP) ?_) h0
    have h := congrArg (δ j) h0
    rw [derivation_commutes_with_aeval, map_zero] at h
    simpa [hδ, Finset.sum_ite_eq'] using h

private theorem linear_independent_of_derivations [Fintype ι] [DecidableEq ι] (T : ι → K) (δ : ι → Derivation L K K)
    (hδ : ∀ i j, δ j (T i) = if i = j then 1 else 0) : LinearIndependent K fun i => D L K (T i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (δ j).liftKaehlerDifferential hc
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, hδ] using h

end Independence

section refined_local_solution_data
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private theorem subalgebra_is_fraction_ring_valuation_height_one_bounds {O : Subalgebra (𝓞 L) K} (hO : is_adic_ring_condition L O) :
    IsFractionRing O K :=
  inferInstanceAs (IsFractionRing ({ O.toSubring with mem_or_inv_mem' := hO.1 } : ValuationSubring K) K)

private theorem subalgebra_is_valuation_ring {O : Subalgebra (𝓞 L) K} (hO : is_adic_ring_condition L O) :
    ValuationRing O :=
  inferInstanceAs (ValuationRing ({ O.toSubring with mem_or_inv_mem' := hO.1 } : ValuationSubring K))

private theorem derivation_vanishes_on_B (δ : Derivation (𝓞 L) K K) (c : L) : δ (algebraMap L K c) = 0 := by
  obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) c
  have h : ∀ t : 𝓞 L, δ (algebraMap L K (algebraMap (𝓞 L) L t)) = 0 := fun t => by
    rw [← IsScalarTower.algebraMap_apply]
    exact δ.map_algebraMap t
  rw [map_div₀, Derivation.leibniz_div, h, h, smul_zero, smul_zero, sub_zero, smul_zero]

private def restrict_derivation_to_L (δ : Derivation (𝓞 L) K K) : Derivation L K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c y := by
    show δ (c • y) = c • δ y
    rw [Algebra.smul_def, δ.leibniz, derivation_vanishes_on_B, smul_zero, add_zero, smul_eq_mul,
      Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

private theorem transcendence_basis_implies_property {g : ℕ} {x : Fin g → K} (hx : IsTranscendenceBasis L x) :
    separable_transcendence_basis L x := by
  refine ⟨hx, ?_⟩
  haveI := hx.isAlgebraic_field
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

public theorem transcendence_basis_valuation_bound_valuation_height_one_bounds_2 : transcendence_basis_valuation_bound_valuation_height_one_bounds_3 := by
  intro L K _ _ _ _ g w O x hx hO hw
  classical
  haveI := neron_model_factorization.subalgebra_is_local_ring hO
  haveI : Algebra.EssFiniteType (𝓞 L) O := hO.2.1
  haveI : Algebra.FormallySmooth (𝓞 L) O := hO.2.2
  haveI : IsFractionRing O K := subalgebra_is_fraction_ring_valuation_height_one_bounds hO
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat (R := O) (M := Ω[O⁄𝓞 L])
    ⇑(D (𝓞 L) O) (span_range_derivation (𝓞 L) O)
  haveI : Fintype κ := @Fintype.ofFinite κ (Module.Finite.finite_basis b)
  let T : κ → K := fun i => (a i : K)
  let δ : κ → Derivation L K K := fun j =>
    restrict_derivation_to_L (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.Derivation.to_derivation_K (K := K) ((b.coord j).compDer (D (𝓞 L) O)))
  have hδ : ∀ i j, δ j (T i) = if i = j then 1 else 0 := by
    intro i j
    change bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.Derivation.to_derivation_K (K := K) ((b.coord j).compDer (D (𝓞 L) O)) (algebraMap O K (a i)) = _
    rw [bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.Derivation.derivation_commutes_with_algebra_map_ring_localization_derivation]
    have h : ((b.coord j).compDer (D (𝓞 L) O)) (a i) = if i = j then 1 else 0 := by
      change b.coord j (D (𝓞 L) O (a i)) = _
      rw [← hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    rw [h]
    split_ifs <;> simp
  have hind : AlgebraicIndependent L T := algebraic_independent_of_jacobian T δ hδ
  have hli : LinearIndependent K fun i => D L K (T i) := linear_independent_of_derivations T δ hδ
  have exp_nilpotent_intertiner : ∀ f ∈ O, ∃ c : κ → O, D L K f = ∑ i, (c i : K) • D L K (T i) := by
    intro f hf
    refine ⟨b.repr (D (𝓞 L) O ⟨f, hf⟩), ?_⟩
    have h := congrArg (KaehlerDifferential.map (𝓞 L) L O K) (b.sum_repr (D (𝓞 L) O ⟨f, hf⟩))
    rw [map_D, map_sum] at h
    change D L K (algebraMap O K ⟨f, hf⟩) = _
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, hb, map_D, ← algebraMap_smul K]
    rfl
  have h_deformation : Submodule.span K (Set.range fun i => D L K (T i)) = ⊤ := by
    have mem : ∀ f ∈ O, D L K f ∈ Submodule.span K (Set.range fun i => D L K (T i)) := by
      intro f hf
      obtain ⟨c, hc⟩ := exp_nilpotent_intertiner f hf
      rw [hc]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [eq_top_iff, ← span_range_derivation L K, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rcases hO.1 f with hf | hf
    · exact mem f hf
    · have h := (D L K).leibniz_inv f⁻¹
      rw [inv_inv] at h
      rw [h]
      exact Submodule.smul_mem _ _ (mem _ hf)
  have hx' := derivation_basis_conjecture_package_gaussian_theta_transformations_2 main_result_wrapper_gaussian_theta_transformations derivation_basis_preserved_under_separable_extension_instance L K g x
    (transcendence_basis_implies_property hx)
  have hcard : Fintype.card κ = g := by
    have e1 := Module.finrank_eq_card_basis (Basis.mk hx'.1 hx'.2.ge)
    have e2 := Module.finrank_eq_card_basis (Basis.mk hli h_deformation.ge)
    simpa using e2.symm.trans e1
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨T ∘ e.symm, ⟨hO, hw, fun i => (a _).2, hind.comp _ e.symm.injective, ?_⟩⟩
  intro f hf
  obtain ⟨c, hc⟩ := exp_nilpotent_intertiner f hf
  refine ⟨fun i => c (e.symm i), fun i => (c _).2, ?_⟩
  rw [hc]
  exact (Equiv.sum_comp e.symm fun i => (c i : K) • D L K (T i)).symm

end refined_local_solution_data

section Values
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private theorem formally_smooth_quotient_formally_smooth_valuation {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Q : Ideal R) [Algebra.FormallySmooth R B] :
    Algebra.FormallySmooth (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.2 fun C _ _ J left_kernel_of_one_minus_eps g => ?_
  letI : Algebra R C := ((algebraMap (R ⧸ Q) C).comp (Ideal.Quotient.mk Q)).toAlgebra
  haveI : IsScalarTower R (R ⧸ Q) C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g' : B →ₐ[R] C ⧸ J :=
    (g.restrictScalars R).comp (Ideal.Quotient.mkₐ R (Q.map (algebraMap R B)))
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.comp_surjective R B J left_kernel_of_one_minus_eps g'
  have existence_of_differentiable_determinant_function : ∀ b ∈ Q.map (algebraMap R B), f b = 0 := by
    intro b hb
    refine Submodule.span_induction (hx := hb) ?_ (by simp) (fun x y _ _ hx hy => by
      rw [map_add, hx, hy, add_zero]) (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero])
    rintro _ ⟨q, hq, rfl⟩
    rw [f.commutes]
    change algebraMap (R ⧸ Q) C (Ideal.Quotient.mk Q q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hq, map_zero]
  let alg_equiv_quotient : B ⧸ Q.map (algebraMap R B) →ₐ[R ⧸ Q] C :=
    { Ideal.Quotient.lift _ f.toRingHom existence_of_differentiable_determinant_function with
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        change f (algebraMap R B r) = _
        rw [f.commutes]
        rfl }
  refine ⟨alg_equiv_quotient, AlgHom.ext fun x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hf b

private theorem unit_quotient_in_subalgebra {O : Subalgebra (𝓞 L) K} {y c u v : K} (hu : u ∈ O) (ratio_le_sum_cross : v ∈ O)
    (huv : u * v = 1) (hc : c ≠ 0) (hy : y = u * c) : y / c ∈ O ∧ c / y ∈ O := by
  subst hy
  refine ⟨by rwa [mul_div_cancel_right₀ _ hc], ?_⟩
  rw [div_mul_cancel_right₀ hc, inv_eq_of_mul_eq_one_right huv]
  exact ratio_le_sum_cross

public theorem valuation_subring_fractional_approximation_valuation_height_one_bounds_2 : valuation_subring_fractional_approximation_valuation_height_one_bounds_3 := by
  intro L K _ _ _ _ w O hO hw y hy
  classical
  haveI := neron_model_factorization.subalgebra_is_local_ring hO
  haveI : Algebra.EssFiniteType (𝓞 L) O := hO.2.1
  haveI : Algebra.FormallySmooth (𝓞 L) O := hO.2.2
  haveI : IsNoetherianRing O := Algebra.EssFiniteType.isNoetherianRing (𝓞 L) O
  haveI is_valuation_ring : ValuationRing O := subalgebra_is_valuation_ring hO
  have tfae := tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := O)
  haveI : IsPrincipalIdealRing O := (tfae.out 2 1).mp is_valuation_ring
  have h4 : IsIntegrallyClosed O ∧ ∀ P : Ideal O, P ≠ ⊥ → P.IsPrime → P = maximalIdeal O :=
    (tfae.out 2 4).mp is_valuation_ring
  have hprime := h4.2
  have hcoe : ∀ r : 𝓞 L, ((algebraMap (𝓞 L) O r : O) : K) = algebraMap L K (r : L) := fun r => by
    change algebraMap (𝓞 L) K r = _
    rw [IsScalarTower.algebraMap_apply (𝓞 L) L K]
  have norm_sq_eq_4 : ∀ r ∈ w.asIdeal, algebraMap (𝓞 L) O r ∈ maximalIdeal O := by
    intro r hr
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have hr0 : (r : L) ≠ 0 := by
      rintro h0
      have h1 : ((u : O) : K) = 0 := by rw [hu, hcoe, h0, map_zero]
      exact u.ne_zero (Subtype.ext h1)
    have hinv : algebraMap L K (r : L)⁻¹ ∈ O := by
      rw [map_inv₀, ← hcoe, ← hu]
      convert ((u⁻¹ : Oˣ) : O).2 using 1
      rw [← mul_eq_one_iff_inv_eq₀ (fun h => u.ne_zero (Subtype.ext h))]
      exact congrArg Subtype.val u.mul_inv
    have h1 : w.valuation L (r : L) < 1 := (w.valuation_lt_one_iff_mem r).mpr hr
    have h2 : w.valuation L (r : L)⁻¹ ≤ 1 := (hw _).mp hinv
    have h3 : w.valuation L (r : L) * w.valuation L (r : L)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hr0, map_one]
    have h5 : w.valuation L (r : L) * w.valuation L (r : L)⁻¹ ≤ w.valuation L (r : L) * 1 := by gcongr
    exact absurd (h3.symm.le.trans (h5.trans_eq (mul_one _))) (not_le.mpr h1)
  obtain ⟨r₀, r0_mem_ne_zero, hr₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have hx₀ : algebraMap (𝓞 L) O r₀ ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : O => (z : K)) h
    simp only [hcoe, ZeroMemClass.coe_zero, map_eq_zero_iff _ (algebraMap L K).injective] at h1
    exact hr₀ (RingOfIntegers.coe_eq_zero_iff.mp h1)
  have hm0 : maximalIdeal O ≠ ⊥ := fun h => hx₀ (by
    have := norm_sq_eq_4 r₀ r0_mem_ne_zero
    rwa [h, Ideal.mem_bot] at this)
  haveI : IsDiscreteValuationRing O := { not_a_field' := hm0 }
  have hIm : (w.asIdeal.map (algebraMap (𝓞 L) O)) ≤ maximalIdeal O := Ideal.map_le_iff_le_comap.mpr fun r hr => Ideal.mem_comap.mpr (norm_sq_eq_4 r hr)
  have hI0 : (w.asIdeal.map (algebraMap (𝓞 L) O)) ≠ ⊥ := fun h => hx₀ (by
    have := Ideal.mem_map_of_mem (algebraMap (𝓞 L) O) r0_mem_ne_zero
    rwa [h, Ideal.mem_bot] at this)
  haveI : Nontrivial (O ⧸ (w.asIdeal.map (algebraMap (𝓞 L) O))) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal O).ne_top hIm)
  haveI : IsLocalRing (O ⧸ (w.asIdeal.map (algebraMap (𝓞 L) O))) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  haveI := w.isMaximal
  letI : Field (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.field _
  haveI formally_smooth_6 : Algebra.FormallySmooth (𝓞 L ⧸ w.asIdeal) (O ⧸ (w.asIdeal.map (algebraMap (𝓞 L) O))) :=
    formally_smooth_quotient_formally_smooth_valuation w.asIdeal
  have hdim : ∀ p : Ideal (O ⧸ (w.asIdeal.map (algebraMap (𝓞 L) O))), p.IsPrime → p.IsMaximal := by
    intro p hp
    have hIp : (w.asIdeal.map (algebraMap (𝓞 L) O)) ≤ p.comap (Ideal.Quotient.mk (w.asIdeal.map (algebraMap (𝓞 L) O))) := fun z hz => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hz]
      exact p.zero_mem
    have left_kernel_of_one_minus_eps : p.comap (Ideal.Quotient.mk (w.asIdeal.map (algebraMap (𝓞 L) O))) = maximalIdeal O :=
      hprime _ (fun h => hI0 (le_bot_iff.mp (h ▸ hIp))) (Ideal.IsPrime.comap _)
    have pm_intertwining_2 : p = maximalIdeal (O ⧸ (w.asIdeal.map (algebraMap (𝓞 L) O))) := by
      refine le_antisymm (le_maximalIdeal hp.ne_top) fun z hz => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hb : b ∈ maximalIdeal O := by
        by_contra h
        exact hz ((notMem_maximalIdeal.1 h).map _)
      rw [← left_kernel_of_one_minus_eps] at hb
      exact hb
    rw [pm_intertwining_2]
    exact maximalIdeal.isMaximal _
  haveI : Ring.KrullDimLE 0 (O ⧸ (w.asIdeal.map (algebraMap (𝓞 L) O))) := Ring.krullDimLE_zero_iff.2 hdim
  haveI : IsArtinianRing (O ⧸ (w.asIdeal.map (algebraMap (𝓞 L) O))) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have subfield_membership_2 : IsField (O ⧸ (w.asIdeal.map (algebraMap (𝓞 L) O))) :=
    formally_smooth_valuation_extension.perfect_field_local_artinian_formally_smooth_is_field (𝓞 L ⧸ w.asIdeal) (O ⧸ (w.asIdeal.map (algebraMap (𝓞 L) O))) inferInstance formally_smooth_6
  have eq_maximal_ideal : (w.asIdeal.map (algebraMap (𝓞 L) O)) = maximalIdeal O :=
    IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField (w.asIdeal.map (algebraMap (𝓞 L) O)) subfield_membership_2)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h_irreducible_iff := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  obtain ⟨r, hrw, hr⟩ : ∃ r ∈ w.asIdeal, algebraMap (𝓞 L) O r ∉ maximalIdeal O ^ 2 := by
    by_contra H
    push_neg at H
    have hle : maximalIdeal O ≤ maximalIdeal O ^ 2 :=
      eq_maximal_ideal.symm.le.trans (Ideal.map_le_iff_le_comap.mpr fun r hr => Ideal.mem_comap.mpr (H r hr))
    have h1 : ϖ ∈ maximalIdeal O ^ 2 := hle (by rw [h_irreducible_iff]; exact Ideal.mem_span_singleton_self ϖ)
    rw [h_irreducible_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    apply hϖ.not_isUnit
    refine isUnit_iff_exists_inv.mpr ⟨c, mul_left_cancel₀ hϖ.ne_zero ?_⟩
    rw [mul_one, ← mul_assoc, ← pow_two, ← hc]
  have algebra_map_irreducible : Irreducible (algebraMap (𝓞 L) O r) := by
    have h1 : algebraMap (𝓞 L) O r ∈ Ideal.span {ϖ} := by rw [← h_irreducible_iff]; exact norm_sq_eq_4 r hrw
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp h1
    have hdu : IsUnit d := by
      by_contra h
      have h2 : d ∈ Ideal.span {ϖ} := by rw [← h_irreducible_iff]; exact h
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp h2
      apply hr
      rw [h_irreducible_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton, hd, he]
      exact ⟨e, by ring⟩
    rw [hd]
    exact (irreducible_mul_isUnit hdu).mpr hϖ
  have hr0 : (r : L) ≠ 0 := fun h => algebra_map_irreducible.ne_zero (Subtype.ext (by rw [hcoe, h, map_zero]; rfl))
  have hc0 : ∀ n : ℕ, algebraMap L K ((r : L) ^ n) ≠ 0 := fun n =>
    (map_ne_zero _).mpr (pow_ne_zero _ hr0)
  have key : ∀ z : O, z ≠ 0 → ∃ (n : ℕ) (u v : K), u ∈ O ∧ v ∈ O ∧ u * v = 1 ∧
      (z : K) = u * algebraMap L K ((r : L) ^ n) := by
    intro z hz
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz algebra_map_irreducible
    refine ⟨n, _, _, (u : O).2, ((u⁻¹ : Oˣ) : O).2, congrArg Subtype.val u.mul_inv, ?_⟩
    rw [hu, Subalgebra.coe_mul, SubmonoidClass.coe_pow, hcoe, map_pow]
  rcases hO.1 y with h_key_input | h_key_input
  · obtain ⟨n, u, v, hu, ratio_le_sum_cross, huv, h_y_le_u_sq⟩ := key ⟨y, h_key_input⟩ fun h => hy (congrArg Subtype.val h)
    exact ⟨_, pow_ne_zero _ hr0, unit_quotient_in_subalgebra hu ratio_le_sum_cross huv (hc0 n) h_y_le_u_sq⟩
  · obtain ⟨n, u, v, hu, ratio_le_sum_cross, huv, h_y_le_u_sq⟩ := key ⟨y⁻¹, h_key_input⟩ fun h => hy (inv_eq_zero.mp (congrArg Subtype.val h))
    refine ⟨((r : L) ^ n)⁻¹, inv_ne_zero (pow_ne_zero _ hr0), ?_⟩
    rw [map_inv₀]
    refine unit_quotient_in_subalgebra ratio_le_sum_cross hu (by rw [mul_comm, huv]) (inv_ne_zero (hc0 n)) ?_
    rw [← inv_inv y, show (y⁻¹ : K) = _ from h_y_le_u_sq, mul_inv, inv_eq_of_mul_eq_one_right huv]

end Values

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
