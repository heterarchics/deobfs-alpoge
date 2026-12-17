import Proofs.good_valuation_transfer
import Proofs.finite_gen_valuation

set_option autoImplicit false

open MvPolynomial

namespace ideal_saturation_main_theorems.B

theorem galois_root_adjoin.up {N n M : ℕ} {k A L L' J T I : Type} [Field k] [CommRing A] [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Fintype I]
    [DecidableEq I] (f : L →+* L') {φ : A →+* L} {G : J → exponential_map_posdef N A} {x : I → Fin N → L} {D : T ⊕ I × Fin n → Derivation k L L}
    {D' : T ⊕ I × Fin n → Derivation k L' L'} {g : L} {ω : L'} {O : ValuationSubring L'} (hM : 0 < M) (hω : ω ^ M = f g)
    (hD : ∀ i a, D' i (f a) = f (D i a)) (h : valuation_bound_property_ambient_hypotheses_valuation_transfer φ G x D M g (O.valuation.comap f).valuationSubring) :
    valuation_bound_property_ambient_hypotheses_valuation_transfer (f.comp φ) G (fun i j => f (x i j)) D' 1 ω O := fun l S ι κ q => by
  have e := (O.valuation.comap f).isEquiv_valuation_valuationSubring
  have t := h l S ι κ fun i => ⟨(q i).1, fun z => (q i).2.1 ((congrArg f z).trans f.map_zero), fun j => by
    have := (O.valuation_le_one_iff _).2 ((q i).2.2.1 j)
    rwa [← map_div₀] at this, e.eq_one_iff_eq_one.1 (by
      rw [Valuation.comap_apply, hom_eval₂, ← (q i).2.2.2]
      exact congrArg (fun y => O.valuation (eval₂ (f.comp φ) y _)) (funext fun j => by simp))⟩
  rw [← map_pow, ← e, Valuation.comap_apply, Valuation.comap_apply, ← hω, map_pow, map_pow, map_pow, RingHom.map_det] at t
  rw [pow_one]
  refine (le_of_pow_le_pow_left₀ hM.ne' zero_le t).trans_eq (congrArg (fun m => O.valuation (Matrix.det m)) (Matrix.ext fun u v => ?_))
  exact (hD _ _).symm.trans (congrArg _ (map_div₀ f _ _))

theorem valuation_bound_implication_chain : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → valuation_bound_under_adjoin → main_inductive_statement_ambient_hypotheses_valuation_transfer := by
  intro o int N n d p E R J H _ _ _ _ _ _ τ δ G x hB hn hg hgt ratio_le_sum_cross hx m κ y A hA hG
  have : CharZero E := (RingHom.charZero_iff (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E).injective).1 inferInstance
  have ht : ∀ h, IntermediateField.adjoin E (Set.range fun u : Fin N × Fin N => x h u.1 / x h u.2) = ⊤ := fun h =>
    top_unique ((hx h).2.2.ge.trans (IntermediateField.adjoin.mono E _ _ fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩))
  have fg : derivation_approximation_framework.field_extension_finitely_generated E R := by
    rw [derivation_approximation_framework.field_extension_finitely_generated, ← ht none]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → R, IsTranscendenceBasis E ξ := by
    obtain ⟨ι, t, b⟩ := exists_isTranscendenceBasis' E R
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans hn)
    exact ⟨_, b.comp_equiv e.symm⟩
  obtain ⟨⟨D₁, obtain_extra, -⟩, -⟩ := o.main_result_6_2 E R fg _ _ hξ
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic R := ((algebraMap E R).comp (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E)).toAlgebra
  have : IsScalarTower algebraic_closure_Q_galois_stabilizer_arithmetic E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨r, M, L, _, _, _, _, ι, σ, omega1_relation, hι, hσ, hgd⟩ := o.product E R (Fin p) (Fin n) τ ξ D₁ hB.fg hB.basis obtain_extra hg hgt ratio_le_sum_cross m κ y
  obtain ⟨p1, -, -, primrec2_pair_fst, -⟩ := o.pow.2 E R fg hg L (Fin r) ι hι
  have hb1 := primrec2_pair_fst (Fin n) ξ hξ
  have morphism_evaluation_at_points : IsTranscendenceBasis algebraic_closure_Q_galois_stabilizer_arithmetic (derivation_approximation_framework.Z τ ξ ι) := by
    have h := (isTranscendenceBasis_equiv (Equiv.sumComm (Fin p) (Fin r × Fin n))).2 (hB.basis.sumElim_comp hb1)
    convert h using 1
    funext v
    rcases v with v | v <;> rfl
  obtain ⟨⟨D, hD, -⟩, -⟩ := o.main_result_6_2 algebraic_closure_Q_galois_stabilizer_arithmetic L (finite_generation_valuation.FG_preserved_under_equiv hB.fg p1) _ _ morphism_evaluation_at_points
  obtain ⟨L', _, _, _, _, D', ω, hfin, hω, hD', hreg⟩ := o.root algebraic_closure_Q_galois_stabilizer_arithmetic L hD.fg _ _ D hD M σ omega1_relation
  let _ : Algebra E L' := ((algebraMap L L').comp (algebraMap E L)).toAlgebra
  have t1 : IsScalarTower E L L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have t2 : IsScalarTower algebraic_closure_Q_galois_stabilizer_arithmetic E L' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply algebraic_closure_Q_galois_stabilizer_arithmetic L L', IsScalarTower.algebraMap_apply algebraic_closure_Q_galois_stabilizer_arithmetic E L]
    rfl
  have hon : ∀ h (K : Type) [Field K] [Algebra E K] (j : R →ₐ[E] K), is_pull_family (gen (G h)) (algebraMap E K) fun i => j (x h i) := fun h K _ _ j =>
    ⟨fun z => (hx h).2.1.1 (funext fun i => (map_eq_zero j).1 (congrFun z i)), fun f q => by
      rw [← aeval_def, ← comp_aeval_apply, aeval_def, (hx h).2.1.2 f q, map_zero]⟩
  have hDE := ((o.derivation_axioms_2 algebraic_closure_Q_galois_stabilizer_arithmetic L).2.2 E).2 p τ δ hB.basis hB.dual
  have hτ : ∀ v c, D v (algebraMap E L (τ c)) = if v = .inl c then 1 else 0 := fun v c => hD.dual v (.inl c)
  have h0 : ∀ v c, D (.inr v) (algebraMap E L c) = 0 := fun v c => by
    rw [hDE]
    simp [hτ]
  have key : ∀ h (m : ℕ) (y : Fin m → E) (A : Subalgebra algebraic_closure_Q_galois_stabilizer_arithmetic E), fraction_ring_subalgebra_with_derivations τ δ y A → (∀ j α, (G h j).coeff α ∈ A) →
      ∀ O : ValuationSubring L', derivation_frame_existence.Over algebraic_closure_Q_galois_stabilizer_arithmetic O → (∀ i, algebraMap E L' (y i) ∈ O) →
        valuation_bound_property_ambient_hypotheses_valuation_transfer (algebraMap E L') (G h) (fun i j => algebraMap L L' (ι i (x h j))) D' 1 ω O := fun h m y A hA hG O hO hy => by
    choose G₀ e using fun j => (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E))).2 fun c q => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 (show c ∈ (G h j).coeffs from q)
      exact ⟨⟨_, hG j α⟩, rfl⟩
    have e' : span_2 (A.val : A →+* E) G₀ = G h := funext e
    have hA' : ∀ c ∈ A, algebraMap E L c ∈ Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range (algebraMap E L ∘ y)) := fun c hc => by
      rw [hA.gen] at hc
      exact (Algebra.adjoin_le (S := (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range (algebraMap E L ∘ y))).comap
        (IsScalarTower.toAlgHom algebraic_closure_Q_galois_stabilizer_arithmetic E L)) (by
          rintro _ ⟨i, rfl⟩
          exact Algebra.subset_adjoin ⟨i, rfl⟩)) hc
    have hyA : ∀ i, y i ∈ A := fun i => hA.gen ▸ Algebra.subset_adjoin ⟨i, rfl⟩
    have t := int N n d m M algebraic_closure_Q_galois_stabilizer_arithmetic A L J (Fin p) (Fin r) ((algebraMap E L).comp (A.val : A →+* E)) G₀ (algebraMap E L ∘ τ)
      (fun u => ι u.1 (ξ u.2)) (algebraMap E L ∘ y) (fun i j => ι i (x h j)) D σ
      (fun j => IsHomogeneous.of_map (f := (A.val : A →+* E)) Subtype.val_injective (by rw [e]; exact (hx h).1.1 j))
      (fun i => ((o.gen N A J G₀).1 L _ _).1.2 ⟨(hon h L (ι i)).1, fun j => by
        rw [← eval₂_map, e]
        exact (hon h L (ι i)).2 _ (Ideal.subset_span ⟨j, rfl⟩)⟩) (fun c => hA' _ c.2)
      (fun i => ⟨fun v => by
        rw [Function.comp_apply, hDE]
        simpa [hτ] using hA' _ (hA.keep v _ (hyA i)), fun v => h0 v _⟩)
      (top_unique ((finite_generation_valuation.top y (hA.gen ▸ hA.lift_fraction_ring) _ (ht h) ι hι.1).ge.trans (IntermediateField.adjoin.mono algebraic_closure_Q_galois_stabilizer_arithmetic _ _
        (Set.union_subset_union_right _ (Set.range_subset_iff.2 fun u => ⟨u.1, u.2.1, u.2.2, map_div₀ _ _ _⟩)))))
      hD (by simpa [derivation_frame_existence.one_2] using hgd D hD 0) (O.valuation.comap (algebraMap L L')).valuationSubring (fun c => by
        have := (O.valuation_le_one_iff _).2 (hO c)
        rwa [IsScalarTower.algebraMap_apply algebraic_closure_Q_galois_stabilizer_arithmetic L L'] at this) fun i => (O.valuation_le_one_iff _).2 (hy i)
    refine fun l S a b q => galois_root_adjoin.up (algebraMap L L') omega1_relation hω hD' t l S a b fun i => ⟨(q i).1, (q i).2.1, (q i).2.2.1, ?_⟩
    have := (q i).2.2.2
    rwa [← e', ((o.gen N A J G₀).2.2.2 E _).2.1, eval₂_map] at this
  refine ⟨r, L', inferInstance, inferInstance, inferInstance, t2, _, D', ω, fun h i j => algebraMap L L' (ι i (x h j)),
    ⟨finite_generation_valuation.FG_preserved_under_equiv p1 (IntermediateField.fg_top_iff.2 inferInstance), hb1.algebraMap_comp, fun v w => ?_, fun h => ?_, fun i => ?_⟩,
    fun h => ⟨(hx h).1, fun i => hon h L' ((IsScalarTower.toAlgHom E L L').comp (ι i)), fun u i j q => ?_, fun O hO => ?_⟩,
    key none m y A hA hG⟩
  · have h := congrArg (algebraMap L L') (hD.dual v w)
    rw [← hD', apply_ite (algebraMap L L'), map_one, map_zero] at h
    rw [← h]
    rcases w with w | w <;> rfl
  · rw [h, zero_pow omega1_relation.ne'] at hω
    exact hσ ((algebraMap L L').injective (by rw [← hω, map_zero]))
  · have h := hreg _ (hgd D hD i)
    rwa [map_pow] at h
  · let _ : Algebra R L := (ι i : R →+* L).toAlgebra
    have : IsScalarTower E R L := .of_algebraMap_eq fun c => ((ι i).commutes c).symm
    let D₂ : Derivation E L L := Derivation.mk' ⟨⟨D (.inr u), map_add _⟩, fun c a => by
      simp [Algebra.smul_def, h0]⟩ (D (.inr u)).leibniz
    have z : D (.inr u) (ι i (x h j)) = 0 := (((o.derivation_axioms_2 E L).2.2 R).2 n ξ D₁ hξ obtain_extra.dual D₂ (x h j)).trans
      (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ((hD.dual (.inr u) (.inr (i, a))).trans
        (ite_eq_right fun e => q (congrArg Prod.fst (Sum.inr_injective e)))))
    rw [hD', z, map_zero]
  · obtain ⟨m', y', A', a, b⟩ := (o.rings algebraic_closure_Q_galois_stabilizer_arithmetic E p τ δ (⋃ j, (G h j).coeffs) hB (Set.finite_iUnion fun j => Finset.finite_toSet _)).1
    refine key h m' y' A' a (fun j α => ?_) O (fun c => ?_) fun i => hO _
    · by_cases z : (G h j).coeff α = 0
      · rw [z]
        exact zero_mem _
      · rw [a.gen]
        exact Algebra.subset_adjoin (b (Set.mem_iUnion.2 ⟨j, coeff_mem_coeffs α z⟩))
    · rw [IsScalarTower.algebraMap_apply algebraic_closure_Q_galois_stabilizer_arithmetic E L']
      exact hO _

end ideal_saturation_main_theorems.B
