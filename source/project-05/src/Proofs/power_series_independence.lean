module
public import Proofs.fast_growing_dependence_bounds
public import Proofs.mv_order_ideal

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open MvPolynomial

private theorem ring_hom_commutes_with_aeval_derivations_and_power_series_independence {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

private theorem aeval_X_eq_map {F σ : Type*} [Field F] [CharZero F] (P : MvPolynomial σ ℚ) :
    aeval (X : σ → MvPolynomial σ F) P = map (algebraMap ℚ F) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P s hP => simp [hP]

theorem exists_power_series_satisfying_relations {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T ρ x) :
    ∃ w : ι → MvPowerSeries T F, (∀ l, MvPowerSeries.constantCoeff (w l) = x l) ∧
      (∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) ∧
      ∀ i ∉ T, aeval w (ρ i) = 0 := by
  classical
  obtain ⟨house_zero_eq_zero_house_function_and_theta_polynomials, hinj⟩ := hx
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let denominator_bound_bound_expression_positivity : Fin (Fintype.card {i // i ∉ T}) ≃ {i // i ∉ T} := (Fintype.equivFin _).symm
  let e : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) ≃ ι :=
    (Equiv.sumCongr eT denominator_bound_bound_expression_positivity).trans (Equiv.sumCompl (· ∈ T))
  have h_ramification_tower : ∀ s, e (Sum.inl s) = eT s := fun _ => rfl
  have heN : ∀ k, e (Sum.inr k) = denominator_bound_bound_expression_positivity k := fun _ => rfl
  have symm_inl : ∀ t : T, e.symm t = Sum.inl (eT.symm t) := fun t =>
    e.symm_apply_eq.mpr (by rw [h_ramification_tower, Equiv.apply_symm_apply])
  let z : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) → F := x ∘ e
  have h_pos_im : z ∘ e.symm = x := funext fun l => by simp [z]
  let f : Fin (Fintype.card {i // i ∉ T}) →
      MvPolynomial (Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) F :=
    fun j => rename e.symm (map (algebraMap ℤ F) (ρ (denominator_bound_bound_expression_positivity j)))
  have heval : ∀ g : MvPolynomial ι ℤ,
      eval z (rename e.symm (map (algebraMap ℤ F) g)) = aeval x g := by
    intro g
    rw [eval_rename, h_pos_im, ← aeval_map_algebraMap F x g]
    rfl
  have hz : ∀ j, eval z (f j) = 0 := fun j => by rw [heval]; exact house_zero_eq_zero_house_function_and_theta_polynomials _ (denominator_bound_bound_expression_positivity j).2
  have hentry : ∀ j k,
      eval z (pderiv (Sum.inr k) (f j)) = aeval x (pderiv (denominator_bound_bound_expression_positivity k : ι) (ρ (denominator_bound_bound_expression_positivity j))) := by
    intro j k
    have hk : (Sum.inr k : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) = e.symm (denominator_bound_bound_expression_positivity k) := by
      rw [← heN, Equiv.symm_apply_apply]
    simp only [f]
    rw [hk, pderiv_rename e.symm.injective, pderiv_map, heval]
  have det_bound_divisibility : (Matrix.of fun i j => eval z (pderiv (Sum.inr j) (f i))).det ≠ 0 := by
    intro det_bound_divisibility
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det_bound_divisibility
    let v : ι → F := fun l => if h : l ∈ T then 0 else u (denominator_bound_bound_expression_positivity.symm ⟨l, h⟩)
    have h_intro_63 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have v_et_zero : ∀ s, v (eT s) = 0 := fun s => h_intro_63 _ (eT s).2
    have val_eq_u : ∀ k, v (denominator_bound_bound_expression_positivity k) = u k := fun k => by simp [v, (denominator_bound_bound_expression_positivity k).2]
    have hsum : ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
      intro i hi
      have h := congrFun hu (denominator_bound_bound_expression_positivity.symm ⟨i, hi⟩)
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [h_ramification_tower, heN, v_et_zero, val_eq_u, zero_mul, Finset.sum_const_zero, zero_add]
      simpa [Matrix.mulVec, dotProduct, hentry, mul_comm] using h
    exact hu0 (funext fun k => by rw [← val_eq_u, hinj v h_intro_63 hsum]; rfl)
  obtain ⟨φ, phi_bound, hφ⟩ := implicit_function_power_series_specialized f z hz det_bound_divisibility
  set a := Sum.elim
    (fun s => algebraMap F (MvPowerSeries (Fin T.card) F) (z (.inl s)) + MvPowerSeries.X s) φ
  have hconst : ∀ s, MvPowerSeries.constantCoeff (a s) = z s := by
    rintro (s | k)
    · simp [a, MvPowerSeries.algebraMap_apply]
    · simp [a, phi_bound]
  let scaling_equiv_on_projective_data := MvPowerSeries.renameEquiv F eT
  refine ⟨fun l => scaling_equiv_on_projective_data (a (e.symm l)), fun l => ?_, fun t => ?_, fun i hi => ?_⟩
  · simp [scaling_equiv_on_projective_data, MvPowerSeries.constantCoeff_rename, hconst, z]
  · change scaling_equiv_on_projective_data (a (e.symm t)) = _
    rw [symm_inl]
    simp [scaling_equiv_on_projective_data, a, z, h_ramification_tower, MvPowerSeries.rename_X]
  · have h := hφ (denominator_bound_bound_expression_positivity.symm ⟨i, hi⟩)
    simp only [f, Equiv.apply_symm_apply, aeval_rename, aeval_map_algebraMap F] at h
    have h_aeval_scaling : aeval (fun l => scaling_equiv_on_projective_data (a (e.symm l))) (ρ i) =
        scaling_equiv_on_projective_data.toRingHom (aeval (a ∘ e.symm) (ρ i)) :=
      (ring_hom_commutes_with_aeval_derivations_and_power_series_independence (R := ℤ) scaling_equiv_on_projective_data.toRingHom (fun r => by simp) _ _).symm
    rw [h_aeval_scaling]
    exact (congrArg scaling_equiv_on_projective_data.toRingHom h).trans (map_zero _)

theorem power_series_algebraic_independence_derivations_and_power_series_independence {ι F : Type} [Field F] [CharZero F]
    (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (ρ i) = 0) :
    bounded_height_framework.V.algebraic_independence_bounding.structure_equivalence_under_substitution (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) x ∧
      (∀ i ∉ T,
        aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ
        (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) :=
    IsFractionRing.injective _ _
  have is_unit_preserved_under_ring_map : ∀ P : MvPolynomial ι ℤ,
      aeval (fun l => algebraMap _ K (w l)) P = algebraMap _ K (aeval w P) := fun P =>
    (ring_hom_commutes_with_aeval_derivations_and_power_series_independence (algebraMap _ K) (fun r => by simp) w P).symm
  refine ⟨fun P hP => ?_, fun i hi => by rw [is_unit_preserved_under_ring_map, hw i hi, map_zero], ?_⟩
  ·
    have hP' : aeval (fun l => algebraMap _ K (w l)) P = 0 := by
      convert hP using 3 <;> exact Subsingleton.elim _ _
    rw [is_unit_preserved_under_ring_map, map_eq_zero_iff _ hinj] at hP'
    have h := ring_hom_commutes_with_aeval_derivations_and_power_series_independence (R := ℤ)
      (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) (fun r => by simp) w P
    rw [hP', map_zero] at h
    rw [show (fun s => MvPowerSeries.constantCoeff (w s)) = x from funext hw0] at h
    convert h.symm using 3
  ·
    rw [algebraicIndependent_iff]
    intro P hP
    have aeval_eq_sum_x : aeval (fun t : T => algebraMap _ K (w t)) P =
        algebraMap _ K (aeval (fun t : T => w t) P) :=
      (ring_hom_commutes_with_aeval_derivations_and_power_series_independence (algebraMap _ K) (fun r => RingHom.map_rat_algebraMap _ r) _ P).symm
    rw [aeval_eq_sum_x, map_eq_zero_iff _ hinj] at hP
    simp only [h_w_mem_t] at hP
    set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with q_zero_eq
    have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
        aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
      rw [q_zero_eq, ring_hom_commutes_with_aeval_derivations_and_power_series_independence _ (fun r => RingHom.map_rat_algebraMap _ r)]
      refine congrArg (fun g => aeval g P) (funext fun t => ?_)
      simp [MvPowerSeries.algebraMap_apply]
    rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
    have hshift := ring_hom_commutes_with_aeval_derivations_and_power_series_independence (R := ℚ)
      (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
      (fun r => RingHom.map_rat_algebraMap _ r) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
    rw [← q_zero_eq, hQ, map_zero] at hshift
    have map_sigma_eq : map (algebraMap ℚ F) P = 0 := by
      rw [← aeval_X_eq_map]
      simpa [MvPolynomial.algebraMap_apply] using hshift.symm
    exact MvPolynomial.map_injective _ (algebraMap ℚ F).injective (map_sigma_eq.trans (map_zero _).symm)

end valuation_height_bounds_4.derivations_and_power_series_independence
