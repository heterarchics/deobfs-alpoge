module
public import Proofs.linear_form_iteration
public import Proofs.iterated_growth_bound_2
public import Proofs.integral_extension

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace polynomial_encoding_degree
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def sections_to_ring_hom {E A : Type} [Field E] [CommRing A] [Algebra E A] {r : ℕ} (a : Fin r → A) (s : A) :
    Polynomial (MvPolynomial (Fin r) E) →ₐ[E] A :=
  { Polynomial.eval₂RingHom (aeval a).toRingHom s with
    commutes' := fun c => by simp [Polynomial.algebraMap_apply] }

theorem algebraic_extension_homomorphism_compatibility {E A Ω M ι : Type} [Field E] [CommRing A] [Algebra E A] [Field Ω] [Algebra E Ω]
    [Field M] [IsAlgClosed M] [Algebra E M] (f : A →ₐ[E] Ω) (g : A →ₐ[E] M) (hfg : ∀ a, f a = 0 → g a = 0)
    (w : ι → Ω) (hw : ∀ i, IsIntegral (↥f.range) (w i)) :
    ∃ z : ι → M, ∀ (q : MvPolynomial ι E) (p : A), aeval w q = f p → aeval z q = g p := by
  classical
  let R := f.range
  let φ : R →ₐ[E] M :=
    (Ideal.Quotient.liftₐ (RingHom.ker f) g fun a ha => hfg a ha).comp
      (Ideal.quotientKerEquivRange f).symm.toAlgHom
  have hφ : ∀ p, φ (f.rangeRestrict p) = g p := by
    intro p
    have e : (Ideal.quotientKerEquivRange f).symm (f.rangeRestrict p) = Ideal.Quotient.mk _ p := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change Ideal.Quotient.liftₐ (RingHom.ker f) g (fun a ha => hfg a ha) ((Ideal.quotientKerEquivRange f).symm (f.rangeRestrict p)) = g p
    rw [e]
    rfl
  let S := Algebra.adjoin R (Set.range w)
  have hS : ∀ s : S, IsIntegral R (s : Ω) := fun s =>
    (Algebra.adjoin_le (S := integralClosure R Ω) (Set.range_subset_iff.2 fun i => hw i)) s.2
  obtain ⟨ψ, hψ, -⟩ := def_main_prop_3.cast_succ_2 (R := R) (S := S) (F := Ω) (L := M) Subtype.val_injective S.val 1
    one_ne_zero (fun s => ⟨0, by rw [pow_zero, one_smul]; exact hS s⟩) φ.toRingHom (by simp)
  let ws : ι → S := fun i => ⟨w i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let θ : MvPolynomial ι E →+* S := eval₂Hom ((algebraMap R S).comp (algebraMap E R)) ws
  have h1 : ∀ q, (θ q : Ω) = aeval w q := fun q => by
    have := map_eval₂Hom ((algebraMap R S).comp (algebraMap E R)) ws (S.val.toRingHom) q
    exact this
  have h2 : ∀ q, ψ (θ q) = aeval (fun i => ψ (ws i)) q := fun q => by
    have hc : ψ.comp ((algebraMap R S).comp (algebraMap E R)) = algebraMap E M := RingHom.ext fun e => by
      change (ψ.comp (algebraMap R S)) (algebraMap E R e) = _
      rw [hψ]
      exact φ.commutes e
    rw [map_eval₂Hom, hc, aeval_def, coe_eval₂Hom]
  refine ⟨fun i => ψ (ws i), fun q p h => ?_⟩
  have e : θ q = algebraMap R S (f.rangeRestrict p) := Subtype.ext (by rw [h1, h]; rfl)
  rw [← h2, e, ← RingHom.comp_apply, hψ]
  exact hφ p

theorem schmidt_subspace_thm_polynomial_encoding_degree {E Ω L ι : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω] [Field L]
    [Algebra E L] [Fintype ι] {r : ℕ} {y : Fin r → Ω} {w : ι → Ω}
    {ℓ : Fin r → ι → E} (hℓ : ∀ k, y k = ∑ i, algebraMap E Ω (ℓ k i) * w i) {D : ℕ}
    (hint : ∀ i, ∃ W : Polynomial (MvPolynomial (Fin r) E), W.Monic ∧ W.natDegree ≤ D ∧
      W.eval₂ (aeval y).toRingHom (w i) = 0)
    (P : (ι → ℕ) → Polynomial (MvPolynomial (Fin r) E))
    (hP : ∀ t, (P t).Monic ∧ (P t).eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 ∧
      ∀ Q : Polynomial (MvPolynomial (Fin r) E), Q.eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 → P t ∣ Q)
    {x : ι → L} (hx : ∀ t : ι → ℕ, (∀ i, t i ≤ D ^ Fintype.card ι) → aeval x (constraint_vector ℓ (P t) t) = 0) :
    def_specialization E w x := by
  classical
  let M := AlgebraicClosure L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap L M).injective
  let x' : ι → M := fun i => algebraMap L M (x i)
  have hx' : ∀ q : MvPolynomial ι E, aeval x' q = algebraMap L M (aeval x q) := fun q =>
    aeval_algebraMap_apply M x q
  suffices homogeneous_submodule_as_span : def_specialization E w x' by
    intro q hq
    have := homogeneous_submodule_as_span q hq
    rw [hx'] at this
    exact (map_eq_zero_iff _ (algebraMap L M).injective).1 this
  intro q0 zero_character_bounded_denominator
  by_contra kernel_nonzero
  have homogeneous_submodule_as_span : ∀ z : ι → M, def_specialization E w z → z ≠ x' := fun z hz h => kernel_nonzero (h ▸ hz q0 zero_character_bounded_denominator)
  choose W h_int_structure zero_le_w_mul_d h_w_nonneg using hint
  let v : Fin r → M := fun k => ∑ i, algebraMap E M (ℓ k i) * x' i
  let Φ := Fintype.piFinset fun i => ((W i).map (aeval v).toRingHom).roots.toFinset
  have key : ∀ t : ι → ℕ, (∀ i, t i ≤ D ^ Fintype.card ι) →
      ∃ z ∈ Φ, z ≠ x' ∧ ∑ i, (t i : M) * z i = ∑ i, (t i : M) * x' i := by
    intro t ht
    let eval_general := sections_to_ring_hom (E := E) y (∑ i, (t i : Ω) * w i)
    let mv_eval_with_integer_and_ring_vars := sections_to_ring_hom (E := E) v (∑ i, (t i : M) * x' i)
    have theta_in_nonunits : mv_eval_with_integer_and_ring_vars (P t) = 0 := by
      have := hx' (constraint_vector ℓ (P t) t)
      rw [hx t ht, map_zero, aeval_vanishing_or_group_law] at this
      exact this
    have existence_of_differentiable_determinant_function : ∀ a, eval_general a = 0 → mv_eval_with_integer_and_ring_vars a = 0 := fun a ha => by
      obtain ⟨c, rfl⟩ := (hP t).2.2 a ha
      rw [map_mul, theta_in_nonunits, zero_mul]
    have hw : ∀ i, IsIntegral (↥eval_general.range) (w i) := fun i => by
      let ρ : MvPolynomial (Fin r) E →+* eval_general.range := eval_general.rangeRestrict.toRingHom.comp Polynomial.C
      have hρ : (algebraMap eval_general.range Ω).comp ρ = (aeval y).toRingHom :=
        RingHom.ext fun c => Polynomial.eval₂_C _ _
      refine ⟨(W i).map ρ, (h_int_structure i).map ρ, ?_⟩
      rw [Polynomial.eval₂_map, hρ]
      exact h_w_nonneg i
    obtain ⟨z, hz⟩ := algebraic_extension_homomorphism_compatibility eval_general mv_eval_with_integer_and_ring_vars existence_of_differentiable_determinant_function w hw
    have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : (fun k => ∑ i, algebraMap E M (ℓ k i) * z i) = v := funext fun k => by
      have := hz (submodule_x ℓ k) (Polynomial.C (X k)) (by simp [eval_general, sections_to_ring_hom, submodule_x, hℓ])
      simpa [mv_eval_with_integer_and_ring_vars, sections_to_ring_hom, submodule_x, v] using this
    refine ⟨z, Fintype.mem_piFinset.2 fun i => ?_, fun h => homogeneous_submodule_as_span z (fun q hq => ?_) h, ?_⟩
    · have := hz (constraint_vector ℓ (W i) (Pi.single i 1)) 0 (by
        rw [aeval_vanishing_or_group_law, map_zero]
        simp only [← hℓ, Pi.single_apply]
        simpa using h_w_nonneg i)
      rw [aeval_vanishing_or_group_law, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, map_zero] at this
      simp only [Pi.single_apply] at this
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((h_int_structure i).map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map]
      simpa using this
    · simpa using hz q 0 (by simpa using hq)
    · have := hz (scaled_linear_polynomial t) Polynomial.X (by simp [scaled_linear_polynomial, eval_general, sections_to_ring_hom])
      simpa [scaled_linear_polynomial, mv_eval_with_integer_and_ring_vars, sections_to_ring_hom] using this
  have hcard : Φ.card ≤ D ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    calc ∏ i, ((W i).map (aeval v).toRingHom).roots.toFinset.card ≤ ∏ _i : ι, D :=
          Finset.prod_le_prod fun i _ =>
            (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
              ((Polynomial.natDegree_map_le).trans (zero_le_w_mul_d i)))
      _ = D ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
  let H : MvPolynomial ι M := ∏ φ ∈ Φ.erase x', ∑ i, C (φ i - x' i) * X i
  have h_alg_indep_apply : H ≠ 0 := Finset.prod_ne_zero_iff.2 fun φ hφ h0 => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Finset.ne_of_mem_erase hφ)
    have := congrArg (eval (Pi.single i 1)) h0
    simp [Pi.single_apply] at this
    exact hi (sub_eq_zero.1 this)
  have h_diff_on_ball_4 : H.totalDegree ≤ D ^ Fintype.card ι := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun φ _ => ?_).trans ?_
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      simp only [totalDegree_C, totalDegree_X, zero_add, le_refl]
    · rw [smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans hcard
  obtain ⟨c, hc, h_measure_bound⟩ := step_unconditional_bound_b.exists_nonvanishing_evaluation_bounded h_alg_indep_apply h_diff_on_ball_4
  obtain ⟨z, key_bound, hzx, hz⟩ := key c hc
  refine h_measure_bound ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hzx, key_bound⟩) ?_
  simp only [map_sum, map_mul, eval_C, eval_X, sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  simpa [mul_comm] using hz

end polynomial_encoding_degree
end valuation_height_bounds_4.derivation_height_main
