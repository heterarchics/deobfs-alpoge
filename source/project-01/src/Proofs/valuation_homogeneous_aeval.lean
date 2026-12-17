import Proofs.mordell_lang_valuation_roth
import Proofs.tensor_transcendence_degree
import Proofs.trdeg_tower_formulas
import Proofs.derivation_extension_algebraic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

theorem valuation_lt_one_iff_reduction_valuation_roth_2 {K : Type} [Field K] (V : ValuationSubring K) (a : K) : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V :=
  V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem comap_valuation_lt_one {K L : Type} [Field K] [Field L] (V : ValuationSubring L) (f : K →+* L) (a : K) :
    (V.comap f).valuation a < 1 ↔ V.valuation (f a) < 1 := by
  simp [valuation_lt_one_iff_reduction_valuation_roth_2]
theorem ultrafilter_germ_valuation_subring {I K : Type} [Field K] (U : Ultrafilter I) (V : ValuationSubring K) :
    ∃ V' : ValuationSubring (Germ (U : Filter I) K), ∀ a : I → K, ((a : Germ (U : Filter I) K) ∈ V' ↔ ∀ᶠ k in U, a k ∈ V) ∧
      (V'.valuation (a : Germ (U : Filter I) K) < 1 ↔ ∀ᶠ k in U, V.valuation (a k) < 1) := by
  let V' : ValuationSubring (Germ (U : Filter I) K) :=
    { carrier := {a | Germ.LiftPred (· ∈ V) a}
      mul_mem' := fun {a b} => Germ.inductionOn₂ a b fun f g hf hg => (Eventually.and hf hg).mono fun k h => V.mul_mem _ _ h.1 h.2
      add_mem' := fun {a b} => Germ.inductionOn₂ a b fun f g hf hg => (Eventually.and hf hg).mono fun k h => V.add_mem _ _ h.1 h.2
      one_mem' := Eventually.of_forall fun _ => V.one_mem
      zero_mem' := Eventually.of_forall fun _ => V.zero_mem
      neg_mem' := fun {a} => Germ.inductionOn a fun f hf => Eventually.mono hf fun k h => V.neg_mem _ h
      mem_or_inv_mem' := fun a => Germ.inductionOn a fun f =>
        Ultrafilter.eventually_or.1 (Eventually.of_forall fun k => V.mem_or_inv_mem (f k)) }
  refine ⟨V', fun a => ⟨Iff.rfl, ?_⟩⟩
  simp only [valuation_lt_one_iff_reduction_valuation_roth_2, Ultrafilter.eventually_or, Ultrafilter.eventually_not]
  exact or_congr Germ.coe_eq Iff.rfl

theorem aeval_homogeneous_scaling_reduction_valuation_roth_2 {ι R K : Type} [CommSemiring R] [CommSemiring K] [Algebra R K] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) : aeval (fun i => c * y i) P = c ^ m * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum] at hw
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring
theorem ideal_contains_homogeneous_components {ι k : Type} [Field k] {I : Ideal (MvPolynomial ι k)} {P : MvPolynomial ι k}
    (h : ∀ m, homogeneousComponent m P ∈ I) : P ∈ I := by
  rw [← sum_homogeneousComponent P]
  exact I.sum_mem fun m _ => h m
theorem aeval_commutes_with_algebra_map_reduction_valuation_roth {ι k A B : Type} [CommSemiring k] [CommSemiring A] [CommSemiring B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (z : ι → A) (P : MvPolynomial ι k) :
    aeval (fun i => algebraMap A B (z i)) P = algebraMap A B (aeval z P) := aeval_algebraMap_apply B z P
theorem transcendental_homogeneous_component_vanishing {ι k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower k F Ω] {c : Ω} (hc : Transcendental F c) (z : ι → F) {P : MvPolynomial ι k}
    (h : aeval (fun i => c * algebraMap F Ω (z i)) P = 0) (m : ℕ) : aeval z (homogeneousComponent m P) = 0 := by
  have : ∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (aeval z (homogeneousComponent i P)) = 0 := by
    refine transcendental_iff.1 hc _ ?_
    rw [← h]
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [map_sum, Polynomial.aeval_monomial, aeval_homogeneous_scaling_reduction_valuation_roth_2 (homogeneousComponent_isHomogeneous _ _),
      aeval_commutes_with_algebra_map_reduction_valuation_roth, mul_comm]
  by_cases hm : m ∈ Finset.range (P.totalDegree + 1)
  · simpa [Polynomial.coeff_monomial, hm] using congrArg (Polynomial.coeff · m) this
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hm), map_zero]
theorem aeval_preserves_subring_reduction_valuation_roth {ι k Ω : Type} [CommRing k] [CommRing Ω] [Algebra k Ω] (A : Subring Ω) {y : ι → Ω} (hy : ∀ i, y i ∈ A)
    {P : MvPolynomial ι k} (hP : ∀ α, algebraMap k Ω (P.coeff α) ∈ A) : aeval y P ∈ A := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun α _ => mul_mem (hP α) (prod_mem fun i _ => pow_mem (hy i) _)
theorem ring_hom_commutes_with_aeval_reduction_valuation_roth {ι k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (ρ : A →+* B)
    (y : ι → A) {P : MvPolynomial ι k} (hP : ∀ α, ρ (algebraMap k A (P.coeff α)) = algebraMap k B (P.coeff α)) :
    ρ (aeval y P) = aeval (ρ ∘ y) P := by
  simp only [aeval_def, eval₂_eq, map_sum, map_mul, map_prod, map_pow, hP, Function.comp_apply]
theorem alg_equiv_preserves_witt_ideal {ι k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (y : ι → K) :
    witt_ideal k (φ ∘ y) = witt_ideal k y := by
  ext P
  exact (Eq.congr_left (comp_aeval_apply y φ P).symm).trans (map_eq_zero φ)
theorem alg_indep_cardinal_bound {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (E : IntermediateField k Ω) (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (h : ∀ i, IsAlgebraic E (x i)) : Cardinal.mk ι ≤ Algebra.trdeg k E := by
  have := C.trdeg_tower_formula k E (algebraicClosure E Ω)
  rw [trdeg_eq_zero (R := E), add_zero] at this
  rw [this]
  exact AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => (⟨x i, mem_algebraicClosure_iff.2 (h i)⟩ : algebraicClosure E Ω))
    (AlgebraicIndependent.of_comp ((algebraicClosure E Ω).val.restrictScalars k) hx)
theorem transcendence_degree_le_cardinal_reduction_valuation_roth {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (s : Set Ω) : sqrt_eight_lambda_eta k s ≤ Cardinal.mk s := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (adjoin k s)
  have h := (AlgebraicIndependent.matroid k Ω).cRk_le_cardinalMk s
  rw [← Matroid.cRk_closure] at h
  have h1 := hb.1.map' (f := (adjoin k s).val) Subtype.val_injective
  rw [sqrt_eight_lambda_eta, ← hb.cardinalMk_eq_trdeg, ← Cardinal.mk_range_eq _ h1.injective]
  refine le_trans (Matroid.Indep.cardinalMk_le_cRk_of_subset (AlgebraicIndependent.matroid_indep_iff.2 h1.to_subtype_range) ?_) h
  rintro _ ⟨i, rfl⟩
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (i : adjoin k s))
theorem equal_trdeg_extension_is_algebraic {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E Φ : IntermediateField k Ω} (h : E ≤ Φ) {t : ℕ}
    (h1 : Algebra.trdeg k E = t) (h2 : Algebra.trdeg k Φ = t) : ∀ a ∈ Φ, IsAlgebraic E a := C.zero_trdeg_implies_algebraic h (by
  have := C.trdeg_extension_additivity h
  rw [h1, h2, add_comm] at this
  exact nonpos_iff_eq_zero.1 ((Cardinal.add_nat_le_add_nat_iff t).1 (by rw [zero_add, this])))
theorem is_algebraic_trans_reduction_valuation_roth {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E Φ : IntermediateField k Ω}
    (h : ∀ a ∈ Φ, IsAlgebraic E a) {a : Ω} (ha : IsAlgebraic Φ a) : IsAlgebraic E a := by
  have : IsAlgebraic (algebraicClosure E Ω) a := IsAlgebraic.tower_top_of_subalgebra_le (A := Φ.toSubalgebra)
    (B := ((algebraicClosure E Ω).restrictScalars k).toSubalgebra) (fun a h' => mem_algebraicClosure_iff.2 (h a h')) ha
  exact this.restrictScalars E
theorem shift_invariant_set_preserved {s : Set ℕ} (h : multivariate_ideal_membership s) (b : ℤ) : multivariate_ideal_membership {k : ℕ | ((k : ℤ) + b).toNat ∈ s} := by
  obtain ⟨c, rfl | rfl⟩ := b.eq_nat_or_neg
  · exact (has_bounded_density_shift_iff s c).2 h
  · refine (has_bounded_density_shift_iff _ c).1 (h.mono fun k hk => ?_)
    simpa using hk
theorem ultrafilter_eventually_bounded_below {W : Ultrafilter ℕ} (hW : ∀ s, multivariate_ideal_membership s → s ∉ W) (c : ℕ) : ∀ᶠ k in W, c ≤ k :=
  (Ultrafilter.eventually_not.2 (hW _ (multivariate_ideal_membership.finite_set_has_bounded_density (Set.finite_lt_nat c)))).mono fun _ h => not_lt.1 h

section
variable {k : Type} [Field k] (S : geometric_setup_reduction_valuation_roth k) {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
theorem iterate_map_commutes_with_ring_hom (ρ : K →+* L) (h : ∀ i α, ρ (algebraMap k K ((S.F i).coeff α)) = algebraMap k L ((S.F i).coeff α))
    (J : ℕ) (y : S.ι → K) : S.primrec_fst_of_tuple^[J] (ρ ∘ y) = ρ ∘ S.primrec_fst_of_tuple^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (ring_hom_commutes_with_aeval_reduction_valuation_roth ρ _ (h i)).symm
theorem iterate_map_commutes_with_alg_equiv (φ : K →ₐ[k] L) (J : ℕ) (y : S.ι → K) : S.primrec_fst_of_tuple^[J] (φ ∘ y) = φ ∘ S.primrec_fst_of_tuple^[J] y :=
  iterate_map_commutes_with_ring_hom S φ.toRingHom (fun _ _ => φ.commutes _) J y
theorem iterate_map_shift_identity (w : ℕ → S.ι → K) (h : ∀ u, S.primrec_fst_of_tuple (w (u + 1)) = w u) (u J : ℕ) : S.primrec_fst_of_tuple^[J] (w (u + J)) = w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, h, ih]
theorem iterate_map_preserves_subring (A : Subring K) (h : ∀ i α, algebraMap k K ((S.F i).coeff α) ∈ A) (J : ℕ) {y : S.ι → K}
    (hy : ∀ i, y i ∈ A) : ∀ i, S.primrec_fst_of_tuple^[J] y i ∈ A := by
  induction J with
  | zero => exact hy
  | succ J ih => rw [Function.iterate_succ_apply']; exact fun i => aeval_preserves_subring_reduction_valuation_roth A ih (h i)
variable [IsAlgClosed k]
theorem iterate_map_preserves_support_property {y : S.ι → K} (h : S.is_pull_family y) (J : ℕ) : S.is_pull_family (S.primrec_fst_of_tuple^[J] y) :=
  Function.Iterate.rec S.is_pull_family h (fun _ h => h.primrec_fst_of_tuple) J
theorem transcendence_degree_quotient_eq_n : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.gen_from_step_converse
  rw [← (S.spanning_set_iff_vanishing hy.ge).1 hy, D.eq_trdeg_quotient, show witt_ideal k y = S.I from hy]
theorem valuation_subring_membership_by_iteration (O : ValuationSubring K) (hO : Over k O) (J : ℕ) {y : S.ι → K} (h : S.is_pull_family y)
    (hy : ∀ i, S.primrec_fst_of_tuple^[J] y i ∈ O) : ∀ i, y i ∈ O := by
  induction J generalizing y with
  | zero => exact hy
  | succ J ih =>
    refine fun i => (D.integral_iff_valuation_subring _ _).1 (S.integral_element_under_transform h i) O fun a ha => ?_
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact aeval_preserves_subring_reduction_valuation_roth O.toSubring (ih h.primrec_fst_of_tuple hy) fun _ => hO _
end

section
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
theorem aeval_zero_iff_eventually_rep_zero {τ : Type} (y : τ → σ.Q) (P : MvPolynomial τ dual_algebraic_closure_Q) :
    aeval y P = 0 ↔ ∀ᶠ i in σ.U, aeval (fun j => σ.rep (y j) i) P = 0 := by
  rw [← eventually_const (f := (σ.U : Filter σ.I)) (p := aeval y P = 0)]
  exact eventually_congr (((σ.rep_ring_hom_properties (aeval y P) 0 0 0).and (σ.rep_aeval y P)).mono fun i h => by
    rw [← h.2, h.1.2.2.2.2.2])
theorem rep_of_iterated_map_eq_iteration (S : graded_system dual_algebraic_closure_Q) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.orbit_action S x n j) i) = S.primrec_fst_of_tuple^[n i] x :=
  (eventually_all.2 fun j => σ.rep_of_coe_eventually_eq fun i => S.primrec_fst_of_tuple^[n i] x j).mono fun _ h => funext h
theorem aeval_zero_iff_eventually_eval_zero_reduction_valuation_roth (S : graded_system dual_algebraic_closure_Q) (x) (n : σ.I → ℕ) (P : S.R) :
    aeval (σ.orbit_action S x n) P = 0 ↔ ∀ᶠ i in σ.U, eval (S.primrec_fst_of_tuple^[n i] x) P = 0 :=
  (aeval_zero_iff_eventually_rep_zero _ P).trans (eventually_congr ((rep_of_iterated_map_eq_iteration S x n).mono fun i h => by rw [h]; rfl))
theorem constructed_element_well_defined (S : graded_system dual_algebraic_closure_Q) (x) {n n' : σ.I → ℕ} (h : ∀ᶠ i in σ.U, n i = n' i) : σ.orbit_action S x n = σ.orbit_action S x n' :=
  funext fun _ => Germ.coe_eq.2 (h.mono fun i h => by simp only [h])
theorem constructed_element_nonzero_reduction_valuation_roth (S : graded_system dual_algebraic_closure_Q) {x} (hx : S.strong_nondegeneracy x) (n : σ.I → ℕ) : σ.orbit_action S x n ≠ 0 := fun h => by
  obtain ⟨i, hi⟩ := (eventually_all.2 fun j => (aeval_zero_iff_eventually_eval_zero_reduction_valuation_roth S x n (X j)).1 (by simp [h])).exists
  exact S.nonzero_locus_dense hx (n i) (funext fun j => by simpa using hi j)
theorem ideal_containment_eventually {τ : Type} [Finite τ] {D : Ideal (MvPolynomial τ dual_algebraic_closure_Q)} {y : τ → σ.Q} (h : D ≤ witt_ideal dual_algebraic_closure_Q y) :
    ∀ᶠ i in σ.U, D ≤ witt_ideal dual_algebraic_closure_Q fun j => σ.rep (y j) i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian D
  exact ((eventually_all_finset s).2 fun P hP => (aeval_zero_iff_eventually_rep_zero y P).1 (h (Submodule.subset_span hP))).mono fun i hi =>
    Submodule.span_le.2 hi
theorem embed_val_zero_eq_zero (e : σ.valuation_ring_structure Ω) : e.val 0 = 0 := (e.val_equals_phi 0).trans (map_zero _)
theorem embed_val_one_eq_one (e : σ.valuation_ring_structure Ω) : e.val 1 = 1 := (e.val_equals_phi 1).trans (map_one _)
theorem kernel_inequality_under_embedding (e : σ.valuation_ring_structure Ω) {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) : witt_ideal dual_algebraic_closure_Q y ≤ witt_ideal dual_algebraic_closure_Q (e.val ∘ y) :=
  fun P (h : aeval y P = 0) => ((e.val_phi_aeval hy P).2.symm.trans (by rw [h, embed_val_zero_eq_zero]) :)
theorem iterate_commutes_with_embedding (e : σ.valuation_ring_structure Ω) (S : graded_system dual_algebraic_closure_Q) {y : S.ι → Ω} (hy : ∀ i, y i ∈ e.O) (J : ℕ) :
    S.primrec_fst_of_tuple^[J] (e.val ∘ y) = e.val ∘ S.primrec_fst_of_tuple^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (e.val_phi_aeval (iterate_map_preserves_subring S.togeometric_setup_reduction_valuation_roth e.O.toSubring (fun _ _ => e.lift_to_over_mk _) J hy) _).2.symm
end

end
end reduction_valuation_roth
