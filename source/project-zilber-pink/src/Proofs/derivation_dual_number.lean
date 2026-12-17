import Proofs.etale_adjoin_lifting

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.existence_large_set
open MvPolynomial Set Function
open Algebra (adjoin subset_adjoin adjoin_le)
variable {k A B M κ τ : Type} [Field k] [CommRing A] [CommRing B] [CommRing M]

def is_derivation_subring_filter_adjoin (i : B →+* M) (δ : B → M) : Prop := (∀ a b, δ (a + b) = δ a + δ b) ∧ ∀ a b, δ (a * b) = i a * δ b + δ a * i b
variable {i : B →+* M} {δ : B → M}
theorem is_derivation_subring_filter_adjoin.integrable_zero_2 (h : is_derivation_subring_filter_adjoin i δ) : δ 0 = 0 := by simpa using h.1 0 0
theorem is_derivation_subring_filter_adjoin.one_2 (h : is_derivation_subring_filter_adjoin i δ) : δ 1 = 0 := by simpa using h.2 1 1
theorem is_derivation_subring_filter_adjoin.hom (h : is_derivation_subring_filter_adjoin i δ) : ∃ ψ : B →+* DualNumber M, ∀ a, (ψ a).fst = i a ∧ (ψ a).snd = δ a :=
  ⟨⟨⟨⟨fun a => .inl (i a) + .inr (δ a), by ext <;> simp [h.one_2]⟩, fun a b => by ext <;> simp [h.2]⟩,
    by ext <;> simp [h.integrable_zero_2], fun a b => by ext <;> simp [h.1]⟩, fun _ => by simp⟩
theorem derivation_is_inner_adjoint (ψ : B →+* DualNumber M) (h : ∀ a, (ψ a).fst = i a) : is_derivation_subring_filter_adjoin i fun a => (ψ a).snd :=
  ⟨fun a b => by simp, fun a b => by simp only [map_mul, DualNumber.snd_mul, h]⟩
theorem is_derivation_subring_filter_adjoin.aeval_eigenvalue_map [Algebra A B] (h : is_derivation_subring_filter_adjoin i δ) (c : ∀ a, δ (algebraMap A B a) = 0) (y : B) (P : Polynomial A) :
    δ (Polynomial.aeval y P) = i (Polynomial.aeval y P.derivative) * δ y := by
  induction P using Polynomial.induction_on with
  | C a => simp [c]
  | add _ _ u v => simp only [map_add, h.1, u, v, add_mul]
  | monomial n a u =>
    rw [pow_succ, ← mul_assoc, map_mul, h.2, u, Polynomial.derivative_mul (g := .X)]
    simp only [map_add, map_mul, Polynomial.derivative_X, Polynomial.aeval_X, map_one]
    ring
theorem is_derivation_subring_filter_adjoin.map_submodule_by_linear [Algebra A B] (h : is_derivation_subring_filter_adjoin i δ) (c : ∀ a, δ (algebraMap A B a) = 0) (x : τ → B) {b : τ}
    (hx : ∀ j, δ (x j) = i (aeval x (pderiv (R := A) b (X j)))) (P : MvPolynomial τ A) :
    δ (aeval x P) = i (aeval x (pderiv b P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [c]
  | add _ _ u v => simp only [map_add, h.1, u, v]
  | mul_X p j u => rw [map_mul, h.2, u, pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul, aeval_X, hx, add_comm]
theorem auxiliary_schwarz_lemma [Algebra A B] [IsDomain A] [CharZero A] [FaithfulSMul A B] {y : B} (h : IsAlgebraic A y) :
    ∃ P : Polynomial A, Polynomial.aeval y P = 0 ∧ Polynomial.aeval y P.derivative ≠ 0 := by
  obtain ⟨P, p0, p1⟩ := h
  induction e : P.natDegree using Nat.strong_induction_on generalizing P with | _ n ih
  by_contra z
  have : P.natDegree ≠ 0 := fun w => p0 (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero w] at p1 ⊢
    rw [(map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).1 ((Polynomial.aeval_C _ _).symm.trans p1), map_zero])
  exact z (ih _ (e ▸ Polynomial.natDegree_derivative_lt this) _ (Polynomial.derivative_ne_zero.2 this)
    (by_contra fun w => z ⟨P, p1, w⟩) rfl)
theorem is_derivation_subring_filter_adjoin.integrality_transfer_through_injective_map [Algebra A B] [IsDomain A] [CharZero A] [FaithfulSMul A B] [IsDomain M] (h : is_derivation_subring_filter_adjoin i δ) (j : Injective i)
    (c : ∀ a, δ (algebraMap A B a) = 0) {y : B} (a : IsAlgebraic A y) : δ y = 0 :=
  let ⟨P, p0, p1⟩ := auxiliary_schwarz_lemma a
  (mul_eq_zero_iff_left ((map_ne_zero_iff i j).2 p1)).1 ((h.aeval_eigenvalue_map c y P).symm.trans (p0.symm ▸ h.integrable_zero_2))
theorem field_formally_smooth_over_char_zero (A Ω : Type) [CommRing A] [IsDomain A] [CharZero A] [Field Ω] [Algebra A Ω] [FaithfulSMul A Ω] :
    Algebra.FormallySmooth A Ω := by
  let := FractionRing.liftAlgebra A Ω
  have := FractionRing.isScalarTower_liftAlgebra A Ω
  have := charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (FractionRing A) Ω
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth (FractionRing A) Ω := .of_algebraicIndependent_of_isSeparable hs.1
  have : Algebra.FormallySmooth A (FractionRing A) := .of_isLocalization (nonZeroDivisors A)
  exact .comp A (FractionRing A) Ω
theorem ring_hom_extension_integral {Ω : Type} [Field Ω] [CharZero Ω] {i : B →+* Ω} (j : Injective i) (ψ : B →+* DualNumber Ω)
    (h : ∀ a, (ψ a).fst = i a) : ∃ D, is_derivation_subring_filter_adjoin (RingHom.id Ω) D ∧ ∀ a, D (i a) = (ψ a).snd := by
  let := i.toAlgebra
  let := ψ.toAlgebra
  have : FaithfulSMul B Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 j
  have := j.isDomain
  have := i.charZero
  have := field_formally_smooth_over_char_zero B Ω
  let g : DualNumber Ω →ₐ[B] Ω := ⟨(TrivSqZeroExt.fstHom Ω Ω Ω).toRingHom, h⟩
  have s : Surjective g := fun x => ⟨.inl x, rfl⟩
  have n : IsNilpotent (RingHom.ker g) := ⟨2, by
    rw [pow_two]
    exact eq_bot_iff.2 (Ideal.mul_le.2 fun a u b v => TrivSqZeroExt.ext (by simp [show a.fst = 0 from u])
      (by simp [show a.fst = 0 from u, show b.fst = 0 from v]))⟩
  exact ⟨_, derivation_is_inner_adjoint (Algebra.FormallySmooth.liftOfSurjective (AlgHom.id B Ω) g s n).toRingHom
    (Algebra.FormallySmooth.liftOfSurjective_apply _ g s n), fun a => congrArg TrivSqZeroExt.snd (AlgHom.commutes _ a)⟩
theorem invariant_submodule_trivial [CharZero k] {J : Ideal (MvPolynomial τ k)} (h : ∀ b, ∀ p ∈ J, pderiv b p ∈ J) {p} (u : p ∈ J) (p0 : p ≠ 0) :
    J = ⊤ := by
  induction e : p.totalDegree using Nat.strong_induction_on generalizing p with | _ n ih
  by_cases z : ∃ b, pderiv b p ≠ 0
  · obtain ⟨b, z⟩ := z
    obtain ⟨d, d1, d2⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 z) fun s => s.sum fun _ e => e
    refine ih _ (d2.trans_lt (lt_of_lt_of_le ?_ ((le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul
      ((coeff_pderiv p d).symm.trans_ne (mem_support_iff.1 d1))))).trans_eq e))) (h b p u) z rfl
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl]
    exact lt_add_one _
  have : p.totalDegree = 0 := (totalDegree_eq_zero_iff _ p).2 fun d v b => by_contra fun w => z ⟨b, fun y => by
    have := coeff_pderiv (i := b) p (d - Finsupp.single b 1)
    rw [y, poly_radius_coeff_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 w))] at this
    exact mul_ne_zero (mem_support_iff.1 v) (Nat.cast_add_one_ne_zero _) this.symm⟩
  exact J.eq_top_of_isUnit_mem u (by_contra fun w => by
    simpa [this] using (small (a := 1) (by simpa using p0)).1 w)
theorem formally_unramified_implies_etale [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    [Algebra.FinitePresentation A B] [Algebra.FormallyUnramified A B] : Algebra.Etale A B := by
  refine Algebra.etaleLocus_eq_univ_iff_etale.1 (eq_univ_of_forall fun Q => ?_)
  obtain ⟨f, f1, P, φ, s⟩ := Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := A) Q.asIdeal
  refine Algebra.basicOpen_subset_etaleLocus_iff_etale.2 ?_ f1
  have f_i_nonzero := powers_le_nonZeroDivisors_of_noZeroDivisors (show f ≠ 0 from fun e => f1 (e ▸ zero_mem _))
  have := IsLocalization.isDomain_localization f_i_nonzero
  have : FaithfulSMul A (Localization.Away f) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq A B]
    exact (IsLocalization.injective _ f_i_nonzero).comp (FaithfulSMul.algebraMap_injective A B))
  have h := P.hasMap_X.map φ
  have n : IsIntegral A (φ P.X) := ⟨P.f, P.monic_f, h.1⟩
  obtain ⟨q, e⟩ := minpoly.isIntegrallyClosed_dvd n h.1
  obtain ⟨a, b, m, c⟩ := P.cond
  let P' : StandardEtalePair A := ⟨minpoly A (φ P.X), minpoly.monic n, P.g, q * a, q.derivative * a + q * b, m, by
    rw [← c, e, Polynomial.derivative_mul]; ring⟩
  have h' : P'.HasMap (φ P.X) := ⟨minpoly.aeval _ _, h.2⟩
  have h0 : P.HasMap P'.X := ⟨by rw [e, map_mul]; exact mul_eq_zero_of_left P'.hasMap_X.1 _, P'.hasMap_X.2⟩
  refine .of_equiv (.ofBijective (P'.lift _ h') ⟨(injective_iff_map_eq_zero _).2 fun w u => ?_, Surjective.of_comp
    (g := P.lift _ h0) (by rwa [show φ = (P'.lift _ h').comp (P.lift _ h0) from P.hom_ext (by simp)] at s)⟩)
  obtain ⟨p, l, v⟩ := StandardEtalePresentation.exists_mul_aeval_x_g_pow_eq_aeval_x ⟨P', P'.X, P'.hasMap_X, by
    rw [P'.lift_X_left]; exact bijective_id⟩ w
  obtain ⟨r, rfl⟩ := minpoly.isIntegrallyClosed_dvd n (p := p) (by
    rw [← P'.lift_X _ h', Polynomial.aeval_algHom_apply, ← v, map_mul, u, zero_mul])
  exact (P'.hasMap_X.2.pow l).mul_left_eq_zero.1 (v.trans ((map_mul _ _ _).trans (mul_eq_zero_of_left P'.hasMap_X.1 _)))
theorem alg_indep_from_vanishing [CharZero k] [Algebra k B] [Nontrivial B] {x : τ → B} (D : τ → B → B) (h1 : ∀ b, D b 0 = 0)
    (h2 : ∀ b p, D b (aeval x p) = aeval x (pderiv (R := k) b p)) : AlgebraicIndependent k x :=
  algebraicIndependent_iff.2 fun p u => by_contra fun n => RingHom.ker_ne_top (aeval (R := k) x)
    (invariant_submodule_trivial (fun b p v => (h2 b p).symm.trans ((congrArg _ v).trans (h1 b))) u n)
theorem aeval_ring_hom_etale [CharZero k] [Algebra k B] [IsDomain B] [Finite τ] [Finite κ] (x : τ → B) (z : κ → B)
    (hz : ∀ a, a ∈ adjoin k (range z)) (al : ∀ j, IsAlgebraic (adjoin k (range x)) (z j)) (D : τ → B → B)
    (h1 : ∀ b, is_derivation_subring_filter_adjoin (RingHom.id B) (D b)) (h2 : ∀ b p, D b (aeval x p) = aeval x (pderiv (R := k) b p)) :
    (aeval (R := k) x).toRingHom.Etale := by
  have := Fintype.ofFinite κ
  have := charZero_of_injective_algebraMap (algebraMap k (adjoin k (range x))).injective
  have ia : Algebra.IsAlgebraic (adjoin k (range x)) B := ⟨fun a => adjoin_le
    (S := (Subalgebra.algebraicClosure (adjoin k (range x)) B).restrictScalars k) (range_subset_iff.2 al) (hz a)⟩
  choose P p0 p1 using fun j => auxiliary_schwarz_lemma (al j)
  obtain ⟨⟨_, r1⟩, height_zero_real, c, hc⟩ := (ia.1 (∏ j, Polynomial.aeval (z j) (P j).derivative)).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => p1 j))
  obtain ⟨r, rfl⟩ := eta_in_adjoin_extension.1 r1
  let J : Ideal (MvPolynomial τ k) := ⟨⟨⟨{p | ∀ (M : Type) [CommRing M] (i : B →+* M) δ, is_derivation_subring_filter_adjoin i δ →
    (∀ q : MvPolynomial τ k, δ (aeval x q) = 0) → ∀ b, i (aeval x p) * δ b = 0}, fun u v M _ i δ d w b => by
      rw [map_add, map_add, add_mul, u M i δ d w, v M i δ d w, add_zero]⟩, fun M _ i δ _ _ b => by simp⟩,
    fun a p u M _ i δ d w b => by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, u M i δ d w, mul_zero]⟩
  have t : J = ⊤ := invariant_submodule_trivial (p := r) (fun b p u M _ i δ d w y => by
    obtain ⟨ψ, e⟩ := is_derivation_subring_filter_adjoin.hom (i := i) (δ := fun a => i (D b a)) ⟨fun _ _ => by simp [(h1 b).1], fun _ _ => by simp [(h1 b).2]⟩
    have := congrArg TrivSqZeroExt.snd (u _ ψ (fun a => .inl (δ a) + .inr (δ (D b a)))
      ⟨fun _ _ => by ext <;> simp [(h1 b).1, d.1], fun _ _ => by
        ext
        · simp [d.2, e]
        · simp [(h1 b).2, d.1, d.2, e]
          ring⟩ (fun q => by simp [h2, w]) y)
    rw [DualNumber.snd_mul, (e _).1, (e _).2, h2] at this
    simpa [u M i δ d w, -map_aeval] using this) (fun M _ i δ d w y => by
    induction hz y using Algebra.adjoin_induction with
    | mem _ u =>
      obtain ⟨j, rfl⟩ := u
      obtain ⟨a, e⟩ := (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans ⟨c, hc⟩
      rw [show aeval x r = _ from e, map_mul, mul_right_comm, ← d.aeval_eigenvalue_map (fun a => (eta_in_adjoin_extension.1 a.2).elim fun q v =>
        (congrArg δ v.symm).trans (w q)), p0, d.integrable_zero_2, zero_mul]
    | algebraMap a => rw [← aeval_C x, w, mul_zero]
    | add _ _ _ _ u v => rw [d.1, mul_add, u, v, add_zero]
    | mul _ _ _ _ u v => rw [d.2, mul_add, mul_left_comm, v, ← mul_assoc, u]; simp)
    fun e => height_zero_real (Subtype.ext (e ▸ map_zero _))
  let := (aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial τ k) B := .of_algebraMap_eq fun a => (aeval_C x a).symm
  have : FaithfulSMul (MvPolynomial τ k) B := (faithfulSMul_iff_algebraMap_injective _ _).2
    (alg_indep_from_vanishing D (fun b => (h1 b).integrable_zero_2) h2)
  have : Algebra.FiniteType k B := .of_surjective (aeval z) fun a => eta_in_adjoin_extension.1 (hz a)
  have : Algebra.FinitePresentation (MvPolynomial τ k) B := Algebra.FinitePresentation.of_finiteType.1
    (.of_restrictScalars_finiteType k _ _)
  have : Algebra.FormallyUnramified (MvPolynomial τ k) B := Algebra.FormallyUnramified.iff_comp_injective_of_small.2
    fun M _ _ I h f g e => AlgHom.ext fun y => by
      have q : ∀ a, f a - g a ∈ I := fun a => Ideal.Quotient.eq.1 (DFunLike.congr_fun e a)
      have := t.ge (Submodule.mem_top (x := 1)) M f (fun a => f a - g a) ⟨fun _ _ => by simp only [map_add]; ring,
        fun a b => by
          have : (f a - g a) * (f b - g b) = 0 := h.le (pow_two I ▸ Ideal.mul_mem_mul (q a) (q b))
          simp only [map_mul, RingHom.coe_coe]
          linear_combination -this⟩ (fun a => sub_eq_zero.2 ((f.commutes a).trans (g.commutes a).symm)) y
      simpa [sub_eq_zero] using this
  exact formally_unramified_implies_etale

end almost_complex_lattice_automorphic.existence_large_set
