import Proofs.p_adic_ring_extension
import Proofs.hensel_ring_adic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.R
open pade_approximation_main.E
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open MvPolynomial (eval₂Hom eval₂Hom_X' X)
open TrivSqZeroExt (inl inr)
open scoped TensorProduct

variable {p n : ℕ} {R S T A B σ : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
abbrev ev (t : σ → R) : MvPolynomial σ ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem ring_hom_ext_on_generators {g g' : MvPolynomial σ ℤ →+* R} (h : ∀ i, g (X i) = g' (X i)) : g = g' := MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) h
theorem comp_ev_commutes (φ : R →+* A) (t : σ → R) : φ.comp (ev t) = ev (φ ∘ t) := ring_hom_ext_on_generators (by simp)
theorem etale_composed_etale {f : A →+* B} {g : B →+* T} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale := RingHom.Etale.stableUnderComposition _ _ a b
theorem etale_of_quotient_map {f : A →+* B} (h : f.Etale) : frame_structure_pade_approximation_main p f := by algebraize [f]; exact integral_over_subfield
theorem etale_map_preserves_regular_elements {f : A →+* B} (h : f.Etale) {a : A} (r : IsRegular a) : IsRegular (f a) := by algebraize [f]; exact flat_map_preserves_regular r
theorem extend_v_to_sum_type {f : S →+* R} (h : f.Etale) (ε : B →+* A) (s : Function.Surjective ε) (k : IsAdicComplete (RingHom.ker ε) B) (x : S →+* B)
    (z : R →+* A) (e : z.comp f = ε.comp x) : ∃ θ : R →+* B, (∀ a, ε (θ a) = z a) ∧ θ.comp f = x := by
  algebraize [f, x]
  let r := RingHom.quotientKerEquivOfSurjective s
  obtain ⟨ψ, e'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := S) (I := RingHom.ker ε)
    ⟨r.symm.toRingHom.comp z, fun a => r.symm_apply_eq.2 (DFunLike.congr_fun e a)⟩
  exact ⟨ψ, fun u => (r.symm_apply_eq.1 (DFunLike.congr_fun e' u).symm).symm, ψ.comp_algebraMap⟩
theorem etale_separation_mod_ideal {f : S →+* R} (h : f.Etale) {J : Ideal B} (k : IsHausdorff J B) {g g' : R →+* B} (e : g.comp f = g'.comp f)
    (m : ∀ a, g a - g' a ∈ J) : g = g' := by
  algebraize [f, g.comp f]
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext_of_iInf (R := S) (g₁ := ⟨g, fun _ => rfl⟩)
    (g₂ := ⟨g', fun r => (DFunLike.congr_fun e r).symm⟩) J (by simpa using k.iInf_pow_smul) fun z => Ideal.Quotient.eq.2 (m z))
theorem adic_completeness_via_equiv (e : B ≃+ (σ → A)) (c : IsAdicComplete (I p A) A) : IsAdicComplete (I p B) B := by
  have a : ∀ {B : Type} [CommRing B] n (x y : B), x ≡ y [SMOD (I p B ^ n • ⊤ : Submodule B B)] ↔ ∃ w, x - y = p ^ n • w := fun n x y => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [nsmul_eq_mul, Nat.cast_pow]; rfl
  have b : ∀ n (x y : B), x ≡ y [SMOD (I p B ^ n • ⊤ : Submodule B B)] ↔ ∀ i, e x i ≡ e y i [SMOD (I p A ^ n • ⊤ : Submodule A A)] :=
    fun n x y => by
      simp only [a]
      refine ⟨fun ⟨w, h⟩ i => ⟨e w i, by rw [← Pi.sub_apply, ← map_sub, h, map_nsmul]; rfl⟩, fun h => ?_⟩
      choose w h using h
      exact ⟨e.symm w, e.injective (by rw [map_sub, map_nsmul, e.apply_symm_apply]; exact funext h)⟩
  refine (isAdicComplete_iff _ _).2 ⟨⟨fun x h => e.map_eq_zero_iff.1 (funext fun i => c.toIsHausdorff.haus _ fun n => by
    simpa using (b n x 0).1 (h n) i)⟩, ⟨fun f h => ?_⟩⟩
  choose L hL using fun i => c.toIsPrecomplete.prec (f := fun n => e (f n) i) fun l => (b _ _ _).1 (h l) i
  exact ⟨e.symm L, fun n => (b _ _ _).2 fun i => by rw [e.apply_symm_apply]; exact hL i n⟩
theorem core_morphism_map {g : A →+* B} (h : g.Etale) {P Q : Ideal B} (a : P.IsPrime) (b : Q.IsPrime) (l : P ≤ Q) (l' : Q.comap g ≤ P.comap g) : P = Q := by
  algebraize [g]
  exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) P Q l (le_antisymm (Ideal.comap_mono l) l')
theorem integrality_transfer_through_injective_map [IsDomain B] {g : A →+* B} (h : g.Etale) {f : B} (n : f ≠ 0) : ∃ a, g a ≠ 0 ∧ f ∣ g a := by_contra fun q => by
  obtain ⟨Q, b, l, d⟩ := Ideal.exists_le_prime_disjoint (span {f}) (((nonZeroDivisors B).comap g).map g) (Set.disjoint_left.2 (by
    rintro _ m ⟨a, b, rfl⟩
    exact q ⟨a, nonZeroDivisors.ne_zero b, Ideal.mem_span_singleton.1 m⟩))
  exact n ((core_morphism_map h Ideal.isPrime_bot b bot_le fun a m => by_contra fun z =>
    Set.disjoint_left.1 d m ⟨a, mem_nonZeroDivisors_of_ne_zero z, rfl⟩).ge (l (Ideal.mem_span_singleton_self f)))
theorem p_adic_norm_formula [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] {f : A →+* B} (h : f.Etale) : IsIntegrallyClosed B := by
  algebraize [f]
  let K := FractionRing A
  have : IsFractionRing B (B ⊗[A] K) := (IsLocalization.iff_of_le_of_exists_dvd (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) _
    (by rintro _ ⟨a, m, rfl⟩; exact (etale_map_preserves_regular_elements h (isRegular_iff_mem_nonZeroDivisors.2 m)).mem_nonZeroDivisors) fun b m =>
      let ⟨a, a1, a2⟩ := integrality_transfer_through_injective_map h (nonZeroDivisors.ne_zero m)
      ⟨_, ⟨a, mem_nonZeroDivisors_of_ne_zero fun e => a1 (e ▸ map_zero f), rfl⟩, a2⟩).1 inferInstance
  refine (isIntegrallyClosed_iff (B ⊗[A] K)).2 fun {z} i => ?_
  obtain ⟨x, e⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := B) (B := K)).2 ⟨z, i⟩
  obtain rfl := congrArg Subtype.val e
  clear e i
  induction x with
  | add x y a b => rw [map_add]; exact (algebraMap B (B ⊗[A] K)).range.add_mem a b
  | tmul b a =>
    obtain ⟨a', e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral a.2
    refine ⟨a' • b, ?_⟩
    show (a' • b) ⊗ₜ 1 = b ⊗ₜ a.1
    rw [TensorProduct.smul_tmul, ← e, Algebra.algebraMap_eq_smul_one]
theorem affine_set (c : subspace_data_structure p A) [IsDomain (A ⧸ I p A)] : IsDomain A := by
  classical
  have f : ∀ a : A, a ≠ 0 → ∃ k b, a = p ^ k * b ∧ mk (I p A) b ≠ 0 := fun a n => by
    have h : ∃ k, ¬ (p : A) ^ (k + 1) ∣ a := not_forall.1 fun d => n (eq_zero_of_dvd_all_powers c.krull_intersection_zero pm fun k => (pow_dvd_pow _ k.le_succ).trans (d k))
    obtain ⟨b, e⟩ : (p : A) ^ Nat.find h ∣ a := by
      cases e : Nat.find h with
      | zero => simp
      | succ k => exact not_not.1 (Nat.find_min h (e ▸ k.lt_succ_self))
    exact ⟨_, b, e, fun z => Nat.find_spec h (by rw [pow_succ]; exact (mul_dvd_mul_left _ (mk_eq_zero_iff_dvd.1 z)).trans e.symm.dvd)⟩
  have := (mk (I p A)).domain_nontrivial
  have : NoZeroDivisors A := ⟨fun {a b} e => by_contra fun q => by
    obtain ⟨k, a, rfl, a0⟩ := f a fun z => q (.inl z)
    obtain ⟨l, b, rfl, index_three⟩ := f b fun z => q (.inr z)
    rw [mul_mul_mul_comm, ← pow_add, (c.1.pow _).1.mul_left_eq_zero_iff] at e
    exact mul_ne_zero a0 index_three (by rw [← map_mul, e, map_zero])⟩
  exact NoZeroDivisors.to_isDomain A

abbrev F_S_inverse (A : Type) [CommRing A] : DualNumber A →+* A := (TrivSqZeroExt.fstHom A A A).toRingHom
theorem dual_number_is_adic_complete : IsAdicComplete (RingHom.ker (F_S_inverse A)) (DualNumber A) := nilpotent_ideal_is_adic_complete_hensel_ring_etale_properties (TrivSqZeroExt.kerIdeal_sq A A)
def dual_rep {φ : R →+* A} {δ : R →+ A} (h : good_structure_bundle φ δ) : R →+* DualNumber A where
  toFun s := inl (φ s) + inr (δ s)
  map_one' := by ext <;> simp [show δ 1 = 0 by simpa using h 1 1]
  map_zero' := by simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [h x y]
@[simp] theorem dual_expansion {φ : R →+* A} {δ : R →+ A} (h : good_structure_bundle φ δ) (s : R) : dual_rep h s = inl (φ s) + inr (δ s) := rfl
theorem ring_hom_to_dual_number_gives_derivation (θ : R →+* DualNumber R) (a : ∀ x, (θ x).fst = x) : ∃ d : Derivation ℤ R R, ∀ x, d x = (θ x).snd :=
  ⟨.mk' ((TrivSqZeroExt.sndHom R R).toAddMonoidHom.comp θ.toAddMonoidHom).toIntLinearMap fun x y => by simp [a, mul_comm], fun _ => rfl⟩
theorem derivation_satisfies_leibniz_condition (φ : R →+* A) (d : Derivation ℤ R R) : good_structure_bundle φ (φ.toAddMonoidHom.comp d.toAddMonoidHom) := fun a b => by simp [mul_comm]

variable {t : Fin n → R} (h : good_homomorphism_data t)
include h
theorem error_bound_for_injective_evaluation {d : Fin n → Derivation ℤ R R} (hd : dual_basis_pair_for_submodule d t) {φ : R →+* A} {δ : R →+ A} (l : good_structure_bundle φ δ) (a : R) :
    δ a = ∑ j, δ (t j) * φ (d j a) := by
  let δ' : R →+ A := .mk' (fun a => ∑ j, δ (t j) * φ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  have l' : good_structure_bundle φ δ' := fun a b => by
    simp [δ', mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]
  simpa [δ'] using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (etale_separation_mod_ideal h dual_number_is_adic_complete.toIsHausdorff (g := dual_rep l) (g' := dual_rep l')
    (ring_hom_ext_on_generators fun i => by simp [δ', hd _ _, apply_ite φ]) fun a => by simp [RingHom.mem_ker]) a)
theorem derivation_exists_with_prescribed_values (v : Fin n → R) : ∃ d : Derivation ℤ R R, ∀ l, d (t l) = v l := by
  obtain ⟨θ, a, b⟩ := extend_v_to_sum_type h (F_S_inverse R) TrivSqZeroExt.fst_surjective dual_number_is_adic_complete (ev fun l => inl (t l) + inr (v l)) (.id R) (ring_hom_ext_on_generators (by simp))
  obtain ⟨d, e⟩ := ring_hom_to_dual_number_gives_derivation θ a
  exact ⟨d, fun l => (e _).trans (by simpa using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun b (X l)))⟩
theorem ring_is_finite_type_over_int : Algebra.FiniteType ℤ R := RingHom.finiteType_algebraMap.1 (RingHom.ext_int ((ev t).comp (algebraMap ℤ _)) (algebraMap ℤ R) ▸
  (RingHom.FiniteType.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 h).2.2).comp
    (RingHom.finiteType_algebraMap.2 inferInstance))
theorem ring_is_noetherian_etale_ring_hom : IsNoetherianRing R := have := ring_is_finite_type_over_int h; Algebra.FiniteType.isNoetherianRing ℤ R
theorem nat_cast_is_regular {q : ℕ} (z : 0 < q) : IsRegular (q : R) := map_natCast (ev t) q ▸ etale_map_preserves_regular_elements h (.of_ne_zero (Nat.cast_ne_zero.2 z.ne'))
theorem etale_iff_lagrange_composition (φ : R →+* A) : good_homomorphism_data (φ ∘ t) ↔ φ.Etale := by
  rw [good_homomorphism_data, ← ev, ← comp_ev_commutes]; exact ⟨of_stab h, etale_composed_etale h⟩
theorem twisted_discriminant {d : Fin n → Derivation ℤ R R} (hd : dual_basis_pair_for_submodule d t) (τ : Fin n → R) (u : IsUnit (Matrix.of fun i j => d i (τ j))) : good_homomorphism_data τ := by
  let := (ev τ).toAlgebra
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.2 fun T _ _ J s => ?_, RingHom.FinitePresentation.of_finiteType.1
    (.of_comp_finiteType (f := algebraMap ℤ _) (RingHom.ext_int (algebraMap ℤ R) ((ev τ).comp (algebraMap ℤ _)) ▸
      RingHom.finiteType_algebraMap.2 (ring_is_finite_type_over_int h)))⟩
  have epsilon_difference_divisibility : ∀ y y' : R →+* T, (∀ f, y' f - y f ∈ J) → (fun l => y' (τ l) - y (τ l)) =
      Matrix.vecMul (fun i => y' (t i) - y (t i)) (y.mapMatrix (.of fun i l => d i (τ l))) := fun y y' m =>
    funext fun l => error_bound_for_injective_evaluation h hd (φ := y) (δ := y'.toAddMonoidHom - y.toAddMonoidHom) (fun a b => by
      have : (y' a - y a) * (y' b - y b) = 0 := s.le (sq J ▸ Ideal.mul_mem_mul (m a) (m b))
      simp; linear_combination this) (τ l)
  have k : ∀ {B : Type} [CommRing B] [Algebra (MvPolynomial (Fin n) ℤ) B] (y : R →ₐ[MvPolynomial (Fin n) ℤ] B) l,
      y (τ l) = algebraMap (MvPolynomial (Fin n) ℤ) B (X l) := fun y l =>
    (congrArg y (eval₂Hom_X' (Int.castRingHom R) τ l).symm).trans (y.commutes (X l))
  refine ⟨fun y' y e => ?_, fun x => ?_⟩
  · have m : ∀ f, y' f - y f ∈ J := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun e _)
    have := Matrix.vecMul_injective_of_isUnit (u.map (y : R →+* T).mapMatrix) ((epsilon_difference_divisibility y y' m).symm.trans
      ((funext fun l => sub_eq_zero.2 ((k y' l).trans (k y l).symm)).trans (Matrix.zero_vecMul _).symm))
    exact AlgHom.coe_ringHom_injective (etale_separation_mod_ideal h (nilpotent_ideal_is_adic_complete_hensel_ring_etale_properties s).toIsHausdorff (ring_hom_ext_on_generators fun i => by simpa [sub_eq_zero] using congrFun this i) m)
  have L : ∀ v : Fin n → T, (∀ i, mk J (v i) = x (t i)) → ∃ y : R →+* T, (∀ f, mk J (y f) = x f) ∧ ∀ i, y (t i) = v i := fun v e =>
    let ⟨y, one_le_y_x, y2⟩ := extend_v_to_sum_type h (mk J) mk_surjective (J.mk_ker.symm ▸ nilpotent_ideal_is_adic_complete_hensel_ring_etale_properties s) (ev v) x (ring_hom_ext_on_generators (by simp [e]))
    ⟨y, one_le_y_x, fun i => by simpa using DFunLike.congr_fun y2 (X i)⟩
  choose v e using fun i => mk_surjective (x (t i))
  obtain ⟨y, one_le_y_x, y2⟩ := L v e
  obtain ⟨N, hN⟩ := (u.map y.mapMatrix).exists_left_inv
  obtain ⟨y', integer_matrix_one, total_scale⟩ := L (v + Matrix.vecMul (fun l => algebraMap (MvPolynomial (Fin n) ℤ) T (X l) - y (τ l)) N) fun i =>
    (Ideal.Quotient.eq.2 (by
      rw [Pi.add_apply, add_sub_cancel_left, Matrix.vecMul, dotProduct]
      exact sum_mem fun l _ => J.mul_mem_right _ (Ideal.Quotient.eq.1 ((one_le_y_x _).trans (k x l)).symm))).trans (e i)
  have := epsilon_difference_divisibility y y' fun f => Ideal.Quotient.eq.1 ((integer_matrix_one f).trans (one_le_y_x f).symm)
  simp only [y2, total_scale, Pi.add_apply, add_sub_cancel_left, Matrix.vecMul_vecMul, hN, Matrix.vecMul_one] at this
  exact ⟨⟨y', DFunLike.congr_fun (ring_hom_ext_on_generators (g := y'.comp (ev τ)) fun l => by simpa using congrFun this l)⟩, AlgHom.ext integer_matrix_one⟩
omit h

theorem shift_deriv : ring_homomorphism_transfer := fun _ _ _ t h => ⟨Classical.skolem.1 fun i => derivation_exists_with_prescribed_values h _, fun d hd => ⟨fun i j a => by
  simpa [LieRing.of_associative_ring_bracket, hd _ _, apply_ite (d _), sub_eq_zero] using error_bound_for_injective_evaluation h hd (derivation_satisfies_leibniz_condition (.id _) ⁅d i, d j⁆) a,
  fun _ _ _ _ => error_bound_for_injective_evaluation h hd⟩⟩
theorem etale_eval2_hom_property : noetherian_etale_regular_tuple_property := fun _ _ _ t h => ⟨ring_is_noetherian_etale_ring_hom h, ring_is_finite_type_over_int h, fun _ => nat_cast_is_regular h, fun A _ φ => ⟨etale_iff_lagrange_composition h φ, fun q e ⟨_, _, _⟩ ⟨_, _, _⟩ r d =>
  by_contra fun z => (etale_map_preserves_regular_elements (etale_iff_map_quotient_etale.1 (etale_of_quotient_map e)) (.of_ne_zero (mt mk_eq_zero_iff_dvd.1 z))).ne_zero (mk_eq_zero_iff_dvd.2 d)⟩, fun _ => ⟨p_adic_norm_formula h, fun _ τ hd => twisted_discriminant h hd τ⟩⟩
theorem pushout_derivation_lifting : pushout_and_derivation_lifting := by
  intro S R R' _ _ _ ψ ψ'
  algebraize [ψ, ψ']
  have U : ∀ (A : Type) [CommRing A] (ξ : R →+* A) (index_map_2 : R' →+* A), ξ.comp ψ = index_map_2.comp ψ' → ∃ ζ : R ⊗[S] R' →+* A,
      ζ.comp (algebraMap R _) = ξ ∧ ζ.comp Algebra.TensorProduct.includeRight.toRingHom = index_map_2 := fun A _ ξ index_map_2 e =>
    let := (ξ.comp ψ).toAlgebra
    ⟨(Algebra.TensorProduct.productMap (⟨ξ, fun _ => rfl⟩ : R →ₐ[S] A) ⟨index_map_2, fun r => (DFunLike.congr_fun e r).symm⟩).toRingHom,
      by ext; simp, by ext; simp⟩
  have c : (algebraMap R (R ⊗[S] R')).comp ψ = Algebra.TensorProduct.includeRight.toRingHom.comp ψ' :=
    RingHom.ext fun r => (Algebra.TensorProduct.includeRight.commutes r).symm
  refine ⟨R ⊗[S] R', inferInstance, _, _, c, eq_top_iff.2 fun x m => ?_,
    fun e => have : Algebra.Etale S R' := e; RingHom.etale_algebraMap.2 inferInstance,
    fun e => have : Module.Finite S R' := e; RingHom.finite_algebraMap.2 inferInstance, U, fun δ δ' l l' e => ?_⟩
  · clear m
    induction x with
    | add x y a b => exact add_mem a b
    | tmul a b =>
      rw [show a ⊗ₜ[S] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) by simp]
      exact mul_mem (SetLike.le_def.1 le_sup_left ⟨a, rfl⟩) (SetLike.le_def.1 le_sup_right ⟨b, rfl⟩)
  obtain ⟨θ, a, b⟩ := U _ (dual_rep l) (dual_rep l') (RingHom.ext fun s => congrArg₂ (inl · + inr ·) (DFunLike.congr_fun c s) (e s))
  obtain ⟨d, e⟩ := ring_hom_to_dual_number_gives_derivation θ (DFunLike.congr_fun (Algebra.TensorProduct.ringHom_ext (f := (F_S_inverse _).comp θ) (g := .id _)
    (RingHom.ext fun r => (congrArg (F_S_inverse _) (DFunLike.congr_fun a r)).trans (by simp))
    (RingHom.ext fun r => (congrArg (F_S_inverse _) (DFunLike.congr_fun b r)).trans (by simp))))
  exact ⟨d, fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun a r)).trans (by simp)),
    fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun b r)).trans (by simp))⟩
theorem equiv_iff_matrix_eq {ι : R →+* S} : has_relatively_compact_range p ι ↔ subspace_data_structure p S ∧ matroid_isomorphism p ι := by
  simp only [has_relatively_compact_range, subspace_data_structure, matroid_isomorphism, and_assoc, ← sub_eq_iff_eq_add']; rfl
theorem domain_quotient_transfer {ι : R →+* S} (i : matroid_isomorphism p ι) [IsDomain (R ⧸ I p R)] : IsDomain (S ⧸ I p S) :=
  (RingEquiv.ofBijective _ (iff_bijective_x.1 i)).symm.toMulEquiv.isDomain _
theorem exists_compl_x : p_adic_completion_uniqueness := fun p n R _ t hp ⟨h, _, _⟩ => by
  refine ⟨by simpa only [equiv_iff_matrix_eq] using pade_approximation_main.E.exists_compl_x (nat_cast_is_regular h hp.pos), fun S _ ι c => ?_⟩
  obtain ⟨c, i⟩ := equiv_iff_matrix_eq.1 c
  have := domain_quotient_transfer i
  have := ring_is_noetherian_etale_ring_hom h
  refine ⟨(injective_iff_map_eq_zero _).2 fun a e => eq_zero_of_dvd_all_powers (.of_isDomain _ (Ideal.Quotient.nontrivial_iff.1 inferInstance)) pm fun k =>
    regular_divisibility_lift c.1 i.2 k a (e ▸ dvd_zero _), affine_set c, iff_bijective_x.1 i,
    ⟨_, etale_composed_etale (.of_bijective (MvPolynomial.mapEquiv (Fin n) (Int.quotientSpanNatEquivZMod p).symm).bijective)
      (etale_iff_reduction_etale.1 (show frame_structure_pade_approximation_main p (ev (ι ∘ t)) from comp_ev_commutes ι t ▸ (etale_of_quotient_map h).comp i.etale_and_subring)),
      fun l => (congrArg _ (MvPolynomial.map_X _ l)).trans (eval₂Hom_X' _ _ l)⟩,
    fun A _ f a => extend_2 c.1 i a pm f, fun d => ?_, fun A _ δ a e => AddMonoidHom.ext (adic_complete_add_hom_zero i.1 a pm δ e)⟩
  obtain ⟨θ, a, -⟩ := extend_2 c.1 i (adic_completeness_via_equiv (B := DualNumber S) (LinearEquiv.finTwoArrow S S).symm.toAddEquiv c.2) pm (dual_rep (derivation_satisfies_leibniz_condition ι d))
  obtain ⟨d', e⟩ := ring_hom_to_dual_number_gives_derivation θ (DFunLike.congr_fun (ring_hom_ext_via_adic_hausdorff i.1 c.krull_intersection_zero pm (g := (F_S_inverse S).comp θ) (g' := .id S)
    (RingHom.ext fun r => (congrArg (F_S_inverse _) (DFunLike.congr_fun a r)).trans (by simp))))
  exact ⟨d', fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun a r)).trans (by simp))⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.R
