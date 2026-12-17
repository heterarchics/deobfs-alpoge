module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial

namespace cramer_derivation_jacobian

theorem minimal_prime_element_annihilator_cramer_derivation_jacobian {A : Type*} [CommRing A] {I q : Ideal A} (hq : q ∈ I.minimalPrimes) {a : A}
    (ha : a ∈ q) : ∃ s ∉ q, ∃ n : ℕ, s * a ^ n ∈ I := by
  by_contra h
  push Not at h
  have integral_valued_implies_bounded_denominator : (1 : A) ∉ q := (Ideal.ne_top_iff_one q).mp hq.1.1.ne_top
  let M : Submonoid A :=
    { carrier := {y | ∃ s ∉ q, ∃ n : ℕ, y = s * a ^ n}
      one_mem' := ⟨1, integral_valued_implies_bounded_denominator, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s, hs, n, rfl⟩ ⟨s', hs', n', rfl⟩
        exact ⟨s * s', fun h' => (hq.1.1.mem_or_mem h').elim hs hs', n + n', by ring⟩ }
  have hdisj : Disjoint (I : Set A) M := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨s, hs, n, rfl⟩
    exact h s hs n hy
  obtain ⟨p, hp, hIp, h_mem_filter_snd⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  have hpq : p ≤ q := fun y hy => by
    by_contra fr_implies_property
    exact Set.disjoint_left.mp h_mem_filter_snd hy ⟨y, fr_implies_property, 0, by simp⟩
  have hqp : q ≤ p := hq.2 ⟨hp, hIp⟩ hpq
  exact Set.disjoint_left.mp h_mem_filter_snd (hqp ha) ⟨1, integral_valued_implies_bounded_denominator, 1, by simp⟩

theorem derivation_prime_ideal_membership {A : Type*} [CommRing A] [Algebra ℚ A] {I q : Ideal A} [q.IsPrime]
    (hIq : I ≤ q) (D : Derivation ℚ A A) (hD : ∀ b ∈ I, D b ∈ I) (a : A) :
    ∀ (n : ℕ) (s : A), s ∉ q → s * a ^ n ∈ I → D a ∈ q := by
  intro n
  induction n with
  | zero =>
    intro s hs h
    exact absurd (hIq (by simpa using h)) hs
  | succ n ih =>
    intro s hs h
    by_contra algebra_map_prod
    have hs' : s ^ 2 * D a ∉ q := fun h' =>
      (Ideal.IsPrime.mem_or_mem inferInstance h').elim (fun h'' => hs (Ideal.IsPrime.mem_of_pow_mem
        inferInstance 2 h'')) algebra_map_prod
    refine algebra_map_prod (ih _ hs' ?_)
    have key : ((n + 1 : ℕ) : A) * (s ^ 2 * D a * a ^ n) ∈ I := by
      have h1 : s * D (s * a ^ (n + 1)) - D s * (s * a ^ (n + 1)) ∈ I :=
        sub_mem (I.mul_mem_left _ (hD _ h)) (I.mul_mem_left _ h)
      convert h1 using 1
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hn : (algebraMap ℚ A ((n + 1 : ℕ) : ℚ)⁻¹) * ((n + 1 : ℕ) : A) = 1 := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
    have := I.mul_mem_left (algebraMap ℚ A ((n + 1 : ℕ) : ℚ)⁻¹) key
    rwa [← mul_assoc, hn, one_mul] at this

theorem derivation_preserves_span_cramer_derivation_jacobian {A : Type*} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A) (S : Set A)
    (hS : ∀ b ∈ S, D b = 0) (b : A) (hb : b ∈ Ideal.span S) : D b ∈ Ideal.span S := by
  induction hb using Submodule.span_induction with
  | mem y hy => simp [hS y hy]
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul r y hy h =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hy)

theorem pderiv_totalDegree_lt_iterated_pderiv_height {σ R : Type*} [CommRing R] {i : σ} {p : MvPolynomial σ R}
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hm : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have : m + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff]; intro h0; simp [h0] at hm
    refine le_trans (le_of_eq ?_) (le_totalDegree this)
    rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index rfl]
  obtain ⟨m, hm0⟩ := ne_zero_iff.mp h
  have hpos : 0 < p.totalDegree := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (Nat.le_add_left _ _) (hm m (mem_support_iff.mpr hm0)))
  rw [totalDegree, Finset.sup_lt_iff hpos]
  exact fun m hm' => Nat.lt_of_succ_le (hm m hm')

theorem constant_if_all_derivatives_zero {σ R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : MvPolynomial σ R}
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h'; push Not at h'; exact hm (Finsupp.ext h')
  have hc : p.coeff (m - Finsupp.single i 1 + Finsupp.single i 1) * (((m - Finsupp.single i 1 : σ →₀ ℕ) i : R) + 1) = 0 := by
    have := congrArg (fun q => q.coeff (m - Finsupp.single i 1)) (h i)
    simp only [coeff_pderiv] at this
    rw [this]; rfl
  have hmi : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Ne.symm hj]
  rw [hmi] at hc
  rw [coeff_C]
  simp only [Ne.symm hm, ↓reduceIte]
  exact (mul_eq_zero.mp hc).resolve_right (by norm_cast)

theorem aeval_int_cast_map_eq {σ K : Type*} [CommRing K] [Algebra ℚ K] (x : σ → K) (f : MvPolynomial σ ℤ) :
    aeval x (map (Int.castRingHom ℚ) f) = aeval x f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add f f' h h' => simp [h, h']
  | mul_X f i h => simp [h]

section Main

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)

def equations : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range fun i : {i // i ∉ T} => map (Int.castRingHom ℚ) (ρ i.1))

def jacobian_matrix_divisibility_cramer_rule : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℚ) :=
  Matrix.of fun i l => pderiv l.1 (map (Int.castRingHom ℚ) (ρ i.1))

def cramer_derivation (t : ι) : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  (jacobian_matrix_divisibility_cramer_rule T ρ).det • pderiv t -
    ∑ l, Matrix.mulVec (jacobian_matrix_divisibility_cramer_rule T ρ).adjugate (fun k => pderiv t (map (Int.castRingHom ℚ) (ρ k.1))) l • pderiv l.1

theorem cramer_derivation_expansion (t : ι) (p : MvPolynomial ι ℚ) : cramer_derivation T ρ t p = (jacobian_matrix_divisibility_cramer_rule T ρ).det * pderiv t p -
    ∑ l, Matrix.mulVec (jacobian_matrix_divisibility_cramer_rule T ρ).adjugate (fun k => pderiv t (map (Int.castRingHom ℚ) (ρ k.1))) l * pderiv l.1 p := by
  have hs : ∀ (f : {i // i ∉ T} → Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)),
      (∑ l, f l) p = ∑ l, f l p := fun f => by
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap]
    simp
  rw [cramer_derivation, Derivation.sub_apply, Derivation.smul_apply, hs]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem cramer_derivation_kills_equations (t : ι) (i : {i // i ∉ T}) : cramer_derivation T ρ t (map (Int.castRingHom ℚ) (ρ i.1)) = 0 := by
  set c : {i // i ∉ T} → MvPolynomial ι ℚ := fun k => pderiv t (map (Int.castRingHom ℚ) (ρ k.1))
  have h : Matrix.mulVec (jacobian_matrix_divisibility_cramer_rule T ρ) (Matrix.mulVec (jacobian_matrix_divisibility_cramer_rule T ρ).adjugate c) = (jacobian_matrix_divisibility_cramer_rule T ρ).det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun h i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  rw [cramer_derivation_expansion, sub_eq_zero]
  simp only [Matrix.mulVec, dotProduct] at hi ⊢
  rw [← hi]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [jacobian_matrix_divisibility_cramer_rule, c, mul_comm]

theorem cramer_derivation_preserves_ideal (t : ι) (b : MvPolynomial ι ℚ) (hb : b ∈ equations T ρ) : cramer_derivation T ρ t b ∈ equations T ρ :=
  derivation_preserves_span_cramer_derivation_jacobian _ _ (by rintro _ ⟨i, rfl⟩; exact cramer_derivation_kills_equations T ρ t i) b hb

theorem cramer_derivation_rename_formula (t : T) (q : MvPolynomial T ℚ) :
    cramer_derivation T ρ t (rename Subtype.val q) = (jacobian_matrix_divisibility_cramer_rule T ρ).det * rename Subtype.val (pderiv t q) := by
  have h0 : ∀ l : {i // i ∉ T}, pderiv l.1 (rename Subtype.val q) = 0 := fun l => by
    apply pderiv_eq_zero_of_notMem_vars
    intro hl
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (vars_rename _ _ hl)
    exact l.2 (hs ▸ s.2)
  rw [cramer_derivation_expansion, pderiv_rename Subtype.val_injective]
  simp [h0]

theorem minimal_prime_rename_zero {q : Ideal (MvPolynomial ι ℚ)} (hq : q ∈ (equations T ρ).minimalPrimes)
    (hΔ : (jacobian_matrix_divisibility_cramer_rule T ρ).det ∉ q) (p : MvPolynomial T ℚ) (hp : rename Subtype.val p ∈ q) : p = 0 := by
  have := hq.1.1
  have hD : ∀ t a, a ∈ q → cramer_derivation T ρ t a ∈ q := fun t a ha => by
    obtain ⟨s, hs, n, h⟩ := minimal_prime_element_annihilator_cramer_derivation_jacobian hq ha
    exact derivation_prime_ideal_membership hq.1.2 _ (cramer_derivation_preserves_ideal T ρ t) a n s hs h
  have hpd : ∀ p : MvPolynomial T ℚ, rename Subtype.val p ∈ q → ∀ t, rename Subtype.val (pderiv t p) ∈ q :=
    fun p hp t => by
      have := hD t _ hp
      rw [cramer_derivation_rename_formula] at this
      exact (Ideal.IsPrime.mem_or_mem inferInstance this).resolve_left hΔ
  have hind : ∀ n (p : MvPolynomial T ℚ), p.totalDegree < n → rename Subtype.val p ∈ q → p = 0 := by
    intro n
    induction n with
    | zero => intro p h; omega
    | succ n ih =>
      intro p total_coeff_degree hp
      have h0 : ∀ t, pderiv t p = 0 := fun t => by
        by_contra kernel_nonzero_3
        exact kernel_nonzero_3 (ih _ (by have := pderiv_totalDegree_lt_iterated_pderiv_height kernel_nonzero_3; omega) (hpd p hp t))
      have hc := constant_if_all_derivatives_zero h0
      have e : rename Subtype.val p = C (p.coeff 0) := by
        nth_rewrite 1 [hc]
        simp
      rw [e] at hp
      have hc0 : p.coeff 0 = 0 := by
        by_contra kernel_nonzero_3
        exact Ideal.IsPrime.ne_top inferInstance
          (Ideal.eq_top_of_isUnit_mem _ hp ((isUnit_iff_ne_zero.mpr kernel_nonzero_3).map C))
      rw [hc, hc0, C_0]
  exact hind _ p (Nat.lt_succ_self _) hp


theorem det_aeval_nonzero {F : Type} [Field F] [CharZero F] {x : ι → F} (hx : jacobian_nondegeneracy_algebraic_independence_bounding T ρ x) : aeval x (jacobian_matrix_divisibility_cramer_rule T ρ).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨v, boolean_component_weight, h_eval_property⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let v' : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hv' := hx.2 v' (fun l hl => by simp [v', hl]) fun i hi => by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    have h1 : ∑ l : {l // l ∈ T}, v' l * aeval x (pderiv l.1 (ρ i)) = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [v', l.2]
    have h2 : ∑ l : {l // l ∉ T}, v' l * aeval x (pderiv l.1 (ρ i)) = 0 := by
      have := congrFun h_eval_property ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, jacobian_matrix_divisibility_cramer_rule, Matrix.of_apply,
        pderiv_map, aeval_int_cast_map_eq, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v', l.2, mul_comm]
    have h3 := congrArg₂ (fun a b : F => a + b) h1 h2
    simp only [add_zero] at h3
    convert h3
  apply boolean_component_weight
  ext l
  simpa [v', l.2] using congrFun hv' l.1

end Main

theorem aeval_comp_X_eq_ring_hom {σ K : Type*} [CommRing K] [Algebra ℚ K] (ψ : MvPolynomial σ ℚ →+* K)
    (p : MvPolynomial σ ℚ) : aeval (ψ ∘ X) p = ψ p := by
  have : (aeval (ψ ∘ X)).toRingHom = ψ := ringHom_ext (fun r =>
    RingHom.congr_fun (RingHom.ext_rat ((aeval (ψ ∘ X)).toRingHom.comp C) (ψ.comp C)) r) fun i => by simp
  exact RingHom.congr_fun this p

theorem aeval_int_map_eq_ring_hom {σ K : Type*} [CommRing K] [Algebra ℚ K] (ψ : MvPolynomial σ ℚ →+* K)
    (f : MvPolynomial σ ℤ) : aeval (ψ ∘ X) f = ψ (map (Int.castRingHom ℚ) f) := by
  rw [← aeval_int_cast_map_eq, aeval_comp_X_eq_ring_hom]

end cramer_derivation_jacobian

open cramer_derivation_jacobian in
theorem existence_field_extension_holds : cramer_derivation_jacobian := by
  intro ι F _ _ _ T ρ x hx
  classical
  let P : Ideal (MvPolynomial ι ℚ) := RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hIP : equations T ρ ≤ P := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    simp [P, RingHom.mem_ker, aeval_int_cast_map_eq, hx.1 i.1 i.2])
  obtain ⟨q, hq, neg_j_tau_product⟩ := Ideal.exists_minimalPrimes_le hIP
  have := hq.1.1
  have hΔ : (jacobian_matrix_divisibility_cramer_rule T ρ).det ∉ q := fun h => det_aeval_nonzero T ρ hx (neg_j_tau_product h)
  let K := FractionRing (MvPolynomial ι ℚ ⧸ q)
  let ψ : MvPolynomial ι ℚ →+* K := (algebraMap (MvPolynomial ι ℚ ⧸ q) K).comp (Ideal.Quotient.mk q)
  have hψ : ∀ p, ψ p = 0 ↔ p ∈ q := fun p => by
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  have hK : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  refine ⟨K, inferInstance, hK, ψ ∘ X, ?_, ?_, ?_, ?_⟩
  · have hmem : ∀ p, ψ p ∈ gen (ψ ∘ X) := fun p => by
      rw [← aeval_comp_X_eq_ring_hom]
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p p' h h' => simpa using add_mem h h'
      | mul_X p i h => simpa using mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ ⧸ q) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)
  · intro f hf
    rw [aeval_int_map_eq_ring_hom, hψ] at hf
    have := neg_j_tau_product hf
    rwa [RingHom.mem_ker, aeval_int_cast_map_eq] at this
  · intro i hi
    rw [aeval_int_map_eq_ring_hom, hψ]
    exact hq.1.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · rw [algebraicIndependent_iff]
    intro p hp
    refine minimal_prime_rename_zero T ρ hq hΔ p ?_
    rw [← hψ, ← aeval_comp_X_eq_ring_hom, aeval_rename]
    exact hp

end bounded_height_framework.V.algebraic_independence_bounding.Field
