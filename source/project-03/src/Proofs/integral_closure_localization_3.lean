module
public import Proofs.bounded_integral_presentation

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift.integral_closure_localization
open MvPolynomial bounded_height_framework.bounded_integral_presentation

def nonzero_divisors_image (A : Type*) [CommRing A] : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)

theorem integer_ring_hom_map_id {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (nonzero_divisors_image A).map f = nonzero_divisors_image B := by
  ext x
  simp only [nonzero_divisors_image, Submonoid.mem_map]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, by simp⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, ⟨n, hn, rfl⟩, by simp⟩

theorem integer_subring_is_localization {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    (hinj : Function.Injective (algebraMap A T)) (hunit : ∀ n : ℤ, n ≠ 0 → IsUnit (n : T))
    (hsurj : ∀ x : T, ∃ (p : A) (n : ℤ), n ≠ 0 ∧ x * n = algebraMap A T p) :
    IsLocalization (nonzero_divisors_image A) T := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    simpa using hunit n (nonZeroDivisors.ne_zero hn)
  · intro x
    obtain ⟨p, n, hn, h⟩ := hsurj x
    exact ⟨(p, ⟨(n : A), n, mem_nonZeroDivisors_of_ne_zero hn, by simp⟩), by simpa using h⟩
  · intro x y h
    exact ⟨1, by simpa using hinj h⟩

theorem mv_polynomial_int_ring_hom_ext {ι T : Type*} [CommRing T] {f f' : MvPolynomial ι ℤ →+* T}
    (h : ∀ i, f (X i) = f' (X i)) : f = f' :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n) h

theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {ι T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (x : ι → T)
    (p : MvPolynomial ι ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section
variable {K σ ι : Type} [Field K]

theorem aeval_t_in_adjoin_t {S : Type} [SetLike S K] [SubringClass S K] (T : S) {v : σ → K} (h : ∀ s, v s ∈ T)
    (p : MvPolynomial σ ℤ) : aeval v p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (h s)

theorem integral_closure_char_zero [CharZero K] (w : ι → K) {q : K} (hq : q ∈ adjoin_range_bounded_integral_presentation w) :
    ∃ (p : MvPolynomial ι ℤ) (n : ℤ), n ≠ 0 ∧ q * n = aeval w p := by
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, 1, one_ne_zero, by simp⟩
  | algebraMap r =>
    refine ⟨C r.num, r.den, by exact_mod_cast r.den_ne_zero, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast]
    push_cast
    rw [Rat.cast_def]
    field_simp
  | add x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * C n' + p' * C n, n * n', mul_ne_zero hn hn', ?_⟩
    simp only [map_add, map_mul, eq_intCast, map_intCast, ← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * p', n * n', mul_ne_zero hn hn', ?_⟩
    rw [map_mul, ← h, ← h']
    push_cast
    ring

theorem int_inverse_in_integral_closure (w : ι → K) (a : ℤ) : (a : K)⁻¹ ∈ ring_closure_with_inverse a.natAbs w := by
  have h1 : ((a.natAbs : ℕ) : K)⁻¹ ∈ ring_closure_with_inverse a.natAbs w := Subring.subset_closure (Set.mem_insert _ _)
  rcases Int.natAbs_eq a with h | h
  · have : (a : K) = ((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this]
    exact h1
  · have : (a : K) = -((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this, inv_neg]
    exact neg_mem h1

theorem integral_closure_element_times_power (w : ι → K) (a : ℤ) {r : K} (hr : r ∈ ring_closure_with_inverse a.natAbs w) :
    ∃ (p : MvPolynomial ι ℤ) (k : ℕ), r * (a : K) ^ k = aeval w p := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · refine ⟨C (a.natAbs : ℤ), 2, ?_⟩
      have hsq : (a : K) ^ 2 = ((a.natAbs : ℕ) : K) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]
      rw [aeval_C, algebraMap_int_eq, eq_intCast, hsq, Int.cast_natCast]
      by_cases h0 : ((a.natAbs : ℕ) : K) = 0
      · simp [h0]
      · field_simp
    · exact ⟨X i, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * C (a ^ k') + p' * C (a ^ k), k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | neg x _ hx =>
    obtain ⟨p, k, h⟩ := hx
    exact ⟨-p, k, by rw [map_neg, ← h]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

theorem integral_closure_n_le_subring [CharZero K] (w : ι → K) (n : ℕ) : ring_closure_with_inverse n w ≤ (adjoin_range_bounded_integral_presentation w).toSubring := by
  refine Subring.closure_le.2 ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · have : ((n : K))⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [this]
    exact (adjoin_range_bounded_integral_presentation w).algebraMap_mem _
  · exact Algebra.subset_adjoin ⟨i, rfl⟩

end

section graded_ring_data
variable {K σ ι : Type} [Field K] (v : σ → K) (e : ι → σ)

abbrev coeff_invert_map (t : MvPolynomial σ ℤ) : Option σ → K := fun o => o.elim (aeval v t)⁻¹ v

abbrev adjoin_alg_with_inv (t : MvPolynomial σ ℤ) (n : ℕ) : Subalgebra (ring_closure_with_inverse n (v ∘ e)) K :=
  Algebra.adjoin (ring_closure_with_inverse n (v ∘ e)) (Set.range (coeff_invert_map v t))

variable (t : MvPolynomial σ ℤ)

theorem var_mem_adjoin_alg (n : ℕ) (s : σ) : v s ∈ adjoin_alg_with_inv v e t n :=
  Algebra.subset_adjoin ⟨some s, rfl⟩

theorem aeval_mem_adjoin_alg (n : ℕ) (p : MvPolynomial σ ℤ) : aeval v p ∈ adjoin_alg_with_inv v e t n :=
  aeval_t_in_adjoin_t _ (var_mem_adjoin_alg v e t n) p

theorem integral_closure_mem_adjoin_alg (n : ℕ) {r : K} (hr : r ∈ ring_closure_with_inverse n (v ∘ e)) : r ∈ adjoin_alg_with_inv v e t n :=
  (adjoin_alg_with_inv v e t n).algebraMap_mem (⟨r, hr⟩ : ring_closure_with_inverse n (v ∘ e))

theorem scaled_element_power_eq_eval (a : ℤ) (hu : aeval v t ≠ 0) {b : K} (hb : b ∈ adjoin_alg_with_inv v e t a.natAbs) :
    ∃ (p : MvPolynomial σ ℤ) (k : ℕ), b * ((a : K) * aeval v t) ^ k = aeval v p := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨o, rfl⟩ := hx
    cases o with
    | none =>
      refine ⟨C a, 1, ?_⟩
      simp only [coeff_invert_map, Option.elim_none, pow_one, eq_intCast, map_intCast]
      field_simp
    | some s => exact ⟨X s, 0, by simp⟩
  | algebraMap r =>
    obtain ⟨q, k, h⟩ := integral_closure_element_times_power (v ∘ e) a r.2
    refine ⟨rename e q * t ^ k, k, ?_⟩
    change (r : K) * _ = _
    rw [map_mul, map_pow, aeval_rename, ← h, mul_pow]
    ring
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * (C a * t) ^ k' + p' * (C a * t) ^ k, k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

variable (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)

def quotient_eval_lift : MvPolynomial σ ℤ ⧸ I →+* K :=
  Ideal.Quotient.lift I (aeval v).toRingHom fun p hp => (hI p).1 hp

theorem quotient_eval_eq_aeval (p : MvPolynomial σ ℤ) : quotient_eval_lift v I hI (Ideal.Quotient.mk I p) = aeval v p := by
  simp [quotient_eval_lift]

theorem quotient_eval_injective : Function.Injective (quotient_eval_lift v I hI) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotient_eval_eq_aeval] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI p).2 hx)

include hI in
theorem lift_equiv_from_images [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    ∃ φ : Localization.Away (Ideal.Quotient.mk I (C a * t)) ≃+* adjoin_alg_with_inv v e t a.natAbs,
      ∀ p, (φ (algebraMap _ _ (Ideal.Quotient.mk I p)) : K) = aeval v p := by
  have hmem : ∀ x, quotient_eval_lift v I hI x ∈ adjoin_alg_with_inv v e t a.natAbs := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotient_eval_eq_aeval]
    exact aeval_mem_adjoin_alg v e t _ p
  let ψ : MvPolynomial σ ℤ ⧸ I →+* adjoin_alg_with_inv v e t a.natAbs := (quotient_eval_lift v I hI).codRestrict _ hmem
  have hψ : ∀ p, (ψ (Ideal.Quotient.mk I p) : K) = aeval v p := fun p => quotient_eval_eq_aeval v I hI p
  let _ : Algebra (MvPolynomial σ ℤ ⧸ I) (adjoin_alg_with_inv v e t a.natAbs) := ψ.toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have hloc : IsLocalization (Submonoid.powers (Ideal.Quotient.mk I (C a * t))) (adjoin_alg_with_inv v e t a.natAbs) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (ψ (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹ * (aeval v t)⁻¹, mul_mem
        (integral_closure_mem_adjoin_alg v e t _ (int_inverse_in_integral_closure _ a)) (Algebra.subset_adjoin ⟨none, rfl⟩)⟩,
        Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, hψ, map_mul, eq_intCast, map_intCast]
      push_cast
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := scaled_element_power_eq_eval v e t a hu x.2
      refine ⟨(Ideal.Quotient.mk I p, ⟨Ideal.Quotient.mk I (C a * t) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (ψ (Ideal.Quotient.mk I (C a * t) ^ k) : K) = ψ (Ideal.Quotient.mk I p)
      rw [map_pow, Subalgebra.coe_pow, hψ, hψ, ← h]
      simp
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact quotient_eval_injective v I hI (congrArg Subtype.val h)
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I (C a * t)))
    (Localization.Away (Ideal.Quotient.mk I (C a * t))) (adjoin_alg_with_inv v e t a.natAbs)).toRingEquiv, fun p => ?_⟩
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  exact hψ p

def poly_ring_hom_to_subring (n : ℕ) : MvPolynomial ι ℤ →+* adjoin_alg_with_inv v e t n :=
  (aeval fun i => (⟨v (e i), var_mem_adjoin_alg v e t n (e i)⟩ : adjoin_alg_with_inv v e t n)).toRingHom

theorem poly_ring_hom_cast_eq_aeval (n : ℕ) (p : MvPolynomial ι ℤ) : (poly_ring_hom_to_subring v e t n p : K) = aeval (v ∘ e) p :=
  ring_hom_commutes_with_aeval_gaussian_theta_transformations (adjoin_alg_with_inv v e t n).val.toRingHom _ p

include hI in
theorem etale_iff_localized_ring_hom [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale ↔
      (poly_ring_hom_to_subring v e t a.natAbs).Etale := by
  obtain ⟨φ, hφ⟩ := lift_equiv_from_images v e t I hI a ha hu
  set Φ := (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom with hΦ
  have h : φ.toRingHom.comp Φ = poly_ring_hom_to_subring v e t a.natAbs := by
    refine mv_polynomial_int_ring_hom_ext fun i => Subtype.ext ?_
    rw [poly_ring_hom_cast_eq_aeval]
    simp [Φ, hφ]
  constructor
  · intro hE
    rw [← h]
    exact RingHom.Etale.respectsIso.1 Φ φ hE
  · intro hE
    have h' : Φ = φ.symm.toRingHom.comp (φ.toRingHom.comp Φ) := RingHom.ext fun x => by simp
    rw [h', h]
    exact RingHom.Etale.respectsIso.1 _ φ.symm hE

theorem etale_implies_aeval_injective (n : ℕ) (hE : (poly_ring_hom_to_subring v e t n).Etale) :
    Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K) := by
  let _ : Algebra (MvPolynomial ι ℤ) (adjoin_alg_with_inv v e t n) := (poly_ring_hom_to_subring v e t n).toAlgebra
  have : Algebra.Etale (MvPolynomial ι ℤ) (adjoin_alg_with_inv v e t n) := RingHom.etale_algebraMap.1 hE
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra kernel_nonzero
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := adjoin_alg_with_inv v e t n)
    (mem_nonZeroDivisors_of_ne_zero kernel_nonzero)
  have h1 : p • (1 : adjoin_alg_with_inv v e t n) = p • (0 : adjoin_alg_with_inv v e t n) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    apply Subtype.ext
    change (poly_ring_hom_to_subring v e t n p : K) = 0
    rw [poly_ring_hom_cast_eq_aeval]
    exact hp
  exact one_ne_zero (hreg h1)

def poly_ring_hom_to_adjoin_subring (n : ℕ) : MvPolynomial ι ℤ →+* ring_closure_with_inverse n (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ :
    ring_closure_with_inverse n (v ∘ e))).toRingHom

theorem adjoin_ring_hom_cast_eq_aeval (n : ℕ) (p : MvPolynomial ι ℤ) : (poly_ring_hom_to_adjoin_subring v e n p : K) = aeval (v ∘ e) p :=
  ring_hom_commutes_with_aeval_gaussian_theta_transformations (ring_closure_with_inverse n (v ∘ e)).subtype _ p

theorem adjoin_ring_hom_etale [CharZero K] (a : ℤ) (ha : a ≠ 0)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    (poly_ring_hom_to_adjoin_subring v e a.natAbs).Etale := by
  let _ : Algebra (MvPolynomial ι ℤ) (ring_closure_with_inverse a.natAbs (v ∘ e)) := (poly_ring_hom_to_adjoin_subring v e a.natAbs).toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have : IsLocalization.Away (C a : MvPolynomial ι ℤ) (ring_closure_with_inverse a.natAbs (v ∘ e)) := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (poly_ring_hom_to_adjoin_subring v e a.natAbs (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, int_inverse_in_integral_closure _ a⟩, Subtype.ext ?_⟩)
      change (poly_ring_hom_to_adjoin_subring v e a.natAbs (C a) : K) * (a : K)⁻¹ = 1
      rw [adjoin_ring_hom_cast_eq_aeval, aeval_C, algebraMap_int_eq, eq_intCast]
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := integral_closure_element_times_power (v ∘ e) a x.2
      refine ⟨(p, ⟨C a ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (poly_ring_hom_to_adjoin_subring v e a.natAbs (C a ^ k) : K) = poly_ring_hom_to_adjoin_subring v e a.natAbs p
      rw [adjoin_ring_hom_cast_eq_aeval, adjoin_ring_hom_cast_eq_aeval, map_pow, aeval_C, algebraMap_int_eq, eq_intCast, h]
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      apply hinj
      have h' := congrArg Subtype.val h
      change (poly_ring_hom_to_adjoin_subring v e a.natAbs x : K) = poly_ring_hom_to_adjoin_subring v e a.natAbs y at h'
      rwa [adjoin_ring_hom_cast_eq_aeval, adjoin_ring_hom_cast_eq_aeval] at h'
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (C a))

end graded_ring_data

section Rational
variable {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ) (t : MvPolynomial σ ℤ)

abbrev adjoin_subalgebra_integral_closure_localization : Subalgebra (adjoin_range_bounded_integral_presentation (v ∘ e)) K := Algebra.adjoin (adjoin_range_bounded_integral_presentation (v ∘ e)) (Set.range (coeff_invert_map v t))

theorem subring_mem_adjoin_subalgebra (n : ℕ) {x : K} (hx : x ∈ adjoin_alg_with_inv v e t n) : x ∈ adjoin_subalgebra_integral_closure_localization v e t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact (adjoin_subalgebra_integral_closure_localization v e t).algebraMap_mem (⟨r, integral_closure_n_le_subring _ n r.2⟩ : adjoin_range_bounded_integral_presentation (v ∘ e))
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem adjoin_element_cleared_by_integer (n : ℕ) {b : K} (hb : b ∈ adjoin_subalgebra_integral_closure_localization v e t) :
    ∃ c ∈ adjoin_alg_with_inv v e t n, ∃ m : ℤ, m ≠ 0 ∧ b * m = c := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x, Algebra.subset_adjoin hx, 1, one_ne_zero, by simp⟩
  | algebraMap q =>
    obtain ⟨p, m, hm, h⟩ := integral_closure_char_zero (v ∘ e) q.2
    exact ⟨aeval (v ∘ e) p, aeval_t_in_adjoin_t _ (fun i => var_mem_adjoin_alg v e t n (e i)) p, m, hm, h⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * m' + c' * m, add_mem (mul_mem hc (intCast_mem _ _)) (mul_mem hc' (intCast_mem _ _)), m * m',
      mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * c', mul_mem hc hc', m * m', mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring

theorem integer_inverse_in_subring_is_unit {S : Type} [SetLike S K] [SubringClass S K] (T : S) (h : ∀ n : ℤ, (n : K)⁻¹ ∈ T)
    (n : ℤ) (hn : n ≠ 0) : IsUnit (n : T) :=
  isUnit_iff_exists_inv.2 ⟨⟨(n : K)⁻¹, h n⟩, Subtype.ext (by
    push_cast
    exact mul_inv_cancel₀ (Int.cast_ne_zero.2 hn))⟩

theorem integer_inverse_in_base_subring (n : ℤ) : (n : K)⁻¹ ∈ adjoin_range_bounded_integral_presentation (v ∘ e) := by
  have : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
  rw [this]
  exact (adjoin_range_bounded_integral_presentation (v ∘ e)).algebraMap_mem _

theorem integer_inverse_in_adjoin_subalgebra (n : ℤ) : (n : K)⁻¹ ∈ adjoin_subalgebra_integral_closure_localization v e t :=
  (adjoin_subalgebra_integral_closure_localization v e t).algebraMap_mem (⟨_, integer_inverse_in_base_subring v e n⟩ : adjoin_range_bounded_integral_presentation (v ∘ e))

def mv_polynomial_to_integral_closure_ring_hom : MvPolynomial ι ℤ →+* adjoin_range_bounded_integral_presentation (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : adjoin_range_bounded_integral_presentation (v ∘ e))).toRingHom

theorem mv_polynomial_to_integral_closure_coe_eq_aeval (p : MvPolynomial ι ℤ) : (mv_polynomial_to_integral_closure_ring_hom v e p : K) = aeval (v ∘ e) p :=
  ring_hom_commutes_with_aeval_gaussian_theta_transformations (adjoin_range_bounded_integral_presentation (v ∘ e)).val.toRingHom _ p

def integral_closure_level_n_to_limit_ring_hom (n : ℕ) : adjoin_alg_with_inv v e t n →+* adjoin_subalgebra_integral_closure_localization v e t :=
  (adjoin_alg_with_inv v e t n).val.toRingHom.codRestrict (adjoin_subalgebra_integral_closure_localization v e t) fun x => subring_mem_adjoin_subalgebra v e t n x.2

def adjoin_level_n_to_integral_closure_ring_hom (n : ℕ) : ring_closure_with_inverse n (v ∘ e) →+* adjoin_range_bounded_integral_presentation (v ∘ e) :=
  (ring_closure_with_inverse n (v ∘ e)).subtype.codRestrict (adjoin_range_bounded_integral_presentation (v ∘ e)) fun x => integral_closure_n_le_subring _ n x.2

theorem integral_closure_level_n_coe_eq_id (n : ℕ) (x : adjoin_alg_with_inv v e t n) : (integral_closure_level_n_to_limit_ring_hom v e t n x : K) = x := by
  rw [integral_closure_level_n_to_limit_ring_hom, RingHom.codRestrict_apply]
  rfl

theorem adjoin_level_n_coe_eq_id (n : ℕ) (x : ring_closure_with_inverse n (v ∘ e)) : (adjoin_level_n_to_integral_closure_ring_hom v e n x : K) = x := by
  rw [adjoin_level_n_to_integral_closure_ring_hom, RingHom.codRestrict_apply]
  rfl

theorem integral_closure_algebra_map_coe_eq_id (q : adjoin_range_bounded_integral_presentation (v ∘ e)) :
    ((algebraMap (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t) q : adjoin_subalgebra_integral_closure_localization v e t) : K) = q := by
  rw [Subalgebra.coe_algebraMap]
  rfl

omit [CharZero K] in
theorem adjoin_level_n_algebra_map_coe_eq_id (n : ℕ) (r : ring_closure_with_inverse n (v ∘ e)) :
    ((algebraMap (ring_closure_with_inverse n (v ∘ e)) (adjoin_alg_with_inv v e t n) r : adjoin_alg_with_inv v e t n) : K) = r := by
  rw [Subalgebra.coe_algebraMap]
  rfl

@[instance_reducible] def algebra_mv_polynomial_integral_closure_level_n (n : ℕ) : Algebra (MvPolynomial ι ℤ) (adjoin_alg_with_inv v e t n) :=
  (poly_ring_hom_to_subring v e t n).toAlgebra
@[instance_reducible] def algebra_mv_polynomial_integral_closure : Algebra (MvPolynomial ι ℤ) (adjoin_range_bounded_integral_presentation (v ∘ e)) := (mv_polynomial_to_integral_closure_ring_hom v e).toAlgebra
@[instance_reducible] def algebra_integral_closure_level_n_to_limit (n : ℕ) : Algebra (adjoin_alg_with_inv v e t n) (adjoin_subalgebra_integral_closure_localization v e t) :=
  (integral_closure_level_n_to_limit_ring_hom v e t n).toAlgebra
@[instance_reducible] def algebra_mv_polynomial_limit_integral_closure : Algebra (MvPolynomial ι ℤ) (adjoin_subalgebra_integral_closure_localization v e t) :=
  ((algebraMap (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t)).comp (mv_polynomial_to_integral_closure_ring_hom v e)).toAlgebra

@[instance_reducible] def algebra_adjoin_level_n_to_integral_closure (n : ℕ) : Algebra (ring_closure_with_inverse n (v ∘ e)) (adjoin_range_bounded_integral_presentation (v ∘ e)) :=
  (adjoin_level_n_to_integral_closure_ring_hom v e n).toAlgebra
@[instance_reducible] def algebra_adjoin_level_n_to_limit_integral_closure (n : ℕ) : Algebra (ring_closure_with_inverse n (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t) :=
  ((algebraMap (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t)).comp (adjoin_level_n_to_integral_closure_ring_hom v e n)).toAlgebra

theorem algebra_map_adjoin_level_n_eq_ring_hom (n : ℕ) (x : ring_closure_with_inverse n (v ∘ e)) :
    @algebraMap _ _ _ _ (algebra_adjoin_level_n_to_integral_closure v e n) x = adjoin_level_n_to_integral_closure_ring_hom v e n x := rfl
theorem algebra_map_adjoin_level_n_to_limit_eq_composition (n : ℕ) (x : ring_closure_with_inverse n (v ∘ e)) :
    @algebraMap _ _ _ _ (algebra_adjoin_level_n_to_limit_integral_closure v e t n) x =
      algebraMap (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t) (adjoin_level_n_to_integral_closure_ring_hom v e n x) :=
  rfl
omit [CharZero K] in
theorem algebra_map_multivariate_poly_eval_nat (n : ℕ) (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (algebra_mv_polynomial_integral_closure_level_n v e t n) p = poly_ring_hom_to_subring v e t n p := rfl
theorem algebra_map_multivariate_poly_eval (p : MvPolynomial ι ℤ) : @algebraMap _ _ _ _ (algebra_mv_polynomial_integral_closure v e) p = mv_polynomial_to_integral_closure_ring_hom v e p := rfl
theorem algebra_map_element_eval_nat (n : ℕ) (x : adjoin_alg_with_inv v e t n) :
    @algebraMap _ _ _ _ (algebra_integral_closure_level_n_to_limit v e t n) x = integral_closure_level_n_to_limit_ring_hom v e t n x := rfl
theorem algebra_map_composition (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (algebra_mv_polynomial_limit_integral_closure v e t) p = algebraMap (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t) (mv_polynomial_to_integral_closure_ring_hom v e p) := rfl

theorem formally_etale_from_etale_and_injective (n : ℕ) (hE : (poly_ring_hom_to_subring v e t n).Etale)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    Algebra.FormallyEtale (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t) := by
  let _ := algebra_mv_polynomial_integral_closure_level_n v e t n
  let _ := algebra_mv_polynomial_integral_closure v e
  let _ := algebra_integral_closure_level_n_to_limit v e t n
  let _ := algebra_mv_polynomial_limit_integral_closure v e t
  have : IsScalarTower (MvPolynomial ι ℤ) (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (MvPolynomial ι ℤ) (adjoin_alg_with_inv v e t n) (adjoin_subalgebra_integral_closure_localization v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [algebra_map_composition, algebra_map_multivariate_poly_eval_nat, algebra_map_element_eval_nat]
      apply Subtype.ext
      rw [integral_closure_algebra_map_coe_eq_id, integral_closure_level_n_coe_eq_id, poly_ring_hom_cast_eq_aeval, mv_polynomial_to_integral_closure_coe_eq_aeval]
  have : Algebra.Etale (MvPolynomial ι ℤ) (adjoin_alg_with_inv v e t n) := RingHom.etale_algebraMap.1 hE
  have : IsLocalization (nonzero_divisors_image (MvPolynomial ι ℤ)) (adjoin_range_bounded_integral_presentation (v ∘ e)) := by
    refine integer_subring_is_localization (fun p q h => hinj ?_) (integer_inverse_in_subring_is_unit _ (integer_inverse_in_base_subring v e)) fun x => ?_
    · rw [algebra_map_multivariate_poly_eval, algebra_map_multivariate_poly_eval] at h
      have h' := congrArg Subtype.val h
      rwa [mv_polynomial_to_integral_closure_coe_eq_aeval, mv_polynomial_to_integral_closure_coe_eq_aeval] at h'
    · obtain ⟨p, m, hm, h⟩ := integral_closure_char_zero (v ∘ e) x.2
      refine ⟨p, m, hm, ?_⟩
      rw [algebra_map_multivariate_poly_eval]
      apply Subtype.ext
      rw [mv_polynomial_to_integral_closure_coe_eq_aeval, ← h]
      push_cast
      rfl
  have : IsLocalization ((nonzero_divisors_image (MvPolynomial ι ℤ)).map (algebraMap (MvPolynomial ι ℤ) (adjoin_alg_with_inv v e t n)))
      (adjoin_subalgebra_integral_closure_localization v e t) := by
    rw [integer_ring_hom_map_id]
    refine integer_subring_is_localization (fun x y h => ?_) (integer_inverse_in_subring_is_unit _ (integer_inverse_in_adjoin_subalgebra v e t)) fun x => ?_
    · rw [algebra_map_element_eval_nat, algebra_map_element_eval_nat] at h
      have h' := congrArg Subtype.val h
      rw [integral_closure_level_n_coe_eq_id, integral_closure_level_n_coe_eq_id] at h'
      exact Subtype.ext h'
    · obtain ⟨c, hc, m, hm, h⟩ := adjoin_element_cleared_by_integer v e t n x.2
      refine ⟨⟨c, hc⟩, m, hm, ?_⟩
      rw [algebra_map_element_eval_nat]
      apply Subtype.ext
      rw [integral_closure_level_n_coe_eq_id]
      push_cast
      exact h
  exact Algebra.FormallyEtale.localization_map (S := adjoin_alg_with_inv v e t n) (nonzero_divisors_image (MvPolynomial ι ℤ))

theorem formally_unramified_transfer_integral_closure_localization (n : ℕ)
    [Algebra.FormallySmooth (ring_closure_with_inverse n (v ∘ e)) (adjoin_alg_with_inv v e t n)]
    [Algebra.FormallyUnramified (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t)] :
    Algebra.FormallyUnramified (ring_closure_with_inverse n (v ∘ e)) (adjoin_alg_with_inv v e t n) := by
  let _ := algebra_adjoin_level_n_to_integral_closure v e n
  let _ := algebra_integral_closure_level_n_to_limit v e t n
  let _ := algebra_adjoin_level_n_to_limit_integral_closure v e t n
  have : IsScalarTower (ring_closure_with_inverse n (v ∘ e)) (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_subalgebra_integral_closure_localization v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (ring_closure_with_inverse n (v ∘ e)) (adjoin_alg_with_inv v e t n) (adjoin_subalgebra_integral_closure_localization v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [algebra_map_adjoin_level_n_to_limit_eq_composition, algebra_map_element_eval_nat]
      apply Subtype.ext
      rw [integral_closure_algebra_map_coe_eq_id, integral_closure_level_n_coe_eq_id, adjoin_level_n_coe_eq_id, adjoin_level_n_algebra_map_coe_eq_id]
  have : IsLocalization (nonzero_divisors_image (ring_closure_with_inverse n (v ∘ e))) (adjoin_range_bounded_integral_presentation (v ∘ e)) := by
    refine integer_subring_is_localization (fun x y h => ?_) (integer_inverse_in_subring_is_unit _ (integer_inverse_in_base_subring v e)) fun x => ?_
    · rw [algebra_map_adjoin_level_n_eq_ring_hom, algebra_map_adjoin_level_n_eq_ring_hom] at h
      have h' := congrArg Subtype.val h
      rw [adjoin_level_n_coe_eq_id, adjoin_level_n_coe_eq_id] at h'
      exact Subtype.ext h'
    obtain ⟨p, m, hm, h⟩ := integral_closure_char_zero (v ∘ e) x.2
    refine ⟨(⟨aeval (v ∘ e) p, aeval_t_in_adjoin_t (ring_closure_with_inverse n (v ∘ e))
      (fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) p⟩ : ring_closure_with_inverse n (v ∘ e)),
      m, hm, ?_⟩
    rw [algebra_map_adjoin_level_n_eq_ring_hom]
    apply Subtype.ext
    rw [adjoin_level_n_coe_eq_id]
    push_cast
    exact h
  have : IsLocalization (Algebra.algebraMapSubmonoid (adjoin_alg_with_inv v e t n) (nonzero_divisors_image (ring_closure_with_inverse n (v ∘ e))))
      (adjoin_subalgebra_integral_closure_localization v e t) := by
    change IsLocalization ((nonzero_divisors_image (ring_closure_with_inverse n (v ∘ e))).map (algebraMap (ring_closure_with_inverse n (v ∘ e)) (adjoin_alg_with_inv v e t n)))
      (adjoin_subalgebra_integral_closure_localization v e t)
    rw [integer_ring_hom_map_id]
    refine integer_subring_is_localization (fun x y h => ?_) (integer_inverse_in_subring_is_unit _ (integer_inverse_in_adjoin_subalgebra v e t)) fun x => ?_
    · rw [algebra_map_element_eval_nat, algebra_map_element_eval_nat] at h
      have h' := congrArg Subtype.val h
      rw [integral_closure_level_n_coe_eq_id, integral_closure_level_n_coe_eq_id] at h'
      exact Subtype.ext h'
    obtain ⟨c, hc, m, hm, h⟩ := adjoin_element_cleared_by_integer v e t n x.2
    refine ⟨⟨c, hc⟩, m, hm, ?_⟩
    rw [algebra_map_element_eval_nat]
    apply Subtype.ext
    rw [integral_closure_level_n_coe_eq_id]
    push_cast
    exact h
  have hloc : IsLocalizedModule (nonzero_divisors_image (ring_closure_with_inverse n (v ∘ e)))
      ((KaehlerDifferential.map (ring_closure_with_inverse n (v ∘ e)) (adjoin_range_bounded_integral_presentation (v ∘ e)) (adjoin_alg_with_inv v e t n)
        (adjoin_subalgebra_integral_closure_localization v e t)).restrictScalars (ring_closure_with_inverse n (v ∘ e))) := inferInstance
  suffices h : ∀ x : Ω[adjoin_alg_with_inv v e t n⁄ring_closure_with_inverse n (v ∘ e)], x = 0 from
    ⟨⟨fun x y => (h x).trans (h y).symm⟩⟩
  intro x
  obtain ⟨c, hc⟩ := hloc.exists_of_eq (x₁ := x) (x₂ := 0)
    (@Subsingleton.elim _ Algebra.FormallyUnramified.subsingleton_kaehlerDifferential _ _)
  obtain ⟨_, m, hm, rfl⟩ := c
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  have hz : m • x = 0 := by
    rw [smul_zero] at hc
    have hc' : (Int.castRingHom (ring_closure_with_inverse n (v ∘ e)) m) • x = 0 := hc
    rwa [eq_intCast, Int.cast_smul_eq_zsmul] at hc'
  have hS : ((m : adjoin_alg_with_inv v e t n)) ∈ nonZeroDivisors (adjoin_alg_with_inv v e t n) := by
    refine mem_nonZeroDivisors_of_ne_zero fun h => hm0 ?_
    have := congrArg Subtype.val h
    push_cast at this
    exact_mod_cast this
  refine Module.Flat.isSMulRegular_of_nonZeroDivisors hS ?_
  change (m : adjoin_alg_with_inv v e t n) • x = (m : adjoin_alg_with_inv v e t n) • 0
  rw [smul_zero, Int.cast_smul_eq_zsmul]
  exact hz

end Rational


end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift.integral_closure_localization
