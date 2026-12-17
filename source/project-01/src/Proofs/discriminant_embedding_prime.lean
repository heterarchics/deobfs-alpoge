import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open NumberField

namespace P

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem lt_one_iff_mem_maximal_ideal (w : FinitePlace L) (x : 𝓞 L) :
    w (algebraMap (𝓞 L) L x) < 1 ↔ x ∈ (FinitePlace.maximalIdeal w).asIdeal := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_lt_one_iff_mem L (v := FinitePlace.maximalIdeal w) x

theorem le_one_of_ring_of_integers (w : FinitePlace L) (x : 𝓞 L) : w (algebraMap (𝓞 L) L x) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one L (v := FinitePlace.maximalIdeal w) x

omit [NumberField K] [NumberField L] in
theorem map_ring_hom_commutes (σ : K →+* L) (z : 𝓞 K) :
    algebraMap (𝓞 L) L (RingOfIntegers.mapRingHom σ z) = σ (algebraMap (𝓞 K) K z) := rfl

theorem norm_le_one_clears_denominator (σ : K →+* L) (w : FinitePlace L) (a : K) (ha : w (σ a) ≤ 1)
    (hP : (FinitePlace.maximalIdeal w).asIdeal.comap (RingOfIntegers.mapRingHom σ) ≠ ⊥) :
    ∃ x y : 𝓞 K, y ∉ (FinitePlace.maximalIdeal w).asIdeal.comap (RingOfIntegers.mapRingHom σ) ∧
      algebraMap (𝓞 K) K y * a = algebraMap (𝓞 K) K x := by
  classical
  set Q := (FinitePlace.maximalIdeal w).asIdeal with hQ
  set P := Q.comap (RingOfIntegers.mapRingHom σ) with h_p_def_4
  have : Q.IsPrime := (FinitePlace.maximalIdeal w).isPrime
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have h_colon_char : ∀ z : 𝓞 K, z ∈ P ↔ w (σ (algebraMap (𝓞 K) K z)) < 1 := fun z => by
    rw [Ideal.mem_comap, ← lt_one_iff_mem_maximal_ideal, map_ring_hom_commutes]
  have h_alg_elem_bound : ∀ z : 𝓞 K, w (σ (algebraMap (𝓞 K) K z)) ≤ 1 := fun z => by
    rw [← map_ring_hom_commutes]; exact le_one_of_ring_of_integers w _
  have uniqueness_under_tame : ∀ z : 𝓞 K, z ∉ P → w (σ (algebraMap (𝓞 K) K z)) = 1 := fun z hz =>
    le_antisymm (h_alg_elem_bound z) (not_lt.mp fun h => hz ((h_colon_char z).mpr h))
  let R := Localization.AtPrime P
  have : IsDomain R := IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors P)
  haveI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hP R
  obtain ⟨x0, residual_vector, hy0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have h_residual_nonzero : algebraMap (𝓞 K) K residual_vector ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hy0)
  have residual_vector_pos : 0 < w (σ (algebraMap (𝓞 K) K residual_vector)) :=
    FinitePlace.pos_iff.mpr ((map_ne_zero σ).mpr h_residual_nonzero)
  have key : ∀ (u v r : 𝓞 K) (s : P.primeCompl),
      algebraMap (𝓞 K) R u * IsLocalization.mk' R r s = algebraMap (𝓞 K) R v → u * r = v * s := by
    intro u v r s h
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul,
      IsLocalization.eq_iff_exists P.primeCompl] at h
    obtain ⟨t, ht⟩ := h
    have height_of_finite_family_nonneg : (t : 𝓞 K) ≠ 0 := fun h0 => t.2 (h0 ▸ P.zero_mem)
    exact mul_left_cancel₀ height_of_finite_family_nonneg ht
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap (𝓞 K) R x0) (algebraMap (𝓞 K) R residual_vector)
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
    have e := key _ _ _ _ hc
    have eK : algebraMap (𝓞 K) K x0 * algebraMap (𝓞 K) K r =
        algebraMap (𝓞 K) K residual_vector * algebraMap (𝓞 K) K s := by
      rw [← map_mul, ← map_mul, e]
    by_cases hr : r ∈ P
    · exfalso
      have e' := congrArg (fun z : K => w (σ z)) eK
      simp only [map_mul] at e'
      rw [uniqueness_under_tame s s.2, mul_one] at e'
      have hx : w (σ (algebraMap (𝓞 K) K x0)) ≤ w (σ (algebraMap (𝓞 K) K residual_vector)) := by
        rw [map_div₀, map_div₀, div_le_one residual_vector_pos] at ha; exact ha
      have hr' := (h_colon_char r).mp hr
      have h0 : 0 ≤ w (σ (algebraMap (𝓞 K) K r)) := apply_nonneg w _
      have : w (σ (algebraMap (𝓞 K) K residual_vector)) < w (σ (algebraMap (𝓞 K) K residual_vector)) := by
        calc w (σ (algebraMap (𝓞 K) K residual_vector))
            = w (σ (algebraMap (𝓞 K) K x0)) * w (σ (algebraMap (𝓞 K) K r)) := e'.symm
          _ ≤ w (σ (algebraMap (𝓞 K) K residual_vector)) * w (σ (algebraMap (𝓞 K) K r)) :=
            mul_le_mul_of_nonneg_right hx h0
          _ < w (σ (algebraMap (𝓞 K) K residual_vector)) := mul_lt_of_lt_one_right residual_vector_pos hr'
      exact lt_irrefl _ this
    · refine ⟨s, r, hr, ?_⟩
      rw [mul_div_assoc', div_eq_iff h_residual_nonzero]
      linear_combination eK
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl c
    have e := key _ _ _ _ hc
    have eK : algebraMap (𝓞 K) K residual_vector * algebraMap (𝓞 K) K r =
        algebraMap (𝓞 K) K x0 * algebraMap (𝓞 K) K s := by
      rw [← map_mul, ← map_mul, e]
    refine ⟨r, s, s.2, ?_⟩
    rw [mul_div_assoc', div_eq_iff h_residual_nonzero]
    linear_combination -eK

theorem discriminant_as_squared_transition_matrix_det (hL : Fintype.card (K →+* L) = Module.finrank ℚ K)
    (e' : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →+* L)) :
    ((discr K : ℤ) : L) = (Matrix.of fun i j => e' j (integralBasis K i)).det ^ 2 := by
  classical
  let E := AlgebraicClosure L
  let ι : L →+* E := algebraMap L E
  let φ : (K →+* L) → (K →ₐ[ℚ] E) := fun σ => (ι.comp σ).toRatAlgHom
  have hφ : Function.Injective φ := by
    intro σ τ h
    ext x
    have := congrArg (fun f : K →ₐ[ℚ] E => f x) h
    exact ι.injective this
  have h_orthogonality : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hφ, by rw [AlgHom.card ℚ K E, hL]⟩
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] E) :=
    e'.trans (Equiv.ofBijective φ h_orthogonality)
  have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ E (integralBasis K) e
  have h2 : Algebra.embeddingsMatrixReindex ℚ E (integralBasis K) e =
      ι.mapMatrix (Matrix.of fun i j => e' j (integralBasis K i)) := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, e, φ, ι]
  rw [h2, ← RingHom.map_det, ← map_pow, ← coe_discr, map_intCast] at h1
  apply ι.injective
  rw [map_intCast, h1]

end P

open P in
theorem almost_finite_zeros {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (hL : Fintype.card (K →+* L) = Module.finrank ℚ K)
    (p : ℕ) (h_dvd_discr : (p : ℤ) ∣ NumberField.discr K)
    (w : FinitePlace L) (hw : w (p : L) < 1) :
    ∃ σ σ' : K →+* L, σ ≠ σ' ∧ ∀ a : K, w (σ a) ≤ 1 → w (σ' a - σ a) < 1 := by
  classical
  set Q := (FinitePlace.maximalIdeal w).asIdeal with hQ
  have : Q.IsPrime := (FinitePlace.maximalIdeal w).isPrime
  let κ := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hcard : Fintype.card κ = Fintype.card (K →+* L) := by
    rw [hL, Module.finrank_eq_card_basis (integralBasis K)]
  let e' : κ ≃ (K →+* L) := Fintype.equivOfCardEq hcard
  let A : Matrix κ κ (𝓞 L) :=
    Matrix.of fun i j => RingOfIntegers.mapRingHom (e' j) (RingOfIntegers.basis K i)
  have hA : (algebraMap (𝓞 L) L).mapMatrix A = Matrix.of fun i j => e' j (integralBasis K i) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, A, integralBasis_apply]
    exact map_ring_hom_commutes _ _
  have hdisc := discriminant_as_squared_transition_matrix_det hL e'
  rw [← hA, ← RingHom.map_det] at hdisc
  obtain ⟨m, hm⟩ := h_dvd_discr
  have det_bound_divisibility : A.det ∈ Q := by
    rw [← lt_one_iff_mem_maximal_ideal]
    have h1 : w (algebraMap (𝓞 L) L A.det) ^ 2 = w (p : L) * w (m : L) := by
      rw [← map_pow, ← hdisc, hm]
      push_cast
      rw [map_mul]
    have h2 : w (m : L) ≤ 1 := by
      have := le_one_of_ring_of_integers w (m : 𝓞 L)
      simpa using this
    have h3 : 0 ≤ w (p : L) := apply_nonneg w _
    by_contra independent_on_Z
    push Not at independent_on_Z
    nlinarith [mul_le_mul_of_nonneg_left h2 h3, independent_on_Z, hw]
  let k := 𝓞 L ⧸ Q
  let ρ : 𝓞 L →+* k := Ideal.Quotient.mk Q
  let B : Matrix κ κ k := ρ.mapMatrix A
  have hB : B.det = 0 := by
    rw [← RingHom.map_det]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr det_bound_divisibility
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB
  let τ : (K →+* L) → (𝓞 K →* k) := fun σ => (ρ.comp (RingOfIntegers.mapRingHom σ)).toMonoidHom
  have hτ : ∀ σ z, τ σ z = ρ (RingOfIntegers.mapRingHom σ z) := fun _ _ => rfl
  have h_not_injective : ¬ Function.Injective (fun j : κ => τ (e' j)) := by
    intro hinj
    have li := (linearIndependent_monoidHom (𝓞 K) k).comp _ hinj
    rw [Fintype.linearIndependent_iff] at li
    apply hc0
    funext j
    refine li c ?_ j
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply, hτ]
    rw [← (RingOfIntegers.basis K).sum_repr x]
    simp only [map_sum, map_zsmul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, B, A, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Pi.zero_apply] at hi
    simp only [zsmul_eq_mul]
    calc _ = (((RingOfIntegers.basis K).repr x i : ℤ) : k) *
          ∑ j, ρ (RingOfIntegers.mapRingHom (e' j) (RingOfIntegers.basis K i)) * c j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hi, mul_zero]
  rw [Function.not_injective_iff] at h_not_injective
  obtain ⟨i, j, hij, kernel_nonzero⟩ := h_not_injective
  set σ := e' i with sigma_def
  set σ' := e' j with h_sigma_def_2
  have hσ : σ ≠ σ' := e'.injective.ne kernel_nonzero
  have h_forall_z : ∀ z : 𝓞 K,
      ρ (RingOfIntegers.mapRingHom σ z) = ρ (RingOfIntegers.mapRingHom σ' z) :=
    fun z => DFunLike.congr_fun hij z
  refine ⟨σ, σ', hσ, fun a ha => ?_⟩
  have hpP : (p : 𝓞 K) ∈ Q.comap (RingOfIntegers.mapRingHom σ) := by
    rw [Ideal.mem_comap, ← lt_one_iff_mem_maximal_ideal]
    simpa using hw
  have hP : Q.comap (RingOfIntegers.mapRingHom σ) ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpP
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact discr_ne_zero K (by simpa using hm)
    exact hp0 (by exact_mod_cast hpP)
  obtain ⟨x, y, h_y_exists_8, hxy⟩ := norm_le_one_clears_denominator σ w a ha hP
  have hy1 : w (σ (algebraMap (𝓞 K) K y)) = 1 := by
    rw [← map_ring_hom_commutes]
    refine le_antisymm (le_one_of_ring_of_integers w _) (not_lt.mp fun h => h_y_exists_8 ?_)
    rw [Ideal.mem_comap, ← lt_one_iff_mem_maximal_ideal]
    exact h
  have h_w_sigma_eq_one : w (σ' (algebraMap (𝓞 K) K y)) = 1 := by
    rw [← map_ring_hom_commutes]
    refine le_antisymm (le_one_of_ring_of_integers w _) (not_lt.mp fun h => h_y_exists_8 ?_)
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    change ρ _ = 0
    rw [h_forall_z, Ideal.Quotient.eq_zero_iff_mem, ← lt_one_iff_mem_maximal_ideal]
    exact h
  set N := RingOfIntegers.mapRingHom σ' x * RingOfIntegers.mapRingHom σ y -
    RingOfIntegers.mapRingHom σ x * RingOfIntegers.mapRingHom σ' y with hN
  have h_val_integrality : N ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change ρ N = 0
    rw [hN, map_sub, map_mul, map_mul, ← h_forall_z x, ← h_forall_z y, sub_self]
  have h_beta_nat_multiple := (lt_one_iff_mem_maximal_ideal w N).mpr h_val_integrality
  have h_intro_28 : algebraMap (𝓞 L) L N = σ' (algebraMap (𝓞 K) K x) * σ (algebraMap (𝓞 K) K y) -
      σ (algebraMap (𝓞 K) K x) * σ' (algebraMap (𝓞 K) K y) := by
    rw [hN, map_sub, map_mul, map_mul, map_ring_hom_commutes, map_ring_hom_commutes, map_ring_hom_commutes, map_ring_hom_commutes]
  have h1 : σ' (algebraMap (𝓞 K) K y) * σ' a = σ' (algebraMap (𝓞 K) K x) := by
    rw [← map_mul, hxy]
  have h2 : σ (algebraMap (𝓞 K) K y) * σ a = σ (algebraMap (𝓞 K) K x) := by
    rw [← map_mul, hxy]
  have h3 : (σ' a - σ a) * (σ' (algebraMap (𝓞 K) K y) * σ (algebraMap (𝓞 K) K y)) =
      algebraMap (𝓞 L) L N := by
    rw [h_intro_28]
    linear_combination σ (algebraMap (𝓞 K) K y) * h1 - σ' (algebraMap (𝓞 K) K y) * h2
  have h4 := congrArg w h3
  rw [map_mul, map_mul, hy1, h_w_sigma_eq_one, mul_one, mul_one] at h4
  rw [h4]
  exact h_beta_nat_multiple

end height_comparison_framework
