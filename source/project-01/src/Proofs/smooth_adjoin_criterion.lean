module
public import Proofs.bounded_integral_presentation
public import Proofs.taylor_eval_derivative

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation.smooth_algebra_and_nullstellensatz
open MvPolynomial

variable {K ι κ μ ν : Type} [Field K] [CharZero K] [Finite ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem smooth_algebra_adjoin_criterion (w : ι → K) (z : κ → K) (F : μ → MvPolynomial (κ ⊕ ι) ℤ)
    (h : ν → MvPolynomial ι ℤ) (N n₁ N₀ : ℕ) (hN : N ≠ 0) (hn₁ : n₁ ∣ N) (hN₀ : N₀ ∣ N)
    (hF : ∀ j, F j ∈ kernel_eval_hom (Sum.elim z w))
    (eval_map_span_condition : ∀ Q ∈ kernel_eval_hom (Sum.elim z w), ∃ a : ℕ, n₁ ^ a • Q ∈ Ideal.span (Set.range F))
    (hh : ∀ i, h i ∈ kernel_eval_hom w) (e : κ → μ → MvPolynomial (κ ⊕ ι) ℤ) (c : μ → μ → μ → MvPolynomial (κ ⊕ ι) ℤ)
    (d : μ → ν → MvPolynomial (κ ⊕ ι) ℤ)
    (fiber_product_construction : ∀ j, N₀ • F j = ∑ t, pderiv (Sum.inl t) (F j) * ∑ k, e t k * F k +
      ∑ l, ∑ k, c j l k * (F l * F k) + ∑ i, d j i * rename Sum.inr (h i)) :
    Algebra.Smooth (ring_closure_with_inverse N w) (Algebra.adjoin (ring_closure_with_inverse N w) (Set.range z)) := by
  classical
  set A := ring_closure_with_inverse N w with ha_def_2
  have noetherian_factorization : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h_norm_inv_eq_one : (N : K)⁻¹ ∈ A := Subring.subset_closure (Set.mem_insert _ _)
  have hw : ∀ i, w i ∈ A := fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  let h_spec_map_eq : ι → A := fun i => ⟨w i, hw i⟩
  have h_is_unit_9 : IsUnit (N : A) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(N : K)⁻¹, h_norm_inv_eq_one⟩, ?_⟩
    ext
    simp [noetherian_factorization]
  have hunit : ∀ m : ℕ, m ∣ N → IsUnit (m : A) := fun m hm =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast hm) h_is_unit_9
  have h_div_is_unit : ∀ m : ℕ, m ∣ N → IsUnit (m : MvPolynomial κ A) := fun m hm => by
    rw [← map_natCast (C : A →+* MvPolynomial κ A)]
    exact (hunit m hm).map _
  set B := Algebra.adjoin A (Set.range z) with b_def
  let choose_good_lift : κ → B := fun t => ⟨z t, Algebra.subset_adjoin ⟨t, rfl⟩⟩
  let f : MvPolynomial κ A →ₐ[A] B := aeval choose_good_lift
  have norm_sq_eq_3 : ∀ Q, ((f Q : B) : K) = aeval z Q := fun Q =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (f := choose_good_lift) B.val) Q
  set I := RingHom.ker f.toRingHom with eq_i_def
  have h_mem_iff_mul_eq_zero : ∀ Q, Q ∈ I ↔ aeval z Q = 0 := by
    intro Q
    rw [RingHom.mem_ker, ← norm_sq_eq_3]
    exact ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩
  let eval_general : MvPolynomial ι ℤ →+* A := eval₂Hom (Int.castRingHom A) h_spec_map_eq
  have eval_valuation_bound : ∀ P, (eval_general P : K) = aeval w P := by
    intro P
    have : A.subtype.comp eval_general = (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [eval_general]
      · intro i; simp [eval_general, h_spec_map_eq]
    exact RingHom.congr_fun this P
  let ψ : MvPolynomial (κ ⊕ ι) ℤ →+* MvPolynomial κ A :=
    eval₂Hom (C.comp (Int.castRingHom A)) (Sum.elim X fun i => C (h_spec_map_eq i))
  have h_embed_prop : ∀ s, ψ (X (Sum.inl s)) = X s := fun s => by simp [ψ]
  have h_psi_eval_general : ∀ P, ψ (rename Sum.inr P) = C (eval_general P) := by
    intro P
    have : ψ.comp (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom = C.comp eval_general := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ, eval_general]
      · intro i; simp [ψ, eval_general]
    exact RingHom.congr_fun this P
  have h_psi_eq_2 : ∀ Q, aeval z (ψ Q) = aeval (Sum.elim z w) Q := by
    intro Q
    have : (aeval z : MvPolynomial κ A →ₐ[A] K).toRingHom.comp ψ =
        (aeval (Sum.elim z w) : MvPolynomial (κ ⊕ ι) ℤ →ₐ[ℤ] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ]
      · intro i
        cases i with
        | inl s => simp [ψ]
        | inr i =>
          simp [ψ, h_spec_map_eq]
          rfl
    exact RingHom.congr_fun this Q
  have pderiv_comm : ∀ t Q, ψ (pderiv (Sum.inl t) Q) = pderiv t (ψ Q) := fun t Q =>
    bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.pderiv_commutes_with_eval2hom (Int.castRingHom A) h_spec_map_eq t Q
  have h_psi_inclusion : ∀ i, ψ (rename Sum.inr (h i)) = 0 := by
    intro i
    rw [h_psi_eval_general]
    have : eval_general (h i) = 0 := Subtype.ext (by rw [eval_valuation_bound]; exact hh i)
    rw [this, map_zero]
  have hFI : ∀ j, ψ (F j) ∈ I := fun j => (h_mem_iff_mul_eq_zero _).mpr ((h_psi_eq_2 _).trans (hF j))
  have h_eval_lift_zero : ∀ x ∈ ring_closure_with_inverse N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * x = aeval w P := by
    intro x hx
    change x ∈ Subring.closure _ at hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · exact ⟨1, 1, by simp [noetherian_factorization]⟩
      · exact ⟨0, X i, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, (N : MvPolynomial ι ℤ) ^ l * P + (N : MvPolynomial ι ℤ) ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by simp only [map_neg, ← hP]; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      simp only [map_mul, ← hP, ← hQ]
      ring
  have hlift : ∀ Q : MvPolynomial κ A, ∃ (k : ℕ) (Q' : MvPolynomial (κ ⊕ ι) ℤ),
      (N : MvPolynomial κ A) ^ k * Q = ψ Q' := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨k, P, hP⟩ := h_eval_lift_zero a a.2
      refine ⟨k, rename Sum.inr P, ?_⟩
      have ha : (N : A) ^ k * a = eval_general P := Subtype.ext (by simp [eval_valuation_bound, ← hP])
      rw [h_psi_eval_general, ← ha, map_mul, map_pow, map_natCast]
    | add p q hp hq =>
      obtain ⟨k, P, hP⟩ := hp
      obtain ⟨l, Q, hQ⟩ := hq
      refine ⟨k + l, (N : MvPolynomial (κ ⊕ ι) ℤ) ^ l * P + (N : MvPolynomial (κ ⊕ ι) ℤ) ^ k * Q, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | mul_X p s hp =>
      obtain ⟨k, P, hP⟩ := hp
      refine ⟨k, P * X (Sum.inl s), ?_⟩
      rw [map_mul, ← hP, h_embed_prop, mul_assoc]
  have h_choose_witness_3 : I ≤ Ideal.span (Set.range fun j => ψ (F j)) := by
    intro Q hQ
    obtain ⟨k, Q', hQ'⟩ := hlift Q
    have hrel : Q' ∈ kernel_eval_hom (Sum.elim z w) := by
      refine RingHom.mem_ker.mpr ?_
      rw [← h_psi_eq_2, ← hQ', map_mul, (h_mem_iff_mul_eq_zero Q).mp hQ, mul_zero]
    obtain ⟨a, ha⟩ := eval_map_span_condition Q' hrel
    have h1 : ψ (n₁ ^ a • Q') ∈ Ideal.span (Set.range fun j => ψ (F j)) := by
      have := Ideal.mem_map_of_mem ψ ha
      rwa [Ideal.map_span, ← Set.range_comp] at this
    rw [nsmul_eq_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, ← hQ', ← mul_assoc] at h1
    have hu : IsUnit ((n₁ : MvPolynomial κ A) ^ a * (N : MvPolynomial κ A) ^ k) :=
      ((h_div_is_unit n₁ hn₁).pow a).mul ((h_div_is_unit N dvd_rfl).pow k)
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h1
  let u₀ : A := ↑(hunit N₀ hN₀).unit⁻¹
  have h_u0_le_u : u₀ * (N₀ : A) = 1 := (hunit N₀ hN₀).val_inv_mul
  let U : κ → MvPolynomial κ A := fun t => C u₀ * ∑ k, ψ (e t k) * ψ (F k)
  have hUI : ∀ t, U t ∈ I := fun t =>
    Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hFI k))
  have hsq : ∀ j, ψ (F j) - ∑ t, pderiv t (ψ (F j)) * U t ∈ I ^ 2 := by
    intro j
    have hj := congrArg ψ (fiber_product_construction j)
    simp only [nsmul_eq_mul, map_mul, map_natCast, map_add, map_sum, h_psi_inclusion, mul_zero,
      Finset.sum_const_zero, add_zero, pderiv_comm] at hj
    have hR : ∑ l, ∑ k, ψ (c j l k) * (ψ (F l) * ψ (F k)) ∈ I ^ 2 :=
      Ideal.sum_mem _ fun l _ => Ideal.sum_mem _ fun k _ =>
        Ideal.mul_mem_left _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul (hFI l) (hFI k))
    have h1 : ∑ t, pderiv t (ψ (F j)) * U t =
        C u₀ * ∑ t, pderiv t (ψ (F j)) * ∑ k, ψ (e t k) * ψ (F k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by simp only [U]; ring
    have h2 : C u₀ * (N₀ : MvPolynomial κ A) = 1 := by
      rw [← map_natCast (C : A →+* MvPolynomial κ A), ← map_mul, h_u0_le_u, map_one]
    have h3 : ψ (F j) - ∑ t, pderiv t (ψ (F j)) * U t =
        C u₀ * ∑ l, ∑ k, ψ (c j l k) * (ψ (F l) * ψ (F k)) := by
      rw [h1]
      linear_combination (C u₀) * hj - ψ (F j) * h2
    rw [h3]
    exact Ideal.mul_mem_left _ _ hR
  have hUle : Ideal.span (Set.range U) ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hUI)
  have span_sq_le : Ideal.span (Set.range U) ^ 2 ≤ I ^ 2 := by
    rw [pow_two, pow_two]; exact Ideal.mul_mono hUle hUle
  have pair_shift_succ : ∀ j, aeval (fun t => X t - U t) (ψ (F j)) ∈ I ^ 2 := by
    intro j
    have := add_mem (span_sq_le (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.aeval_taylor_modulo_square U (ψ (F j)))) (hsq j)
    rwa [sub_add_cancel] at this
  let s₀ : MvPolynomial κ A →ₐ[A] MvPolynomial κ A ⧸ I ^ 2 :=
    (Ideal.Quotient.mkₐ A (I ^ 2)).comp (aeval fun t => X t - U t)
  have existence_of_differentiable_determinant_function : I ≤ RingHom.ker s₀ := by
    refine le_trans h_choose_witness_3 (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [s₀, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact pair_shift_succ j
  have bilinear_form_sub_left : Function.Surjective f := by
    rintro ⟨b, hb⟩
    have hb' : b ∈ (aeval z : MvPolynomial κ A →ₐ[A] K).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact hb
    obtain ⟨Q, hQ⟩ := hb'
    exact ⟨Q, Subtype.ext ((norm_sq_eq_3 Q).trans hQ)⟩
  let eB : (MvPolynomial κ A ⧸ I) ≃ₐ[A] B :=
    (Ideal.quotientEquivAlgOfEq A (rfl : I = RingHom.ker f)).trans (Ideal.quotientKerAlgEquivOfSurjective bilinear_form_sub_left)
  let g : B →ₐ[A] MvPolynomial κ A ⧸ I ^ 2 :=
    (Ideal.Quotient.liftₐ I s₀ fun Q hQ => RingHom.mem_ker.mp (existence_of_differentiable_determinant_function hQ)).comp (eB.symm : B →ₐ[A] MvPolynomial κ A ⧸ I)
  have hfU : ∀ t, f (X t - U t) = choose_good_lift t := by
    intro t
    have : f (U t) = 0 := RingHom.mem_ker.mp (hUI t)
    rw [map_sub, this, sub_zero]
    simp [f]
  have hg : f.kerSquareLift.comp g = AlgHom.id A B := by
    apply AlgHom.ext
    intro b
    obtain ⟨Q, rfl⟩ := bilinear_form_sub_left b
    have he : eB.symm (f Q) = Ideal.Quotient.mk _ Q := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    have h_last_hyp_2 : g (f Q) = Ideal.Quotient.mk (I ^ 2) (aeval (fun t => X t - U t) Q) := by
      change Ideal.Quotient.liftₐ I s₀ (fun Q hQ => RingHom.mem_ker.mp (existence_of_differentiable_determinant_function hQ)) (eB.symm (f Q)) = _
      rw [he]
      rfl
    rw [AlgHom.comp_apply, h_last_hyp_2, AlgHom.kerSquareLift_mk, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [hfU, AlgHom.id_apply]
    rfl
  have : IsNoetherianRing A := by
    let φ : MvPolynomial (Option ι) ℤ →+* A :=
      eval₂Hom (Int.castRingHom A) fun o => o.elim ⟨(N : K)⁻¹, h_norm_inv_eq_one⟩ h_spec_map_eq
    refine isNoetherianRing_of_surjective _ _ φ ?_
    rintro ⟨y, hy⟩
    have hle : ring_closure_with_inverse N w ≤ (φ.range).map A.subtype := by
      refine (Subring.closure_le (t := (φ.range).map A.subtype)).mpr ?_
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨(N : K)⁻¹, h_norm_inv_eq_one⟩, ⟨X none, by simp [φ]⟩, rfl⟩
      · exact ⟨h_spec_map_eq i, ⟨X (some i), by simp [φ]⟩, rfl⟩
    obtain ⟨x, ⟨P, rfl⟩, hx⟩ := hle hy
    exact ⟨P, Subtype.ext hx⟩
  have eval_homogeneous_scaling_integral_nullstellensatz : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_split f g hg
  have hft : Algebra.FiniteType A B := Algebra.FiniteType.of_surjective f bilinear_form_sub_left
  exact ⟨eval_homogeneous_scaling_integral_nullstellensatz, Algebra.FinitePresentation.of_finiteType.mp hft⟩

end bounded_height_framework_2.bounded_integral_presentation.smooth_algebra_and_nullstellensatz
