module
public import Proofs.derivation_height_nonvanishing
public import Proofs.integral_extension

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schuel_schanuel_height_transfer
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {E Ω ι : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem growth_bound_local_lipschitz (W : ι → Ω) (x : ι → E) (hWx : def_specialization E W x) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A), (∀ i, φ ⟨W i, hW i⟩ = x i) ∧
      (∀ a : A, φ a ≠ 0 → IsUnit a) ∧
      ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
        φ a * aeval x s = aeval x t := by
  classical
  let evaluate_bounded_monomials : MvPolynomial ι E →ₐ[E] E := aeval x
  let eval_witt_poly : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker evaluate_bounded_monomials.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (evaluate_bounded_monomials s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have h_unique : ∀ s : P.primeCompl, IsUnit (eval_witt_poly s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let lift_p_exists : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom h_unique
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have h_2l_le_w : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      lift_p_exists (IsLocalization.mk' Lp t s) = v ↔ eval_witt_poly t = eval_witt_poly s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have rank_subset_le : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ evaluate_bounded_monomials t = evaluate_bounded_monomials s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let A : Subalgebra E Ω := lift_p_exists.range
  let rr : Lp →+* A := (lift_p_exists.rangeRestrict : Lp →+* A)
  have h_r_le_r_prime : Function.Surjective rr := lift_p_exists.rangeRestrict_surjective
  let ring_hom_lx : Lp →+* E := lx
  have existence_of_differentiable_determinant_function : RingHom.ker rr ≤ RingHom.ker ring_hom_lx := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : lift_p_exists (IsLocalization.mk' Lp t s) = 0 := congrArg Subtype.val hz
    rw [h_2l_le_w, mul_zero] at h0
    exact (rank_subset_le t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let lin_map_2 : A →+* E := rr.liftOfSurjective h_r_le_r_prime ⟨ring_hom_lx, existence_of_differentiable_determinant_function⟩
  have card_le_k : ∀ z, lin_map_2 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply h_r_le_r_prime ⟨ring_hom_lx, existence_of_differentiable_determinant_function⟩ z
  have h_next_component : ∀ p, (rr (algebraMap _ Lp p) : Ω) = eval_witt_poly p := fun p => IsLocalization.lift_eq _ _
  have lift_eq_eval_mono : ∀ p, lin_map_2 (rr (algebraMap _ Lp p)) = evaluate_bounded_monomials p := fun p => (card_le_k _).trans (IsLocalization.lift_eq _ _)
  have hcomm : ∀ e : E, lin_map_2 (algebraMap E A e) = e := fun e => by
    have h : algebraMap E A e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [h_next_component]; simp [eval_witt_poly])
    rw [h, lift_eq_eval_mono]
    simp [evaluate_bounded_monomials]
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[E] E, ∀ z, φ z = lin_map_2 z := ⟨{ toRingHom := lin_map_2, commutes' := hcomm }, fun _ => rfl⟩
  have hW : ∀ i, W i ∈ A := fun i => by rw [← show (rr (algebraMap _ Lp (X i)) : Ω) = W i by rw [h_next_component]; simp [eval_witt_poly]]; exact (rr _).2
  refine ⟨A, φ, hW, fun i => ?_, fun a ha => ?_, fun a => ?_⟩
  · have e : (⟨W i, hW i⟩ : A) = rr (algebraMap _ Lp (X i)) := Subtype.ext (by rw [h_next_component]; simp [eval_witt_poly])
    rw [hφ, e, lift_eq_eval_mono]
    simp [evaluate_bounded_monomials]
  · obtain ⟨y, rfl⟩ := h_r_le_r_prime a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [hφ, card_le_k] at ha
    have ht : t ∈ P.primeCompl := fun ht =>
      ha ((rank_subset_le t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  · obtain ⟨y, rfl⟩ := h_r_le_r_prime a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    refine ⟨t, s, s.2 ∘ fun h => RingHom.mem_ker.2 h, ?_, ?_⟩
    · have h := (h_2l_le_w t s (lift_p_exists (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm
    · rw [hφ, card_le_k]
      have h := (rank_subset_le t s (lx (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm

theorem nonvanishing_under_size_bound [CharZero E] {e : ℕ} {T : Finset ι} {W : ι → Ω} {x : ι → E} (h : not_algebraically_independent_wrt_bound e W T x)
    (hind : AlgebraicIndependent E fun t : T => W t) {A : Subalgebra E Ω} (φ : A →ₐ[E] E)
    (hloc : ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
      φ a * aeval x s = aeval x t) (a : A) (hsize : bounded_dependence_with_constant e (fun t : T => W t) (a : Ω)) (h0 : (a : Ω) ≠ 0) :
    φ a ≠ 0 := by
  obtain ⟨t, s, hs, hW, hx⟩ := hloc a
  have ht := h.aeval_nonvanishing hind t s hs hW hsize h0
  intro hφ
  rw [hφ, zero_mul] at hx
  exact ht hx.symm

theorem symplectic_basis_extend [IsAlgClosed E] {ν : Type} (A : Subalgebra E Ω) (φ : A →ₐ[E] E)
    (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (η : ν → Ω) (R : ν → Polynomial A)
    (hR : ∀ l, (R l).eval₂ (algebraMap A Ω) (η l) = 0) (hlead : ∀ l, φ (R l).leadingCoeff ≠ 0) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'),
      ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  classical
  have hint : ∀ l, IsIntegral A (η l) := by
    intro l
    obtain ⟨u, hu⟩ := hunit _ (hlead l)
    refine ⟨Polynomial.C (↑u⁻¹ : A) * R l,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, hR l, mul_zero]
  let S' : Subalgebra A Ω := Algebra.adjoin A (Set.range η)
  have hS' : ∀ y : S', IsIntegral A (y : Ω) := fun y =>
    (mem_integralClosure_iff A Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff A Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := valuation_height_bounds_3.derivation_height_main.def_main_prop_3.cast_succ_2 (R := A) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) φ.toRingHom
    (by simp)
  let A' : Subalgebra E Ω := S'.restrictScalars E
  have hA : A ≤ A' := fun a ha => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem ⟨a, ha⟩)
  let f : A' →+* S' := RingHom.codRestrict (A'.val : A' →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ a : A, f ⟨a, hA a.2⟩ = algebraMap A S' a := fun a => Subtype.ext rfl
  have analytic_at_zero : ∀ a : A, ψ (algebraMap A S' a) = φ a := fun a => RingHom.congr_fun hψ a
  let φ' : A' →ₐ[E] E :=
    { toRingHom := ψ.comp f
      commutes' := fun e => by
        have h : f (algebraMap E A' e) = algebraMap A S' (algebraMap E A e) := Subtype.ext rfl
        change ψ (f _) = e
        rw [h, analytic_at_zero, φ.commutes]
        rfl }
  refine ⟨A', hA, φ', fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩), fun a => ?_⟩
  change ψ (f _) = φ a
  rw [bilinear_form_add_left_pointwise_product_bilinear_shift, analytic_at_zero]

end valuation_height_bounds_3.derivation_height_main.schuel_schanuel_height_transfer
