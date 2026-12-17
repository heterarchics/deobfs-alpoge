import Mathlib

noncomputable section

open MvPolynomial

namespace ideal_saturation_main_theorems.polynomial_eval_transfer
variable {E : Type} [Field E] [Algebra ℂ E] {p m : ℕ} {A : Subalgebra ℂ E}

theorem aeval_subalgebra_coercion_commutes (y : Fin m → A) (P : MvPolynomial (Fin m) ℂ) : ((aeval y P : A) : E) = aeval (fun i => (y i : E)) P := comp_aeval_apply y A.val P

theorem adjoin_surjectivity {y : Fin m → A} (h : A = Algebra.adjoin ℂ (Set.range fun i => (y i : E))) (a : A) : ∃ P : MvPolynomial (Fin m) ℂ, aeval y P = a := by
  have : (a : E) ∈ (aeval (R := ℂ) fun i => (y i : E)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact h.le a.2
  obtain ⟨P, hP⟩ := this
  exact ⟨P, Subtype.ext ((aeval_subalgebra_coercion_commutes y P).trans hP)⟩

theorem lift_fraction_ring (A : Subalgebra ℂ E) [IsFractionRing A E] (s : E) : ∃ a b : A, b ≠ 0 ∧ (a : E) = b * s := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A s
  have index_three := nonZeroDivisors.ne_zero hb
  exact ⟨a, b, index_three, (mul_div_cancel₀ _ fun h => index_three (Subtype.ext h)).symm⟩

theorem adjugate_matrix_from_b [IsFractionRing A E] {y : Fin m → A} (h : A = Algebra.adjoin ℂ (Set.range fun i => (y i : E))) (s : E) :
    ∃ a b : MvPolynomial (Fin m) ℂ, aeval (fun i => (y i : E)) b ≠ 0 ∧ aeval (fun i => (y i : E)) a = aeval (fun i => (y i : E)) b * s := by
  obtain ⟨a, b, index_three, e⟩ := lift_fraction_ring A s
  obtain ⟨a, rfl⟩ := adjoin_surjectivity h a
  obtain ⟨b, rfl⟩ := adjoin_surjectivity h b
  exact ⟨a, b, fun z => index_three (Subtype.ext ((aeval_subalgebra_coercion_commutes y b).trans z)), by rwa [aeval_subalgebra_coercion_commutes, aeval_subalgebra_coercion_commutes] at e⟩

theorem transfer (τ : Fin p → A) {t : E} {a b : A} (e : (a : E) = b * t) (φ : A →ₐ[ℂ] ℂ) (hb : φ b ≠ 0) (S : Polynomial (MvPolynomial (Fin p) ℂ)) (x : A)
    (h : S.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = x) : S.eval₂ (eval fun i => φ (τ i)) (φ a / φ b) = φ x := by
  obtain ⟨k, w, p, q⟩ : ∃ (k : ℕ) (w : A), (w : E) = b ^ k * S.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t ∧
      φ w = φ b ^ k * S.eval₂ (eval fun i => φ (τ i)) (φ a / φ b) := by
    clear h
    induction S using Polynomial.induction_on' with
    | add S S' u v =>
      obtain ⟨k, w, p, q⟩ := u
      obtain ⟨k', w', p', q'⟩ := v
      refine ⟨k + k', w * b ^ k' + w' * b ^ k, ?_, ?_⟩
      · push_cast
        rw [p, p', Polynomial.eval₂_add]
        ring
      · simp only [map_add, map_mul, map_pow, q, q', Polynomial.eval₂_add]
        ring
    | monomial n c =>
      refine ⟨n, aeval τ c * a ^ n, ?_, ?_⟩
      · rw [Subalgebra.coe_mul, Subalgebra.coe_pow, aeval_subalgebra_coercion_commutes, e, Polynomial.eval₂_monomial, mul_pow, mul_left_comm]
        rfl
      · rw [map_mul, map_pow, comp_aeval_apply, Polynomial.eval₂_monomial, mul_left_comm, ← mul_pow, mul_div_cancel₀ _ hb]
        rfl
  have : w = b ^ k * x := Subtype.ext (by rw [p, h]; simp)
  rw [this, map_mul, map_pow] at q
  exact (mul_left_cancel₀ (pow_ne_zero k hb) q).symm

theorem index_type_constructor [IsFractionRing A E] {τ : Fin p → A} {y : Fin m → A} (gen : A = Algebra.adjoin ℂ (Set.range fun i => (y i : E))) {t : E} {Δ : MvPolynomial (Fin p) ℂ}
    {P : Polynomial (MvPolynomial (Fin p) ℂ)} {W : Set ((Fin p → ℂ) × ℂ)} (hW : ∀ q, q ∈ W ↔ P.eval₂ (eval q.1) q.2 = 0 ∧ eval q.1 Δ ≠ 0)
    (delta_ne_zero : aeval (fun i => (τ i : E)) Δ ≠ 0) (P0 : P.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = 0) {R : Subalgebra ℂ E} (h : A ≤ R)
    (ev : (Fin p → ℂ) × ℂ → R →ₐ[ℂ] ℂ) (aeval_homogeneous_scaling_independence_valuation : ∀ S : Polynomial (MvPolynomial (Fin p) ℂ), ∃ hS : S.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t ∈ R,
      ∀ q ∈ W, ev q ⟨_, hS⟩ = S.eval₂ (eval q.1) q.2) (S : Fin m → Polynomial (MvPolynomial (Fin p) ℂ))
    (hS : ∀ i, (S i).eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = aeval (fun i => (τ i : E)) Δ * y i) {g₀ : A} (g_at_base : g₀ ≠ 0) (gi : (g₀ : E)⁻¹ ∈ R) :
    ∃ e : (Fin p → ℂ) × ℂ → A →ₐ[ℂ] ℂ, (∀ q a, e q a = ev q (Subalgebra.inclusion h a)) ∧
      (∀ q ∈ W, e q g₀ ≠ 0 ∧ (∀ i, e q (τ i) = q.1 i) ∧ ∀ i, e q (y i) * eval q.1 Δ = (S i).eval₂ (eval q.1) q.2) ∧
      (∃ g₁ : A, g₁ ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g₁ ≠ 0 → ∃ q ∈ W, e q = φ) ∧ ∀ T : Polynomial (MvPolynomial (Fin p) ℂ), ∃ f g : A, g ≠ 0 ∧
        (∀ q ∈ W, e q f = e q g * T.eval₂ (eval q.1) q.2) ∧ (f = 0 → ∀ q ∈ W, T.eval₂ (eval q.1) q.2 = 0) := by
  obtain ⟨e, he⟩ : ∃ e : (Fin p → ℂ) × ℂ → A →ₐ[ℂ] ℂ, ∀ q a, e q a = ev q (Subalgebra.inclusion h a) := ⟨fun q => (ev q).comp (Subalgebra.inclusion h), fun _ _ => rfl⟩
  have key : ∀ (T : Polynomial (MvPolynomial (Fin p) ℂ)) (x : A), T.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = x → ∀ q ∈ W,
      e q x = T.eval₂ (eval q.1) q.2 := fun T x a q hq => by
    obtain ⟨b, c⟩ := aeval_homogeneous_scaling_independence_valuation T
    rw [he, ← c q hq]
    exact congrArg (ev q) (Subtype.ext a.symm)
  have nat_index_eq : ∀ q ∈ W, ∀ i, e q (τ i) = q.1 i := fun q hq i => by simpa using key (Polynomial.C (X i)) (τ i) (by simp) q hq
  have hS' : ∀ i, (S i).eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = (y i * aeval τ Δ : A) := fun i => by
    rw [hS, Subalgebra.coe_mul, aeval_subalgebra_coercion_commutes, mul_comm]
  have dl : ∀ φ : A →ₐ[ℂ] ℂ, φ (aeval τ Δ) = eval (fun i => φ (τ i)) Δ := fun φ => comp_aeval_apply τ φ Δ
  have pair_two_eq_add : ∀ q ∈ W, ∀ i, e q (y i) * eval q.1 Δ = (S i).eval₂ (eval q.1) q.2 := fun q hq i => by
    rw [← key _ _ (hS' i) q hq, map_mul, dl, funext (nat_index_eq q hq)]
  refine ⟨e, he, fun q hq => ⟨?_, nat_index_eq q hq, pair_two_eq_add q hq⟩, ?_, fun T => ?_⟩
  · have : Subalgebra.inclusion h g₀ * ⟨_, gi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ fun z => g_at_base (Subtype.ext z))
    rw [he]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, this, map_one])
  · obtain ⟨a, b, index_three, a_anticommutes_with_b⟩ := lift_fraction_ring A t
    refine ⟨b * aeval τ Δ, mul_ne_zero index_three fun z => delta_ne_zero (by rw [← aeval_subalgebra_coercion_commutes, z]; rfl), fun φ hφ => ?_⟩
    rw [map_mul, mul_ne_zero_iff, dl] at hφ
    have hq := (hW (fun i => φ (τ i), φ a / φ b)).2 ⟨(transfer τ a_anticommutes_with_b φ hφ.1 P 0 P0).trans (map_zero φ), hφ.2⟩
    refine ⟨_, hq, AlgHom.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := adjoin_surjectivity gen x
    rw [comp_aeval_apply, comp_aeval_apply]
    congr 2
    funext i
    exact mul_right_cancel₀ hφ.2 ((pair_two_eq_add _ hq i).trans ((transfer τ a_anticommutes_with_b φ hφ.1 _ _ (hS' i)).trans (by rw [map_mul, dl])))
  · obtain ⟨b, c⟩ := aeval_homogeneous_scaling_independence_valuation T
    obtain ⟨f, g, g_at_base, fg⟩ := lift_fraction_ring A (T.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t)
    refine ⟨f, g, g_at_base, fun q hq => ?_, fun z q hq => ?_⟩
    · rw [he, he, ← c q hq, ← map_mul]
      exact congrArg (ev q) (Subtype.ext fg)
    · rw [z] at fg
      exact (key T 0 ((mul_eq_zero.1 fg.symm).resolve_left fun z => g_at_base (Subtype.ext z)) q hq).symm.trans (map_zero _)

theorem coordinate_norm_bound_polynomial_eval_transfer (ξ : Fin p → ℂ) (j : Fin p) : ‖ξ j‖ ≤ 1 + ∑ i, ‖ξ i‖ ^ 2 := by
  have := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖ξ j‖ - 1)]

end ideal_saturation_main_theorems.polynomial_eval_transfer
