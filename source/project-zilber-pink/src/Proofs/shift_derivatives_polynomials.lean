import Mathlib
import Proofs.integral_closure_analytic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open MvPolynomial

section section_x_2
variable {σ : Type} [DecidableEq σ]

def shift_algebra_hom_analytic_functions_and_graded_rings (a : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun i => X i + C (a i)

theorem shift_inverse_analytic_functions_and_graded_rings (a : σ → ℂ) (p : MvPolynomial σ ℂ) : shift_algebra_hom_analytic_functions_and_graded_rings (-a) (shift_algebra_hom_analytic_functions_and_graded_rings a p) = p := by
  have h : (shift_algebra_hom_analytic_functions_and_graded_rings (-a)).comp (shift_algebra_hom_analytic_functions_and_graded_rings a) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, shift_algebra_hom_analytic_functions_and_graded_rings, aeval_X, map_add, aeval_C, algebraMap_eq, Pi.neg_apply,
      map_neg, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun h p

theorem shift_preserves_ideal_power_membership (a b : σ → ℂ) (m : ℕ) (p : MvPolynomial σ ℂ)
    (hp : p ∈ Ideal.span (Set.range fun i => X i - C (a i)) ^ m) :
    shift_algebra_hom_analytic_functions_and_graded_rings b p ∈ Ideal.span (Set.range fun i => X i + C (b i) - C (a i)) ^ m := by
  have h1 := Ideal.mem_map_of_mem (shift_algebra_hom_analytic_functions_and_graded_rings b) hp
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at h1
  convert h1 using 4
  funext i
  simp [shift_algebra_hom_analytic_functions_and_graded_rings]

theorem eval_kernel_is_linear_ideal (a : σ → ℂ) :
    RingHom.ker (eval a : MvPolynomial σ ℂ →+* ℂ) = Ideal.span (Set.range fun i => X i - C (a i)) := by
  apply le_antisymm
  · intro p hp
    have key : ∀ p : MvPolynomial σ ℂ, p - C (eval a p) ∈ Ideal.span (Set.range fun i => X i - C (a i)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        have : p + q - C (eval a (p + q)) = (p - C (eval a p)) + (q - C (eval a q)) := by
          rw [map_add, map_add]; ring
        rw [this]
        exact add_mem hp hq
      | mul_X p i hp =>
        have : p * X i - C (eval a (p * X i)) = (p - C (eval a p)) * X i + C (eval a p) * (X i - C (a i)) := by
          rw [map_mul, eval_X, map_mul]; ring
        rw [this]
        exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    have h0 : eval a p = 0 := hp
    simpa [h0] using key p
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]

def iterated_partial_derivatives (l : List σ) (P : MvPolynomial σ ℂ) : MvPolynomial σ ℂ := l.foldr (fun i Q => pderiv i Q) P

theorem iterated_deriv_cons_decompose (i : σ) (l : List σ) (P : MvPolynomial σ ℂ) :
    iterated_partial_derivatives (i :: l) P = pderiv i (iterated_partial_derivatives l P) := rfl

theorem iterated_deriv_coeff_lower_bound (Q : MvPolynomial σ ℂ) : ∀ (l : List σ) (ν : σ →₀ ℕ), ∃ n : ℕ, n ≠ 0 ∧
    (iterated_partial_derivatives l Q).coeff ν = n * Q.coeff (ν + Multiset.toFinsupp (l : Multiset σ)) := by
  intro l
  induction l with
  | nil => intro ν; exact ⟨1, one_ne_zero, by simp [iterated_partial_derivatives]⟩
  | cons i l ih =>
    intro ν
    obtain ⟨n, hn, h⟩ := ih (ν + Finsupp.single i 1)
    refine ⟨n * (ν i + 1), by positivity, ?_⟩
    rw [iterated_deriv_cons_decompose, coeff_pderiv, h]
    have e : ν + Finsupp.single i 1 + Multiset.toFinsupp (l : Multiset σ) =
        ν + Multiset.toFinsupp ((i :: l : List σ) : Multiset σ) := by
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_assoc]
    rw [e]
    push_cast
    ring

theorem shift_commutes_with_derivatives (a : σ → ℂ) (P : MvPolynomial σ ℂ) (l : List σ) :
    iterated_partial_derivatives l (shift_algebra_hom_analytic_functions_and_graded_rings a P) = shift_algebra_hom_analytic_functions_and_graded_rings a (iterated_partial_derivatives l P) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [iterated_deriv_cons_decompose, iterated_deriv_cons_decompose, ih]
    generalize iterated_partial_derivatives l P = Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [shift_algebra_hom_analytic_functions_and_graded_rings]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      have e1 : ∀ p' : MvPolynomial σ ℂ, shift_algebra_hom_analytic_functions_and_graded_rings a (p' * X j) = shift_algebra_hom_analytic_functions_and_graded_rings a p' * (X j + C (a j)) := by
        intro p'; simp [shift_algebra_hom_analytic_functions_and_graded_rings]
      rw [e1, pderiv_mul, hp, pderiv_mul]
      by_cases hij : j = i
      · subst hij
        simp only [pderiv_X_self, pderiv_C, add_zero, mul_one, map_add, e1]
      · simp only [pderiv_X_of_ne hij, pderiv_C, add_zero, mul_zero, map_add, e1, map_zero]

theorem eval_zero_of_shift_equals_eval (a : σ → ℂ) (Q : MvPolynomial σ ℂ) : eval 0 (shift_algebra_hom_analytic_functions_and_graded_rings a Q) = eval a Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [shift_algebra_hom_analytic_functions_and_graded_rings]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp [shift_algebra_hom_analytic_functions_and_graded_rings]

theorem vanishing_derivatives_implies_ideal_power (P : MvPolynomial σ ℂ) (a : σ → ℂ) (k : ℕ)
    (h : ∀ l : List σ, l.length < k → eval a (iterated_partial_derivatives l P) = 0) : P ∈ RingHom.ker (eval a) ^ k := by
  have hQ : shift_algebra_hom_analytic_functions_and_graded_rings a P ∈ idealOfVars σ ℂ ^ k := by
    rw [mem_pow_idealOfVars_iff']
    intro μ hμ
    let l : List σ := (Finsupp.toMultiset μ).toList
    have hl : Multiset.toFinsupp (l : Multiset σ) = μ := by simp [l]
    have hlen : l.length = μ.degree := by
      simp only [l, Multiset.length_toList, Finsupp.card_toMultiset]
      rw [Finsupp.degree_apply]; rfl
    obtain ⟨n, hn, hc⟩ := iterated_deriv_coeff_lower_bound (shift_algebra_hom_analytic_functions_and_graded_rings a P) l 0
    rw [zero_add, hl] at hc
    have h0 : (iterated_partial_derivatives l (shift_algebra_hom_analytic_functions_and_graded_rings a P)).coeff 0 = 0 := by
      rw [← constantCoeff_eq, ← eval_zero, shift_commutes_with_derivatives, eval_zero_of_shift_equals_eval]
      exact h l (by omega)
    rw [hc] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hn)
  have e0 : (Set.range fun i => (X i - C ((0 : σ → ℂ) i) : MvPolynomial σ ℂ)) = Set.range X := by simp
  have h4 := shift_preserves_ideal_power_membership (0 : σ → ℂ) (-a) k _ (by rw [e0]; exact hQ)
  rw [shift_inverse_analytic_functions_and_graded_rings] at h4
  have e1 : (Set.range fun i => (X i + C ((-a) i) - C ((0 : σ → ℂ) i) : MvPolynomial σ ℂ)) =
      Set.range fun i => X i - C (a i) := by
    congr 1
    funext i
    simp [sub_eq_add_neg]
  rw [e1] at h4
  rw [eval_kernel_is_linear_ideal]
  exact h4

end section_x_2

section section_name_114
variable {σ : Type} [DecidableEq σ]

def discriminant_like_recursive (𝔇 : MvPolynomial σ ℂ) : List σ → MvPolynomial σ ℂ → MvPolynomial σ ℂ
  | [], P => P
  | i :: l, P => 𝔇 * pderiv i (discriminant_like_recursive 𝔇 l P) - (l.length : MvPolynomial σ ℂ) * pderiv i 𝔇 * discriminant_like_recursive 𝔇 l P

def derivative_ideal_of_order (P : MvPolynomial σ ℂ) (n : ℕ) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span {Q | ∃ l : List σ, l.length < n ∧ Q = iterated_partial_derivatives l P}

theorem derivative_ideal_monotone (P : MvPolynomial σ ℂ) (n : ℕ) : derivative_ideal_of_order P n ≤ derivative_ideal_of_order P (n + 1) :=
  Ideal.span_mono fun _ ⟨l, hl, hQ⟩ => ⟨l, by omega, hQ⟩

theorem iterated_deriv_in_derivative_ideal (P : MvPolynomial σ ℂ) (l : List σ) : iterated_partial_derivatives l P ∈ derivative_ideal_of_order P (l.length + 1) :=
  Ideal.subset_span ⟨l, by omega, rfl⟩

theorem derivative_ideal_closed_under_pderiv (P : MvPolynomial σ ℂ) (n : ℕ) (i : σ) :
    ∀ Q ∈ derivative_ideal_of_order P n, pderiv i Q ∈ derivative_ideal_of_order P (n + 1) := by
  intro Q hQ
  induction hQ using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨l, hl, rfl⟩ := hQ
    exact Ideal.subset_span ⟨i :: l, by simp; omega, rfl⟩
  | zero => simp
  | add Q Q' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c Q hQ h =>
    rw [smul_eq_mul, pderiv_mul]
    exact add_mem (Ideal.mul_mem_left _ _ (derivative_ideal_monotone P n hQ)) (Ideal.mul_mem_left _ _ h)

theorem recursive_minus_power_times_deriv_in_ideal (𝔇 P : MvPolynomial σ ℂ) : ∀ l : List σ,
    discriminant_like_recursive 𝔇 l P - 𝔇 ^ l.length * iterated_partial_derivatives l P ∈ derivative_ideal_of_order P l.length := by
  intro l
  induction l with
  | nil => simp [discriminant_like_recursive, iterated_partial_derivatives]
  | cons i l ih =>
    obtain ⟨n, hn⟩ : ∃ n, n = l.length := ⟨_, rfl⟩
    rw [← hn] at ih
    obtain ⟨E, hE⟩ : ∃ E, E = discriminant_like_recursive 𝔇 l P - 𝔇 ^ n * iterated_partial_derivatives l P := ⟨_, rfl⟩
    rw [← hE] at ih
    have key : discriminant_like_recursive 𝔇 (i :: l) P - 𝔇 ^ (i :: l).length * iterated_partial_derivatives (i :: l) P =
        𝔇 * pderiv i E + ((n : MvPolynomial σ ℂ) * 𝔇 ^ (n - 1) * pderiv i 𝔇 * 𝔇) * iterated_partial_derivatives l P
          - (n : MvPolynomial σ ℂ) * pderiv i 𝔇 * discriminant_like_recursive 𝔇 l P := by
      rw [hE]
      simp only [discriminant_like_recursive, List.length_cons, iterated_deriv_cons_decompose, ← hn, map_sub, pderiv_mul, pderiv_pow]
      ring
    rw [key, List.length_cons, ← hn]
    have he_exists : E ∈ derivative_ideal_of_order P (n + 1) := derivative_ideal_monotone P n ih
    have hdl : iterated_partial_derivatives l P ∈ derivative_ideal_of_order P (n + 1) := hn ▸ iterated_deriv_in_derivative_ideal P l
    have h_witness_exists_2 : discriminant_like_recursive 𝔇 l P ∈ derivative_ideal_of_order P (n + 1) := by
      have : discriminant_like_recursive 𝔇 l P = E + 𝔇 ^ n * iterated_partial_derivatives l P := by rw [hE]; ring
      rw [this]
      exact add_mem he_exists (Ideal.mul_mem_left _ _ hdl)
    exact sub_mem (add_mem (Ideal.mul_mem_left _ _ (derivative_ideal_closed_under_pderiv P n i E ih))
      (Ideal.mul_mem_left _ _ hdl)) (Ideal.mul_mem_left _ _ h_witness_exists_2)

theorem vanishing_recursive_implies_vanishing_derivatives (𝔇 P : MvPolynomial σ ℂ) (a : σ → ℂ) (hD : eval a 𝔇 ≠ 0) (k : ℕ)
    (h : ∀ l : List σ, l.length < k → eval a (discriminant_like_recursive 𝔇 l P) = 0) :
    ∀ l : List σ, l.length < k → eval a (iterated_partial_derivatives l P) = 0 := by
  suffices H : ∀ n, ∀ l : List σ, l.length = n → n < k → eval a (iterated_partial_derivatives l P) = 0 from
    fun l hl => H _ l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hk
    have left_kernel_of_one_minus_eps : derivative_ideal_of_order P n ≤ RingHom.ker (eval a) := by
      rw [derivative_ideal_of_order, Ideal.span_le]
      rintro Q ⟨l', hl', rfl⟩
      exact ih _ hl' l' rfl (by omega)
    have h0 := recursive_minus_power_times_deriv_in_ideal 𝔇 P l
    rw [hl] at h0
    have h1 : eval a (discriminant_like_recursive 𝔇 l P - 𝔇 ^ n * iterated_partial_derivatives l P) = 0 := left_kernel_of_one_minus_eps h0
    rw [map_sub, map_mul, map_pow, h l (by omega), zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hD)

theorem derivation_of_aeval_via_discriminant {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (𝔇 : MvPolynomial σ ℂ)
    (δ : Derivation ℂ R R) (i : σ) (h1 : δ (x i) = aeval x 𝔇) (h2 : ∀ l ≠ i, δ (x l) = 0)
    (Q : MvPolynomial σ ℂ) : δ (aeval x Q) = aeval x (𝔇 * pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_mul]
    by_cases hij : j = i
    · subst hij
      rw [h1, pderiv_X_self]
      simp only [map_mul, map_add, smul_eq_mul, aeval_X, map_one]
      ring
    · rw [h2 j hij, pderiv_X_of_ne hij]
      simp only [map_mul, map_add, smul_eq_mul, aeval_X, map_zero, mul_zero, add_zero]
      ring

theorem derivation_polynomial_commute {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (δ : σ → Derivation ℂ R R)
    (𝔇 : MvPolynomial σ ℂ) (homogeneous_poly_deriv_at_zero : ∀ i, δ i (x i) = aeval x 𝔇 ∧ ∀ l ≠ i, δ i (x l) = 0)
    (P : MvPolynomial σ ℂ) : ∀ l : List σ, def_root_group_frobenius x δ 𝔇 l (aeval x P) = aeval x (discriminant_like_recursive 𝔇 l P) := by
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e : def_root_group_frobenius x δ 𝔇 (i :: l) (aeval x P) = δ i (def_root_group_frobenius x δ 𝔇 l (aeval x P)) -
        ((l.length : R) * aeval x (pderiv i 𝔇)) * def_root_group_frobenius x δ 𝔇 l (aeval x P) := rfl
    rw [e, ih, derivation_of_aeval_via_discriminant x 𝔇 (δ i) i (homogeneous_poly_deriv_at_zero i).1 (homogeneous_poly_deriv_at_zero i).2]
    simp only [discriminant_like_recursive, map_sub, map_mul, map_natCast]

end section_name_114

section section_label
variable {σ R : Type} [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) (x : σ → R)

theorem power_in_graded_component_analytic_functions_and_graded_rings_3 (hV1 : 1 ∈ V 0) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    {k : ℕ} {F : R} (hF : F ∈ V k) : ∀ n, F ^ n ∈ V (k * n) := by
  intro n
  induction n with
  | zero => simpa using hV1
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact hmul _ _ _ ih _ hF

theorem product_in_graded_component (hV1 : 1 ∈ V 0) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    (hx : ∀ i, x i ∈ V 1) (μ : σ → ℕ) (s : Finset σ) : ∏ i ∈ s, x i ^ μ i ∈ V (∑ i ∈ s, μ i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using hV1
  · intro j s hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := power_in_graded_component_analytic_functions_and_graded_rings_3 V hV1 hmul (hx j) (μ j)
    rw [one_mul] at this
    exact hmul _ _ _ this _ ih

theorem homogeneous_poly_eval_in_graded (hV1 : 1 ∈ V 0) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    (hx : ∀ i, x i ∈ V 1) {P : MvPolynomial σ ℂ} {D : ℕ} (hP : P.IsHomogeneous D) : aeval x P ∈ V D := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have total_coeff_degree : μ.degree = D := by
    by_contra h
    exact (mem_support_iff.1 hμ) (hP.coeff_eq_zero h)
  rw [← total_coeff_degree, Finsupp.degree_apply]
  exact product_in_graded_component V x hV1 hmul hx μ μ.support

theorem alg_hom_commutes_with_eval_analytic_functions_and_graded_rings (ev : R →ₐ[ℂ] ℂ) (Q : MvPolynomial σ ℂ) : ev (aeval x Q) = eval (fun i => ev (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem shifted_sum_reindex {M : Type} [AddCommMonoid M] (f : ℕ → M) (c : ℕ) : ∀ B, c ≤ B →
    ∑ D ∈ Finset.range B, (if c ≤ D then f (D - c) else 0) = ∑ D ∈ Finset.range (B - c), f D := by
  intro B
  induction B with
  | zero => intro h; simp [Nat.le_zero.1 h]
  | succ B ih =>
    intro h
    rcases Nat.lt_or_ge B c with hB | hB
    · have hc : c = B + 1 := by omega
      subst hc
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_eq_zero fun D hD => by
        simp only [Finset.mem_range] at hD
        simp [show ¬ (B + 1 ≤ D) by omega]
    · rw [Finset.sum_range_succ, ih hB, if_pos hB, show B + 1 - c = (B - c) + 1 by omega, Finset.sum_range_succ]

theorem homogeneous_components_decompose (p : MvPolynomial σ ℂ) (L : ℕ) (h : p.totalDegree < L) :
    ∑ D ∈ Finset.range L, homogeneousComponent D p = p := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show p.totalDegree + 1 ≤ L by omega))
    (fun D _ hD => homogeneousComponent_eq_zero D p (by simp only [Finset.mem_range] at hD; omega))]
  exact sum_homogeneousComponent _

theorem existence_homogeneous_divisibility [Fintype σ] [IsDomain R] (hxi : Function.Injective (aeval x : MvPolynomial σ ℂ →ₐ[ℂ] R))
    (hV1 : 1 ∈ V 0) (hx : ∀ i, x i ∈ V 1) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    (hind : ∀ (s : Finset ℕ) (v : ℕ → R), (∀ k, v k ∈ V k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0)
    (ν k : ℕ) (F : R) (hF : F ∈ V k) (hF0 : F ≠ 0)
    (hint : ∃ p : Polynomial (MvPolynomial σ ℂ), p.Monic ∧ p.eval₂ (aeval x).toRingHom F = 0)
    (h_intro_var_66 : ∀ f : Fin (ν + 1) → R, ∃ P : Fin (ν + 1) → MvPolynomial σ ℂ, P ≠ 0 ∧ ∑ i, aeval x (P i) * f i = 0) :
    ∃ n, n ≤ ν ∧ ∃ N : MvPolynomial σ ℂ, N ≠ 0 ∧ N.IsHomogeneous (k * n) ∧ ∃ s : R, aeval x N = F * s := by
  classical
  letI : Algebra (MvPolynomial σ ℂ) R := (aeval x).toRingHom.toAlgebra
  have halg : ∀ q, algebraMap (MvPolynomial σ ℂ) R q = aeval x q := fun q => rfl
  have hint' : IsIntegral (MvPolynomial σ ℂ) F := hint
  have : Module.IsTorsionFree (MvPolynomial σ ℂ) R := Module.isTorsionFree_iff_algebraMap_injective.2 hxi
  obtain ⟨μ, h_mu_def_2⟩ : ∃ μ, μ = minpoly (MvPolynomial σ ℂ) F := ⟨_, rfl⟩
  have h_nat_degree_bound_3 : μ.Monic := h_mu_def_2 ▸ minpoly.monic hint'
  have mu_nonzero : Polynomial.aeval F μ = 0 := h_mu_def_2 ▸ minpoly.aeval _ _
  obtain ⟨n, hn⟩ : ∃ n, n = μ.natDegree := ⟨_, rfl⟩
  obtain ⟨P, hP0, laurent_bound⟩ := h_intro_var_66 (fun i => F ^ (i : ℕ))
  let g : Polynomial (MvPolynomial σ ℂ) := ∑ i : Fin (ν + 1), Polynomial.monomial (i : ℕ) (P i)
  have alg_elem_in_bot_over_alg_closed : ∀ i : Fin (ν + 1), g.coeff i = P i := by
    intro i
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h)
    · simp
  have hg0 : g ≠ 0 := by
    intro h0
    apply hP0
    funext i
    rw [← alg_elem_in_bot_over_alg_closed i, h0, Polynomial.coeff_zero]
    rfl
  have h_nat_degree_le_p : g.natDegree ≤ ν := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  have squared_polynomial_bound : Polynomial.aeval F g = 0 := by
    simp only [g, map_sum, Polynomial.aeval_monomial, halg]
    exact laurent_bound
  have hdvd : μ ∣ g := h_mu_def_2 ▸ minpoly.isIntegrallyClosed_dvd hint' squared_polynomial_bound
  have h_support_prop : n ≤ ν := hn ▸ (Polynomial.natDegree_le_of_dvd hdvd hg0).trans h_nat_degree_le_p
  let a : ℕ → MvPolynomial σ ℂ := fun j => μ.coeff j
  let b : ℕ → MvPolynomial σ ℂ := fun j => homogeneousComponent (k * (n - j)) (a j)
  let μ' : Polynomial (MvPolynomial σ ℂ) := ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (b j)
  have h_mu_coeff : ∀ j, μ'.coeff j = if j ≤ n then b j else 0 := by
    intro j
    simp only [μ', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp [Nat.lt_succ_iff]
  obtain ⟨sq_matrix, m_eq_n_mul_two_t⟩ : ∃ sq_matrix, sq_matrix = ∑ j ∈ Finset.range (n + 1), (a j).totalDegree := ⟨_, rfl⟩
  have analytic_at_m : ∀ j ∈ Finset.range (n + 1), (a j).totalDegree ≤ sq_matrix := fun j hj =>
    m_eq_n_mul_two_t ▸ Finset.single_le_sum (f := fun j => (a j).totalDegree) (fun _ _ => Nat.zero_le _) hj
  obtain ⟨B, hB⟩ : ∃ B, B = sq_matrix + k * n + 1 := ⟨_, rfl⟩
  let w : ℕ → R := fun D => ∑ j ∈ Finset.range (n + 1),
    (if k * j ≤ D then aeval x (homogeneousComponent (D - k * j) (a j)) * F ^ j else 0)
  have hw : ∀ D, w D ∈ V D := by
    intro D
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with h
    · have h1 := homogeneous_poly_eval_in_graded V x hV1 hmul hx (homogeneousComponent_isHomogeneous (D - k * j) (a j))
      have h2 := hmul _ _ _ h1 _ (power_in_graded_component_analytic_functions_and_graded_rings_3 V hV1 hmul hF j)
      rwa [Nat.sub_add_cancel h] at h2
    · exact Submodule.zero_mem _
  have hsum : ∑ D ∈ Finset.range B, w D = Polynomial.aeval F μ := by
    simp only [w]
    rw [Finset.sum_comm]
    rw [Polynomial.aeval_eq_sum_range, ← hn]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hkj : k * j ≤ B := by
      have := Finset.mem_range.1 hj
      have : k * j ≤ k * n := Nat.mul_le_mul_left _ (by omega)
      rw [hB]; omega
    rw [shifted_sum_reindex (fun D => aeval x (homogeneousComponent D (a j)) * F ^ j) (k * j) B hkj]
    have main_result_q_submodule_and_formal_series : k * j ≤ k * n := Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [← Finset.sum_mul, ← map_sum, homogeneous_components_decompose (a j) _ (by have := analytic_at_m j hj; omega),
      Algebra.smul_def, halg]
  have h_w_kn_zero : w (k * n) = 0 :=
    hind (Finset.range B) w hw (hsum.trans mu_nonzero) (k * n) (Finset.mem_range.2 (by rw [hB]; omega))
  have h_mu_expr : Polynomial.aeval F μ' = 0 := by
    rw [← h_w_kn_zero]
    simp only [μ', w, map_sum, Polynomial.aeval_monomial, halg]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [if_pos (Nat.mul_le_mul_left _ hj'), ← Nat.mul_sub]
  have number_field_height_bound_main : b n = 1 := by
    simp only [b, a, Nat.sub_self, mul_zero, homogeneousComponent_zero]
    rw [hn, ← Polynomial.leadingCoeff, h_nat_degree_bound_3.leadingCoeff]
    simp
  have h_nat_degree_le_3 : μ'.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have monic_2 : μ'.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h_nat_degree_le_3 (by rw [h_mu_coeff, if_pos le_rfl, number_field_height_bound_main])
  have nat_degree_eq_n : μ'.natDegree = n := by
    apply le_antisymm h_nat_degree_le_3
    apply Polynomial.le_natDegree_of_ne_zero
    rw [h_mu_coeff, if_pos le_rfl, number_field_height_bound_main]
    exact one_ne_zero
  have hc0 : μ'.coeff 0 = b 0 := by rw [h_mu_coeff, if_pos (Nat.zero_le _)]
  refine ⟨n, h_support_prop, b 0, ?_, ?_, -(Polynomial.aeval F μ'.divX), ?_⟩
  · intro h0
    obtain ⟨q, hq⟩ : Polynomial.X ∣ μ' := Polynomial.X_dvd_iff.2 (by rw [hc0]; exact h0)
    have q_exists_2 : q.Monic := Polynomial.Monic.of_mul_monic_left Polynomial.monic_X (hq ▸ monic_2)
    have lie_basis_def : Polynomial.aeval F q = 0 := by
      have h1 := h_mu_expr
      rw [hq, map_mul, Polynomial.aeval_X] at h1
      exact (mul_eq_zero.1 h1).resolve_left hF0
    have exists_orthogonal_nilpotent_element := h_mu_def_2 ▸ minpoly.min (MvPolynomial σ ℂ) F q_exists_2 lie_basis_def
    have h_fourth_component : μ'.natDegree = q.natDegree + 1 := by rw [hq, Polynomial.natDegree_X_mul q_exists_2.ne_zero]
    have := Polynomial.natDegree_le_natDegree exists_orthogonal_nilpotent_element
    omega
  · show (homogeneousComponent (k * (n - 0)) (a 0)).IsHomogeneous (k * n)
    rw [Nat.sub_zero]
    exact homogeneousComponent_isHomogeneous _ _
  · have h := congrArg (Polynomial.aeval F) (Polynomial.X_mul_divX_add μ')
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, h_mu_expr, hc0, halg] at h
    rw [mul_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact h

end section_label

section section_ctx_16

theorem homogeneous_vanishing_main_implication : homogeneous_vanishing_implication := by
  intro h_intro_98 element_var e
  obtain ⟨c₀, hK⟩ := h_intro_98 e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d h_integrally_closed A ev O T ν k F hF hJt h_intro_var_66 hk hF0 hT
  classical
  obtain ⟨hai, -, h_bound_26, h_sum_eq_4⟩ := hK R V x δ 𝔇 d h_integrally_closed
  have hdom : IsDomain R := h_integrally_closed.dom.1
  obtain ⟨hV1, hx, hmul⟩ := h_integrally_closed.to_onnf_abbrev
  have hint : ∃ p : Polynomial (MvPolynomial (Fin (e + 1)) ℂ), p.Monic ∧ p.eval₂ (aeval x).toRingHom F = 0 := by
    obtain ⟨p, pm_intertwining, hp⟩ : (eval2_hom_from_subring x ⊤).IsIntegralElem F := h_integrally_closed.dom.2 F
    refine ⟨p.map (MvPolynomial.map (⊤ : Subring ℂ).subtype), pm_intertwining.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp using 2
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [eval2_hom_from_subring]
    · intro i
      simp [eval2_hom_from_subring]
  have hxi : Function.Injective (aeval x : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] R) := hai
  obtain ⟨n, h_support_prop, N, valuation_bound_submodule_2, h_nonneg_mul, s, h_family_bound⟩ := existence_homogeneous_divisibility V x hxi hV1 hx hmul h_integrally_closed.ind ν k F hF hF0 hint
    (fun f => h_intro_var_66 f (fun _ => Set.mem_univ _))
  have strong_approximation : aeval x N ∈ V (k * n) := homogeneous_poly_eval_in_graded V x hV1 hmul hx h_nonneg_mul
  have h_ideal_restrict_eq : aeval x 𝔇 ∈ V (d + 1) := homogeneous_poly_eval_in_graded V x hV1 hmul hx h_integrally_closed.indicator_vec.1
  have h_homogeneous_in_set : ∀ b ∈ T, ∀ t : ℂ, t ≠ 0 → N ∈ RingHom.ker (eval fun i => ev b t (x i)) ^ k := by
    intro b hb t ht
    have hD : eval (fun i => ev b t (x i)) 𝔇 ≠ 0 := by
      rw [← alg_hom_commutes_with_eval_analytic_functions_and_graded_rings x (ev b t), hJt.hom b t (d + 1) _ h_ideal_restrict_eq]
      exact mul_ne_zero (pow_ne_zero _ ht) (hT b hb).1
    apply vanishing_derivatives_implies_ideal_power
    apply vanishing_recursive_implies_vanishing_derivatives 𝔇 N _ hD k
    intro l hl
    rw [← alg_hom_commutes_with_eval_analytic_functions_and_graded_rings x (ev b t), ← derivation_polynomial_commute x δ 𝔇 (fun i => (h_integrally_closed.shift_deriv i).2) N l,
      hJt.hom b t _ _ (h_bound_26 (k * n) l _ strong_approximation)]
    have hO : aeval x N ∈ O b ((k - l.length - 1 + 1) + l.length) := by
      rw [show k - l.length - 1 + 1 + l.length = k by omega, h_family_bound]
      exact Ideal.mul_mem_right _ _ (hT b hb).2
    have h1 := (h_sum_eq_4 A ev O hJt b (k * n) (k - l.length - 1 + 1) (aeval x N) strong_approximation).1 l hO
    rw [((hJt.ord b).2 _ _ h1).2, mul_zero]
  obtain ⟨r, hr⟩ : ∃ r, r = (e + 1) * n := ⟨_, rfl⟩
  let special_mu_set : A × ℕ → Fin (e + 1) → ℂ := fun q i => ev q.1 ((q.2 : ℂ) + 1) (x i)
  let S : Finset (Fin (e + 1) → ℂ) := (T ×ˢ Finset.range (r + 1)).image special_mu_set
  have h_exists_n : N.totalDegree = k * n := h_nonneg_mul.totalDegree valuation_bound_submodule_2
  obtain ⟨Ψ, has_fderiv_at, h_topologically_gen, h_aux_poly⟩ := element_var (Fin (e + 1)) S N k r valuation_bound_submodule_2
    (by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨integral_valued_implies_bounded_denominator, -⟩ := Finset.mem_product.1 hq
      exact h_homogeneous_in_set q.1 integral_valued_implies_bounded_denominator _ (Nat.cast_add_one_ne_zero q.2))
    (by rw [Fintype.card_fin, h_exists_n, hr]; nlinarith)
  have hcomp : ∀ b ∈ T, ∀ j, ev b 1 (aeval x (homogeneousComponent j Ψ)) = 0 := by
    intro b hb
    let g : Polynomial ℂ := ∑ j ∈ Finset.range (r + 1),
      Polynomial.C (ev b 1 (aeval x (homogeneousComponent j Ψ))) * Polynomial.X ^ j
    have hg : g = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g
        (f := fun t : Fin (r + 1) => ((t : ℕ) : ℂ) + 1)
      · intro t t' h
        simp only [add_left_inj, Nat.cast_inj] at h
        exact Fin.ext h
      · intro t
        simp only [g, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have h1 : ∀ j, ev b 1 (aeval x (homogeneousComponent j Ψ)) * (((t : ℕ) : ℂ) + 1) ^ j =
            ev b (((t : ℕ) : ℂ) + 1) (aeval x (homogeneousComponent j Ψ)) := by
          intro j
          rw [hJt.hom b (((t : ℕ) : ℂ) + 1) j _ (homogeneous_poly_eval_in_graded V x hV1 hmul hx (homogeneousComponent_isHomogeneous j Ψ)),
            mul_comm]
        simp only [h1]
        rw [← map_sum, ← map_sum, homogeneous_components_decompose Ψ (r + 1) (by omega), alg_hom_commutes_with_eval_analytic_functions_and_graded_rings x]
        exact h_aux_poly _ (Finset.mem_image.2 ⟨(b, t), Finset.mem_product.2 ⟨hb, Finset.mem_range.2 t.2⟩, rfl⟩)
      · rw [Fintype.card_fin]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)) (Nat.lt_succ_self r)
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    intro j
    by_cases hj : j ≤ r
    · have := congrArg (fun p => Polynomial.coeff p j) hg
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
      simpa [Finset.sum_ite_eq, Nat.lt_succ_iff.2 hj] using this
    · rw [homogeneousComponent_eq_zero j Ψ (by omega), map_zero, map_zero]
  obtain ⟨j, hj⟩ : ∃ j, homogeneousComponent j Ψ ≠ 0 := by
    by_contra h
    push Not at h
    apply has_fderiv_at
    rw [← sum_homogeneousComponent Ψ]
    exact Finset.sum_eq_zero fun j _ => h j
  have iterated_ratio_eq_g : j ≤ r := by
    by_contra h
    exact hj (homogeneousComponent_eq_zero j Ψ (by omega))
  refine ⟨j, ?_, homogeneousComponent j Ψ, hj, homogeneousComponent_isHomogeneous j Ψ, fun b hb => hcomp b hb j⟩
  rw [hr] at iterated_ratio_eq_g
  exact iterated_ratio_eq_g.trans (Nat.mul_le_mul_left _ h_support_prop)

end section_ctx_16

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
