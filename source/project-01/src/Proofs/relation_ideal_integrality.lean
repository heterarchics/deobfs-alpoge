module

public import Mathlib
public import Proofs.extended_vanishing_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

open MvPolynomial

private theorem rename_commutes_weighted_homogeneous_component {α β : Type} (e : α ≃ β) (w : β → ℕ)
    (m : ℕ) (G : MvPolynomial α ℚ) :
    rename e (weightedHomogeneousComponent (w ∘ e) m G) =
      weightedHomogeneousComponent w m (rename e G) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial d a =>
    have hw : Finsupp.weight w (d.mapDomain e) = Finsupp.weight (w ∘ e) d := by
      simp only [Finsupp.weight_apply]
      rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      rfl
    rw [rename_monomial, weightedHomogeneousComponent_of_mem
        (isWeightedHomogeneous_monomial _ _ _ rfl), weightedHomogeneousComponent_of_mem
        (isWeightedHomogeneous_monomial _ _ _ rfl), hw]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem ideal_membership_aeval_characterization {g : ℕ} {σ : Type} {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    {G : MvPolynomial σ ℚ} :
    G ∈ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F ↔ ∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (fun s => F s τ) G = 0 := by
  simp only [evaluation_kernel_ideal_extended_evaluation_vanishing_ideal, RingHom.mem_ker, funext_iff, Pi.zero_apply, Subtype.forall]
  refine forall₂_congr fun τ hτ => ?_
  suffices h : ∀ H : MvPolynomial σ ℚ,
      aeval (fun s (τ' : {τ // symmetric_positive_definite_complex_matrix τ}) => F s τ'.1) H ⟨τ, hτ⟩ = aeval (fun s => F s τ) H by
    rw [h]
  intro H
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

private theorem aeval_continuous_on {g : ℕ} {σ : Type} {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, ContinuousOn (F s) {τ | symmetric_positive_definite_complex_matrix τ}) (G : MvPolynomial σ ℚ) :
    ContinuousOn (fun τ => aeval (fun s => F s τ) G) {τ | symmetric_positive_definite_complex_matrix τ} := by
  induction G using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact continuousOn_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p s hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hF s)

section Fractions

variable {σ η : Type} [Fintype η] (P Q : η → MvPolynomial σ ℚ)

private abbrev rational_function_relation_ideal : Ideal (MvPolynomial (σ ⊕ η) ℚ) :=
  Ideal.span (Set.range fun y => X (Sum.inr y) * rename Sum.inl (Q y) - rename Sum.inl (P y))

private theorem denominator_clearing_in_relation_ideal (H : MvPolynomial (σ ⊕ η) ℚ) :
    ∃ (N : ℕ) (H₀ : MvPolynomial σ ℚ),
      rename Sum.inl (∏ y, Q y) ^ N * H - rename Sum.inl H₀ ∈ rational_function_relation_ideal P Q := by
  classical
  have hK : ∀ y, X (Sum.inr y) * rename Sum.inl (Q y) - rename Sum.inl (P y) ∈
      rational_function_relation_ideal P Q := fun y => Ideal.subset_span ⟨y, rfl⟩
  induction H using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨N₁, p₀, h₁⟩ := hp
    obtain ⟨N₂, q₀, h₂⟩ := hq
    refine ⟨N₁ + N₂, (∏ y, Q y) ^ N₂ * p₀ + (∏ y, Q y) ^ N₁ * q₀, ?_⟩
    convert Ideal.add_mem _ (Ideal.mul_mem_left _ (rename Sum.inl (∏ y, Q y) ^ N₂) h₁)
      (Ideal.mul_mem_left _ (rename Sum.inl (∏ y, Q y) ^ N₁) h₂) using 1
    simp only [map_add, map_mul, map_pow]
    ring
  | mul_X p z hp =>
    obtain ⟨N, p₀, h⟩ := hp
    cases z with
    | inl s =>
      refine ⟨N, p₀ * X s, ?_⟩
      convert Ideal.mul_mem_right (X (Sum.inl s)) _ h using 1
      simp only [map_mul, rename_X]
      ring
    | inr y =>
      refine ⟨N + 1, p₀ * P y * ∏ y' ∈ Finset.univ.erase y, Q y', ?_⟩
      convert Ideal.add_mem _
        (Ideal.mul_mem_left _ (rename Sum.inl (∏ y, Q y) * X (Sum.inr y)) h)
        (Ideal.mul_mem_left _ (rename Sum.inl (p₀ * ∏ y' ∈ Finset.univ.erase y, Q y')) (hK y))
        using 1
      rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ y)]
      simp only [map_mul]
      ring

end Fractions

section Relations

variable {g : ℕ} {σ η : Type} [Finite η] {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
  {v : η → Matrix (Fin g) (Fin g) ℂ → ℂ} {J : Ideal (MvPolynomial (σ ⊕ η) ℚ)}
  {P Q : η → MvPolynomial σ ℚ}

private theorem prime_ideal_membership_via_evaluation [J.IsPrime]
    (left_kernel_of_one_minus_eps : J.comap (rename Sum.inl) = evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F) (hQ : ∀ y, Q y ∉ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F)
    (hPQ : ∀ y, X (Sum.inr y) * rename Sum.inl (Q y) - rename Sum.inl (P y) ∈ J)
    (ratio_le_sum_cross : ∀ y τ, symmetric_positive_definite_complex_matrix τ →
      aeval (fun s => F s τ) (Q y) * v y τ = aeval (fun s => F s τ) (P y))
    (hF : ∀ s, ContinuousOn (F s) {τ | symmetric_positive_definite_complex_matrix τ}) (hvc : ∀ y, ContinuousOn (v y) {τ | symmetric_positive_definite_complex_matrix τ})
    (h_second_component_20 : ∀ Q ∉ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F, ∀ τ, symmetric_positive_definite_complex_matrix τ →
      τ ∈ closure {τ' | symmetric_positive_definite_complex_matrix τ' ∧ aeval (fun s => F s τ') Q ≠ 0})
    (H : MvPolynomial (σ ⊕ η) ℚ) :
    H ∈ J ↔ ∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (Sum.elim (fun s => F s τ) fun y => v y τ) H = 0 := by
  classical
  have := Fintype.ofFinite η
  have hprime : (evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F).IsPrime := left_kernel_of_one_minus_eps ▸ Ideal.comap_isPrime _ J
  have hD : ∏ y, Q y ∉ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F := by
    rw [hprime.prod_mem_iff]
    rintro ⟨y, -, hy⟩
    exact hQ y hy
  have k_j_eq_j : rational_function_relation_ideal P Q ≤ J := Ideal.span_le.2 (Set.range_subset_iff.2 hPQ)
  have hK : ∀ τ, symmetric_positive_definite_complex_matrix τ → rational_function_relation_ideal P Q ≤
      RingHom.ker (aeval (Sum.elim (fun s => F s τ) fun y => v y τ)) := fun τ hτ =>
    Ideal.span_le.2 <| Set.range_subset_iff.2 fun y => by
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      simp only [map_sub, map_mul, aeval_X, Sum.elim_inr, aeval_rename, Sum.elim_comp_inl]
      rw [mul_comm, ratio_le_sum_cross y τ hτ, sub_self]
  obtain ⟨N, H₀, hH⟩ := denominator_clearing_in_relation_ideal P Q H
  have heval : ∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (fun s => F s τ) (∏ y, Q y) ^ N *
      aeval (Sum.elim (fun s => F s τ) fun y => v y τ) H = aeval (fun s => F s τ) H₀ :=
    fun τ hτ => by
      have := RingHom.mem_ker.1 (hK τ hτ hH)
      rwa [map_sub, sub_eq_zero, map_mul, map_pow, aeval_rename, aeval_rename,
        Sum.elim_comp_inl] at this
  constructor
  · intro h_height_nonneg_5 τ hτ
    have h_mem_ideal : H₀ ∈ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F := by
      rw [← left_kernel_of_one_minus_eps, Ideal.mem_comap]
      simpa using J.sub_mem (J.mul_mem_left (rename Sum.inl (∏ y, Q y) ^ N) h_height_nonneg_5) (k_j_eq_j hH)
    have hc : ContinuousOn (fun τ => aeval (Sum.elim (fun s => F s τ) fun y => v y τ) H)
        {τ | symmetric_positive_definite_complex_matrix τ} := by
      convert aeval_continuous_on (F := Sum.elim F v) (by rintro (s | y) <;> simp [hF, hvc]) H
        using 3 with τ
      congr 1
      ext (s | y) <;> rfl
    have hmem := ((hc τ hτ).mono fun τ' (h : _ ∧ _) => h.1).mem_closure_image (h_second_component_20 _ hD τ hτ)
    refine Set.mem_singleton_iff.1 (closure_singleton (x := (0 : ℂ)) ▸ closure_mono ?_ hmem)
    rintro _ ⟨τ', ⟨hτ', kernel_nonzero⟩, rfl⟩
    have := heval τ' hτ'
    rw [ideal_membership_aeval_characterization.1 h_mem_ideal τ' hτ'] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ kernel_nonzero)
  · intro h0
    have h_mem_ideal : H₀ ∈ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F :=
      ideal_membership_aeval_characterization.2 fun τ hτ => by rw [← heval τ hτ, h0 τ hτ, mul_zero]
    rw [← left_kernel_of_one_minus_eps, Ideal.mem_comap] at h_mem_ideal hD
    have := J.add_mem (k_j_eq_j hH) h_mem_ideal
    rw [sub_add_cancel] at this
    exact ((Ideal.IsPrime.mem_or_mem ‹_› this).resolve_left
      fun h => hD (by simpa using Ideal.IsPrime.mem_of_pow_mem ‹_› N h))

end Relations

section existence_of_homogeneous_polynomial_with_nonzero_constant_coefficient_multivariable_power_series_bounds_2

private theorem integral_elem_composition_quotient {R A : Type} [CommRing R] [CommRing A] (J : Ideal A)
    (f : R →+* A) (x : A) :
    ((Ideal.Quotient.mk J).comp f).IsIntegralElem (Ideal.Quotient.mk J x) ↔
      ∃ q : Polynomial R, q.Monic ∧ q.eval₂ f x ∈ J := by
  simp only [RingHom.IsIntegralElem, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]

private theorem integral_cascade_variable {γ β η : Type}
    {J : Ideal (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ)}
    (hβ : ∀ b, ∃ q : Polynomial (MvPolynomial γ ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr b)) ∈ J.comap (rename Sum.inl))
    (hη : ∀ y, ∃ q : Polynomial (MvPolynomial (γ ⊕ β) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) (z : (γ ⊕ β) ⊕ η) :
    ∃ q : Polynomial (MvPolynomial γ ℚ), q.Monic ∧
      q.eval₂ (rename (Sum.inl ∘ Sum.inl)).toRingHom (X z) ∈ J := by
  let _ : Algebra (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) :=
    ((Ideal.Quotient.mk J).comp (rename (Sum.inl ∘ Sum.inl)).toRingHom).toAlgebra
  let _ : Module (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) := Algebra.toModule
  have key : ∀ w, IsIntegral (MvPolynomial γ ℚ) (Ideal.Quotient.mk J (X w)) ↔
      ∃ q : Polynomial (MvPolynomial γ ℚ), q.Monic ∧
        q.eval₂ (rename (Sum.inl ∘ Sum.inl)).toRingHom (X w) ∈ J :=
    fun w => integral_elem_composition_quotient J _ _
  rw [← key]
  have hgen : ∀ s, IsIntegral (MvPolynomial γ ℚ) (Ideal.Quotient.mk J (X (Sum.inl s))) := by
    rintro (c | b)
    · have : algebraMap (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) (X c) =
          Ideal.Quotient.mk J (X (Sum.inl (Sum.inl c))) := by
        simp [RingHom.algebraMap_toAlgebra]
      exact this ▸ isIntegral_algebraMap
    · obtain ⟨q, hq, hqb⟩ := hβ b
      refine (key _).2 ⟨q, hq, ?_⟩
      have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
        (rename (R := ℚ) (Sum.inl : γ ⊕ β → (γ ⊕ β) ⊕ η)).toRingHom (X (Sum.inr b))
      rw [show (rename (R := ℚ) (Sum.inl : γ ⊕ β → (γ ⊕ β) ⊕ η)).toRingHom.comp
          (rename Sum.inl).toRingHom = (rename (Sum.inl ∘ Sum.inl)).toRingHom from
          RingHom.ext fun p => rename_rename _ _ p] at h
      have h_rename_ring_hom : (rename (R := ℚ) (Sum.inl : γ ⊕ β → (γ ⊕ β) ⊕ η)).toRingHom
          (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr b)) q) ∈ J := hqb
      rw [h] at h_rename_ring_hom
      simpa using h_rename_ring_hom
  have hT : ∀ G : MvPolynomial (γ ⊕ β) ℚ,
      Ideal.Quotient.mk J (rename Sum.inl G) ∈
        integralClosure (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk J (rename Sum.inl (C a)) =
          algebraMap (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) (C a) := by
        simp [RingHom.algebraMap_toAlgebra]
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p s hp =>
      rw [map_mul, map_mul, rename_X]
      exact mul_mem hp ((mem_integralClosure_iff _ _).2 (hgen s))
  rcases z with s | y
  · exact hgen s
  · obtain ⟨q, hq, hq_mem⟩ := hη y
    let ρ : MvPolynomial (γ ⊕ β) ℚ →+*
        integralClosure (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J) :=
      ((Ideal.Quotient.mk J).comp (rename Sum.inl).toRingHom).codRestrict _ hT
    refine isIntegral_trans
      (A := integralClosure (MvPolynomial γ ℚ) (MvPolynomial ((γ ⊕ β) ⊕ η) ℚ ⧸ J)) _
      ⟨q.map ρ, hq.map ρ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ _ _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hq_mem)

private theorem fraction_integral_over_prime_quotient {σ η : Type} {𝔭 : Ideal (MvPolynomial σ ℚ)}
    [𝔭.IsPrime] {J : Ideal (MvPolynomial (σ ⊕ η) ℚ)} (left_kernel_of_one_minus_eps : J.comap (rename Sum.inl) = 𝔭)
    {y : η} {q : Polynomial (MvPolynomial σ ℚ)} (hq : q.Monic)
    (hq_mem : q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) {P Q : MvPolynomial σ ℚ}
    (hQ : Q ∉ 𝔭) (hPQ : X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ J) :
    IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 P) /
        algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 Q)) := by
  set f := algebraMap (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  have hle : 𝔭 ≤ J.comap (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom := left_kernel_of_one_minus_eps.ge
  let ι := Ideal.quotientMap J _ hle
  have hι : Function.Injective ι := Ideal.quotientMap_injective' (le_of_eq left_kernel_of_one_minus_eps)
  have h_ideal_quotient_eq : ι (Ideal.Quotient.mk 𝔭 P) =
      ι (Ideal.Quotient.mk 𝔭 Q) * Ideal.Quotient.mk J (X (Sum.inr y)) := by
    simp only [ι, Ideal.quotientMap_mk]
    rw [← map_mul, eq_comm, Ideal.Quotient.eq, mul_comm]
    exact hPQ
  have hY : (q.map (Ideal.Quotient.mk 𝔭)).eval₂ ι (Ideal.Quotient.mk J (X (Sum.inr y))) = 0 := by
    rw [Polynomial.eval₂_map, show ι.comp (Ideal.Quotient.mk 𝔭) =
        (Ideal.Quotient.mk J).comp (rename Sum.inl).toRingHom from Ideal.quotientMap_comp_mk _,
      ← Polynomial.hom_eval₂,
      Ideal.Quotient.eq_zero_iff_mem.2 hq_mem]
  have h_log_height_nonneg_2 : f (Ideal.Quotient.mk 𝔭 Q) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
    exact hQ
  have h0 : ((q.map (Ideal.Quotient.mk 𝔭)).scaleRoots (Ideal.Quotient.mk 𝔭 Q)).eval
      (Ideal.Quotient.mk 𝔭 P) = 0 :=
    hι <| by rw [map_zero, ← Polynomial.eval₂_hom, h_ideal_quotient_eq, Polynomial.scaleRoots_eval₂_mul, hY,
      mul_zero]
  refine ⟨q.map (Ideal.Quotient.mk 𝔭), hq.map _, ?_⟩
  have := Polynomial.scaleRoots_eval₂_mul (p := q.map (Ideal.Quotient.mk 𝔭)) f
    (f (Ideal.Quotient.mk 𝔭 P) / f (Ideal.Quotient.mk 𝔭 Q)) (Ideal.Quotient.mk 𝔭 Q)
  rw [mul_div_cancel₀ _ h_log_height_nonneg_2, Polynomial.eval₂_hom, h0, map_zero, eq_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h_log_height_nonneg_2)

end existence_of_homogeneous_polynomial_with_nonzero_constant_coefficient_multivariable_power_series_bounds_2

theorem opaque_theorem_16 : rational_extension_implies_integral := by
  intro hN g M ε _ E epsilon_fn hA
  classical
  have := Fintype.ofFinite ε
  obtain ⟨hprime, hhom, hint, hcont, h_second_component_20, group_morphism_eq_of_hom_eq⟩ := hA
  obtain ⟨η, _, wt, J, h_eta_exists, left_kernel_of_one_minus_eps, h_right_kernel, eta_bound_4, kernel_condition, last_witness_2⟩ :=
    hN _ (extended_weight_function_extended_evaluation_vanishing_ideal g M epsilon_fn) (extended_vanishing_ideal M E) hprime hhom
  choose P Q hQ hPQ using kernel_condition
  choose v hvc ratio_le_sum_cross using fun y =>
    group_morphism_eq_of_hom_eq (P y) (Q y) (hQ y) <| by
      obtain ⟨q, hq, hq_mem⟩ := eta_bound_4 y
      exact fraction_integral_over_prime_quotient left_kernel_of_one_minus_eps hq hq_mem (hQ y) (hPQ y)
  let e := (Equiv.sumAssoc (derivation_rank_kernel_structure g M) (Frame g M ⊕ ε) η).symm
  refine ⟨(Frame g M ⊕ ε) ⊕ η, inferInstance, inferInstance,
    Sum.elim (Sum.elim (fun _ => dimension_formula_g g) epsilon_fn) wt, J.comap (rename e),
    fun f => Sum.inl (Sum.inl f), Sum.elim (Sum.elim (fun f τ => extended_frame_determinant M τ f) E) v,
    Ideal.comap_isPrime _ _, fun G hG m => ?_, fun y => ?_, fun _ => rfl, fun G => ?_,
    fun _ _ _ => rfl, ?_⟩
  · have hw : (Sum.elim (fun _ => 1) (Sum.elim (Sum.elim (fun _ => dimension_formula_g g) epsilon_fn) wt) :
        _ → ℕ) = Sum.elim (extended_weight_function_extended_evaluation_vanishing_ideal g M epsilon_fn) wt ∘ e := by
      ext (a | (f | x) | y) <;> rfl
    rw [Ideal.mem_comap, hw, rename_commutes_weighted_homogeneous_component]
    exact h_right_kernel _ hG m
  · obtain ⟨q, hq, hq_mem⟩ := integral_cascade_variable (fun b => left_kernel_of_one_minus_eps ▸ hint b) eta_bound_4 (e (.inr y))
    refine ⟨q, hq, ?_⟩
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom (rename (R := ℚ) e).toRingHom
      (X (Sum.inr y))
    rw [show (rename (R := ℚ) e).toRingHom.comp (rename Sum.inl).toRingHom =
      (rename (Sum.inl ∘ Sum.inl)).toRingHom from RingHom.ext fun p => rename_rename _ _ p] at h
    change (rename (R := ℚ) e).toRingHom _ ∈ J
    rw [h]
    simpa using hq_mem
  · rw [Ideal.mem_comap, prime_ideal_membership_via_evaluation left_kernel_of_one_minus_eps hQ hPQ ratio_le_sum_cross hcont hvc h_second_component_20]
    refine forall₂_congr fun τ _ => ?_
    rw [aeval_rename]
    have complex_sign_to_zmod2 : (Sum.elim (fun s => extended_evaluation_map_extended_evaluation_vanishing_ideal M E s τ) fun y => v y τ) ∘ e =
        Sum.elim (fun a => theta_series_zero_linear_term M τ a) fun y =>
          Sum.elim (Sum.elim (fun f τ => extended_frame_determinant M τ f) E) v y τ := by
      ext (a | (f | x) | y) <;> rfl
    rw [complex_sign_to_zmod2]
  · exact IsIntegrallyClosed.of_equiv
      (Ideal.quotientEquiv J _ (renameEquiv ℚ e).symm.toRingEquiv
        (by rw [Ideal.map_comap_of_equiv]; rfl))

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
