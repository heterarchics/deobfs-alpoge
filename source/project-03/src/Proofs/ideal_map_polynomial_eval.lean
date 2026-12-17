module
public import Proofs.rational_point_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation.prime_ideal_localization
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped Nat

section Helpers
variable {ι : Type}

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem ideal_divisibility_by_n {Λ : Type} [Field Λ] {I : Ideal (MvPolynomial ι Λ)} {n : ℕ} (hn : (n : Λ) ≠ 0)
    {y : MvPolynomial ι Λ} (hy : n • y ∈ I) : y ∈ I := by
  have hC : (n : MvPolynomial ι Λ) = C (n : Λ) := (map_natCast C n).symm
  have h : y = C (n : Λ)⁻¹ * (n • y) := by
    rw [nsmul_eq_mul, hC, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [h]
  exact I.mul_mem_left _ hy

theorem aeval_int_to_field_commutes_prime_ideal_localization {K : Type} [Field K] [CharZero K] (w : ι → K) (F : MvPolynomial ι ℤ) :
    aeval w (int_to_ring_map ℚ F) = aeval w F := by
  rw [int_to_ring_map, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]

theorem ideal_map_span_commutes (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ) :
    (Ideal.span (Set.range f)).map (int_to_ring_map Λ) = lifted_ideal Λ f := by
  rw [Ideal.map_span, lifted_ideal, ← Set.range_comp]
  rfl

theorem ideal_map_with_n_divisibility {Λ κ : Type} [Field Λ] (I : Ideal (MvPolynomial ι ℤ)) (f : κ → MvPolynomial ι ℤ)
    (N : ℕ) (hf : ∀ j, f j ∈ I) (hI : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f))
    (hN : (N : Λ) ≠ 0) : I.map (int_to_ring_map Λ) = lifted_ideal Λ f := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    obtain ⟨a, ha⟩ := hI F hF
    have h := Ideal.mem_map_of_mem (int_to_ring_map Λ) ha
    rw [ideal_map_span_commutes, map_nsmul] at h
    exact Ideal.mem_comap.mpr (ideal_divisibility_by_n (by rw [Nat.cast_pow]; exact pow_ne_zero a hN) h)
  · rw [← ideal_map_span_commutes]
    exact Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf))

theorem rational_polynomial_integer_clearing_prime_ideal_localization (F : MvPolynomial ι ℚ) :
    ∃ (d : ℕ) (F' : MvPolynomial ι ℤ), 0 < d ∧ int_to_ring_map ℚ F' = (d : MvPolynomial ι ℚ) * F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m q =>
    refine ⟨q.den, monomial m q.num, q.den_pos, ?_⟩
    rw [int_to_ring_map, map_monomial, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), C_mul_monomial]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add F₁ F₂ h₁ h₂ =>
    obtain ⟨d₁, F₁', hd₁, e₁⟩ := h₁
    obtain ⟨d₂, F₂', hd₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, (d₂ : MvPolynomial ι ℤ) * F₁' + (d₁ : MvPolynomial ι ℤ) * F₂', Nat.mul_pos hd₁ hd₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

theorem kernel_of_aeval_characterization {K : Type} [Field K] [CharZero K] (w : ι → K) :
    RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) = (kernel_eval_hom w).map (int_to_ring_map ℚ) := by
  apply le_antisymm
  · intro F hF
    obtain ⟨d, F', hd, e⟩ := rational_polynomial_integer_clearing_prime_ideal_localization F
    have hF' : F' ∈ kernel_eval_hom w := by
      refine RingHom.mem_ker.mpr ?_
      rw [← aeval_int_to_field_commutes_prime_ideal_localization, e, map_mul, RingHom.mem_ker.mp hF, mul_zero]
    have h := Ideal.mem_map_of_mem (int_to_ring_map ℚ) hF'
    rw [e, ← nsmul_eq_mul] at h
    exact ideal_divisibility_by_n (Nat.cast_ne_zero.mpr hd.ne') h
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [aeval_int_to_field_commutes_prime_ideal_localization]
    exact RingHom.mem_ker.mp hF

theorem ideal_span_union_decomposition (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ)
    (h₀ : MvPolynomial ι ℤ) :
    lifted_ideal Λ (Sum.elim f fun _ : Unit => h₀) = lifted_ideal Λ f ⊔ Ideal.span {int_to_ring_map Λ h₀} := by
  have e : (fun j => int_to_ring_map Λ (Sum.elim f (fun _ : Unit => h₀) j)) =
      Sum.elim (fun j => int_to_ring_map Λ (f j)) (fun _ : Unit => int_to_ring_map Λ h₀) := by
    funext j
    cases j <;> rfl
  unfold lifted_ideal
  rw [e, Set.Sum.elim_range, Set.range_const, Ideal.span_union]

theorem ideal_membership_via_root_condition {k : Type} [Field k] (A : Ideal (MvPolynomial ι k)) (U H : MvPolynomial ι k) (ω : k)
    (c : Polynomial k) (hA : ∀ x, H * x ∈ A → x ∈ A) (hcU : Polynomial.aeval U c ∈ A) (h_c_is_root : c.IsRoot ω)
    (hc' : (Polynomial.derivative c).eval ω ≠ 0) (x : MvPolynomial ι k)
    (hx : H * x ∈ A ⊔ Ideal.span {U - C ω}) : x ∈ A ⊔ Ideal.span {U - C ω} := by
  obtain ⟨r, rfl⟩ : ∃ r, (Polynomial.X - Polynomial.C ω) * r = c :=
    ⟨_, Polynomial.mul_divByMonic_eq_iff_isRoot.mpr h_c_is_root⟩
  have eval_ne_zero_3 : r.eval ω ≠ 0 := by simpa [Polynomial.derivative_mul] using hc'
  have ball_subset_x : Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) = (U - C ω) * Polynomial.aeval U r := by
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hdiff : Polynomial.aeval U r - C (r.eval ω) ∈ Ideal.span {U - C ω} := by
    rw [Ideal.mem_span_singleton]
    have h := map_dvd (Polynomial.aeval U) (Polynomial.X_sub_C_dvd_sub_C_eval (a := ω) (p := r))
    simpa [MvPolynomial.algebraMap_eq] using h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hxr : x * Polynomial.aeval U r ∈ A := by
    apply hA
    have e : H * (x * Polynomial.aeval U r) =
        a * Polynomial.aeval U r + y * Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) := by
      linear_combination (-(Polynomial.aeval U r)) * hab - y * ball_subset_x
    rw [e]
    exact A.add_mem (A.mul_mem_right _ ha) (A.mul_mem_left _ hcU)
  have log_bound : C (r.eval ω) * x ∈ A ⊔ Ideal.span {U - C ω} := by
    have e : C (r.eval ω) * x = x * Polynomial.aeval U r - x * (Polynomial.aeval U r - C (r.eval ω)) := by
      ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left hxr) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hdiff))
  have e : x = C (r.eval ω)⁻¹ * (C (r.eval ω) * x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ eval_ne_zero_3, map_one, one_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ log_bound

end Helpers

theorem generalized_ideal_membership_transfer (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) (hL : diophantine_height_bounds G) (hR : additive_pair_structure G) (E : alg_indep_data_algebraic_independence_bounding) (g s : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.good_tuple_structure_truncated_gauge_approximation g w) (hs : G g + g + 2 ≤ s) (c : Polynomial ℤ)
    (hc : Polynomial.aeval (aeval w u) c = 0) (h₀ h' : MvPolynomial ι ℤ) (hh₀ : main_estimates_and_descent s h₀) (hh' : main_estimates_and_descent s h')
    (hreg : ∀ x : MvPolynomial ι ℚ, int_to_ring_map ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {int_to_ring_map ℚ h₀} →
      x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {int_to_ring_map ℚ h₀})
    (k : Type) [Field k] (ω : k) (hk : ((G s)! : k) ≠ 0) (h_c_is_root : Polynomial.aeval ω c = 0)
    (hc' : Polynomial.aeval ω (Polynomial.derivative c) ≠ 0) (x : MvPolynomial ι k)
    (hx : int_to_ring_map k h' * x ∈ lead_from_matrix w u ω ⊔ Ideal.span {int_to_ring_map k h₀}) :
    x ∈ lead_from_matrix w u ω ⊔ Ideal.span {int_to_ring_map k h₀} := by
  obtain ⟨f, hf, hgen⟩ := hR E g ι w hw
  have hgs : G g ≤ G s := hG.1 (by omega)
  have h_thousand_le : ((G g)! : k) ≠ 0 := by
    intro h0
    apply hk
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hgs
    rw [hm, Nat.cast_mul, h0, zero_mul]
  have hQ : ((G g)! : ℚ) ≠ 0 := by positivity
  have ring_of_integers_equiv_primitive_recursive_computability : RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) = lifted_ideal ℚ f := by
    rw [kernel_of_aeval_characterization, ideal_map_with_n_divisibility _ f _ (fun j => (hf j).1) hgen hQ]
  have eval2_hom_from_base : (kernel_eval_hom w).map (int_to_ring_map k) = lifted_ideal k f :=
    ideal_map_with_n_divisibility _ f _ (fun j => (hf j).1) hgen h_thousand_le
  have hcard : Fintype.card ι + Fintype.card (Fin (G g) ⊕ Unit) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hw.2.1
    omega
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ j, main_estimates_and_descent s (Sum.elim f (fun _ : Unit => h₀) j) := by
    rintro (j | _)
    · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (hf j).2
    · exact hh₀
  have h_poly_eval_bound := hL.2.2.2.2.2.2.1 s ι (Fin (G g) ⊕ Unit) (Sum.elim f fun _ : Unit => h₀) h' hcard homogeneous_poly_eval_bound_galois_valuation_analytic_structure hh'
    (by rw [ideal_span_union_decomposition, ← ring_of_integers_equiv_primitive_recursive_computability]; exact hreg) k (isUnit_iff_ne_zero.mpr hk)
  rw [ideal_span_union_decomposition, ← eval2_hom_from_base] at h_poly_eval_bound
  rw [lead_from_matrix, sup_right_comm] at hx ⊢
  have hrel : Polynomial.aeval u c ∈ kernel_eval_hom w :=
    RingHom.mem_ker.mpr (by rw [← Polynomial.aeval_algHom_apply]; exact hc)
  have hcU : Polynomial.aeval (int_to_ring_map k u) (c.map (algebraMap ℤ k)) ∈
      (kernel_eval_hom w).map (int_to_ring_map k) ⊔ Ideal.span {int_to_ring_map k h₀} := by
    apply Ideal.mem_sup_left
    have e : Polynomial.aeval (int_to_ring_map k u) (c.map (algebraMap ℤ k)) = int_to_ring_map k (Polynomial.aeval u c) := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext_int _ _
    rw [e]
    exact Ideal.mem_map_of_mem _ hrel
  refine ideal_membership_via_root_condition _ _ _ ω _ h_poly_eval_bound hcU ?_ ?_ x hx
  · show Polynomial.eval ω (c.map (algebraMap ℤ k)) = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact h_c_is_root
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hc'

theorem kernel_ideal_membership_over_char_zero {K ι : Type} [Field K] [CharZero K] (w : ι → K) (h h' : MvPolynomial ι ℤ)
    (hh : aeval w h ≠ 0)
    (H : ∀ x ∈ adjoin_range_bounded_integral_presentation w, aeval w h' * x / aeval w h ∈ adjoin_range_bounded_integral_presentation w → x / aeval w h ∈ adjoin_range_bounded_integral_presentation w)
    (x : MvPolynomial ι ℚ)
    (hx : int_to_ring_map ℚ h' * x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {int_to_ring_map ℚ h}) :
    x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {int_to_ring_map ℚ h} := by
  have key : ∀ F P : MvPolynomial ι ℚ, F ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {P} ↔
      ∃ y : MvPolynomial ι ℚ, aeval w F = aeval w P * aeval w y := by
    intro F P
    constructor
    · intro hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hF
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨y, ?_⟩
      rw [map_add, RingHom.mem_ker.mp ha, map_mul]
      ring
    · rintro ⟨y, hy⟩
      have e : F = (F - P * y) + P * y := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (RingHom.mem_ker.mpr ?_))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      rw [map_sub, map_mul, hy, sub_self]
  have hrange : ∀ z, z ∈ adjoin_range_bounded_integral_presentation w ↔ ∃ y : MvPolynomial ι ℚ, aeval w y = z := by
    intro z
    rw [adjoin_range_bounded_integral_presentation, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]
  rw [key] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  rw [map_mul, aeval_int_to_field_commutes_prime_ideal_localization, aeval_int_to_field_commutes_prime_ideal_localization] at hy
  have hxr : aeval w x ∈ adjoin_range_bounded_integral_presentation w := (hrange _).mpr ⟨x, rfl⟩
  have h1 : aeval w h' * aeval w x / aeval w h ∈ adjoin_range_bounded_integral_presentation w := by
    rw [hy, mul_div_cancel_left₀ _ hh]
    exact (hrange _).mpr ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := (hrange _).mp (H _ hxr h1)
  refine ⟨y', ?_⟩
  rw [aeval_int_to_field_commutes_prime_ideal_localization, hy']
  field_simp

end bounded_height_framework.bounded_integral_presentation.prime_ideal_localization
