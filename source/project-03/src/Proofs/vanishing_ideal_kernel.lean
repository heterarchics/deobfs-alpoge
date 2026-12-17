module
public import Proofs.bounded_integral_presentation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat TensorProduct

private theorem monotone_in_degree_ball_containment_algebraic_dependence {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem of_X_x {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) : main_estimates_and_descent g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem exists_integer_clearing_denominator_simultaneous_vanishing_lift {σ : Type} (P : MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ Q : MvPolynomial σ ℤ, int_to_ring_map ℚ Q = (n : MvPolynomial σ ℚ) * P := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.den, q.den_ne_zero, C q.num, ?_⟩
    rw [map_C, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ), ← map_mul, Rat.den_mul_eq_num]
    rfl
  | add p q hp hq =>
    obtain ⟨m, hm, Q₁, h₁⟩ := hp
    obtain ⟨n, hn, Q₂, h₂⟩ := hq
    refine ⟨m * n, mul_ne_zero hm hn, (n : MvPolynomial σ ℤ) * Q₁ + (m : MvPolynomial σ ℤ) * Q₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, h₁, h₂]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨n, hn, Q, h⟩ := hp
    refine ⟨n, hn, Q * X i, ?_⟩
    rw [map_mul, h, map_X]
    ring

private theorem kernel_eq_ideal_of_vanishing {K ι : Type} [Field K] [CharZero K] (w : ι → K) :
    (kernel_eval_hom w).map (int_to_ring_map ℚ) = RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) := by
  have chi_exists : ∀ Q : MvPolynomial ι ℤ, aeval w (int_to_ring_map ℚ Q) = aeval w Q := fun Q => by
    rw [show int_to_ring_map ℚ Q = map (algebraMap ℤ ℚ) Q by rw [algebraMap_int_eq], aeval_map_algebraMap]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, RingHom.mem_ker, chi_exists]
    exact hQ
  · intro P hP
    obtain ⟨n, hn, Q, hQ⟩ := exists_integer_clearing_denominator_simultaneous_vanishing_lift P
    have not_in_vanishing_ideal_2 : Q ∈ kernel_eval_hom w := by
      rw [RingHom.mem_ker] at hP ⊢
      rw [← chi_exists, hQ, map_mul, hP, mul_zero]
    have hmem : int_to_ring_map ℚ Q ∈ (kernel_eval_hom w).map (int_to_ring_map ℚ) := Ideal.mem_map_of_mem _ not_in_vanishing_ideal_2
    rw [hQ] at hmem
    have hP' : P = C ((n : ℚ)⁻¹) * ((n : MvPolynomial ι ℚ) * P) := by
      rw [← mul_assoc, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), map_one, one_mul]
    rw [hP']
    exact Ideal.mul_mem_left _ _ hmem

private theorem ideal_map_eq_span_under_factorial_condition {K ι : Type} [Field K] [CharZero K] (w : ι → K) {g : ℕ}
    {f : Fin g → MvPolynomial ι ℤ} (hf : ∀ j, f j ∈ kernel_eval_hom w)
    (hgen : ∀ F ∈ kernel_eval_hom w, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f))
    (Λ : Type) [CommRing Λ] (hΛ : IsUnit ((g ! : ℕ) : Λ)) :
    (kernel_eval_hom w).map (int_to_ring_map Λ) = lifted_ideal Λ f := by
  have h_deformation : lifted_ideal Λ f = (Ideal.span (Set.range f)).map (int_to_ring_map Λ) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [h_deformation]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    obtain ⟨a, ha⟩ := hgen F hF
    rw [Ideal.mem_comap]
    have h1 := Ideal.mem_map_of_mem (int_to_ring_map Λ) ha
    rw [nsmul_eq_mul, map_mul, map_natCast] at h1
    have hu : IsUnit (((g ! ^ a : ℕ)) : MvPolynomial ι Λ) := by
      rw [← map_natCast (C : Λ →+* MvPolynomial ι Λ), Nat.cast_pow]
      exact (hΛ.pow a).map C
    exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h1
  · exact Ideal.map_mono (Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hf j))

theorem tensor_X_l_nonzero_divisor {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (polynomial_evaluation_main_result : additive_pair_structure G)
    (field_ext_intro : place_good_condition G) (E : alg_indep_data_algebraic_independence_bounding) {ι : Type} [Fintype ι] (w : ι → E.K) {s : ℕ} (hw : E.good_tuple_structure_truncated_gauge_approximation s w) {A : Type}
    [CommRing A] (π : MvPolynomial ι ℤ →+* A) (hπ : Function.Surjective π) (existence_of_differentiable_determinant_function : RingHom.ker π = kernel_eval_hom w)
    (l : ι) (hl : w l ≠ 0) (k : Type) [Field k] (hk : ((G (2 * G s))! : k) ≠ 0) :
    (1 : k) ⊗ₜ[ℤ] π (X l) ∈ nonZeroDivisors (k ⊗[ℤ] A) := by
  classical
  obtain ⟨f, hf, hgen⟩ := polynomial_evaluation_main_result E s ι w hw
  have hι : card ι ≤ s := hw.2.1
  have hsG : s ≤ G s :=
    calc s ≤ s + 2 := by omega
      _ ≤ (s + 2) ^ (s + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G s := hG.2 s
  have wronskian_valuation_bounds_2 : 1 ≤ G s := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 s)
  have hdvd : (G s)! ∣ (G (2 * G s))! := Nat.factorial_dvd_factorial (hG.1 (by omega))
  have h_factorial_unit : IsUnit (((G (2 * G s))! : ℕ) : k) := isUnit_iff_ne_zero.2 hk
  have hunit : IsUnit (((G s)! : ℕ) : k) := by
    refine isUnit_iff_ne_zero.2 fun h0 => hk ?_
    have := Nat.cast_dvd_cast (α := k) hdvd
    rw [h0] at this
    exact zero_dvd_iff.1 this
  have hQ : ∀ x, int_to_ring_map ℚ (X l) * x ∈ lifted_ideal ℚ f → x ∈ lifted_ideal ℚ f := by
    rw [← ideal_map_eq_span_under_factorial_condition w (fun j => (hf j).1) hgen ℚ
      (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))), kernel_eq_ideal_of_vanishing]
    intro x hx
    have hprime : (RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K)).IsPrime := RingHom.ker_isPrime _
    refine (hprime.mem_or_mem hx).resolve_left ?_
    rw [RingHom.mem_ker, map_X]
    simpa using hl
  have h_card_bound_36 := field_ext_intro (2 * G s) ι (Fin (G s)) f (X l) (by simp only [Fintype.card_fin]; omega)
    (fun j => monotone_in_degree_ball_containment_algebraic_dependence (by omega) (hf j).2) (of_X_x (by omega) l) hQ k h_factorial_unit
  have algebraic_indep_on := ideal_map_eq_span_under_factorial_condition w (fun j => (hf j).1) hgen k hunit
  let pi_alg_hom : MvPolynomial ι ℤ →ₐ[ℤ] A := π.toIntAlgHom
  let Ψ : k ⊗[ℤ] MvPolynomial ι ℤ →ₐ[ℤ] k ⊗[ℤ] A := Algebra.TensorProduct.map (AlgHom.id ℤ k) pi_alg_hom
  let e := algebraTensorAlgEquiv (σ := ι) ℤ k
  let Φ : MvPolynomial ι k →+* k ⊗[ℤ] A := (Ψ : k ⊗[ℤ] MvPolynomial ι ℤ →+* k ⊗[ℤ] A).comp
    (e.symm : MvPolynomial ι k →+* k ⊗[ℤ] MvPolynomial ι ℤ)
  have chi_exists : ∀ p : MvPolynomial ι ℤ, int_to_ring_map k p = map (algebraMap ℤ k) p := fun p => by
    rw [algebraMap_int_eq]
  have hΦ : ∀ p, Φ (int_to_ring_map k p) = 1 ⊗ₜ[ℤ] π p := fun p => by
    simp [Φ, Ψ, e, chi_exists, pi_alg_hom]
    rfl
  have hΨ : Function.Surjective Ψ := LinearMap.lTensor_surjective k (g := pi_alg_hom.toLinearMap) hπ
  have hsurj : Function.Surjective Φ := hΨ.comp e.symm.surjective
  have ker_eq_lifted_ideal : RingHom.ker Φ = lifted_ideal k f := by
    rw [← algebraic_indep_on, ← existence_of_differentiable_determinant_function]
    apply le_antisymm
    · intro y hy
      have h1 : e.symm y ∈ RingHom.ker Ψ := hy
      rw [Algebra.TensorProduct.lTensor_ker (A := k) (g := pi_alg_hom) hπ] at h1
      have h2 := Ideal.mem_map_of_mem (e : k ⊗[ℤ] MvPolynomial ι ℤ →+* MvPolynomial ι k) h1
      rw [AlgHom.coe_ideal_map, Ideal.map_map] at h2
      have h3 : (e : k ⊗[ℤ] MvPolynomial ι ℤ →+* MvPolynomial ι k).comp
          (Algebra.TensorProduct.includeRight : MvPolynomial ι ℤ →ₐ[ℤ] k ⊗[ℤ] MvPolynomial ι ℤ) = int_to_ring_map k := by
        ext p <;> simp [e, chi_exists]
      have h_k_z_eq : RingHom.ker pi_alg_hom = RingHom.ker π := Ideal.ext fun _ => Iff.rfl
      rw [h3, h_k_z_eq] at h2
      simpa using h2
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker, hΦ, RingHom.mem_ker.1 hp, TensorProduct.tmul_zero]
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  obtain ⟨y, rfl⟩ := hsurj z
  have hy : y * int_to_ring_map k (X l) ∈ RingHom.ker Φ := by
    rw [RingHom.mem_ker, map_mul, hΦ]
    exact hz
  rw [ker_eq_lifted_ideal, mul_comm] at hy
  have := h_card_bound_36 y hy
  rw [← ker_eq_lifted_ideal, RingHom.mem_ker] at this
  exact this

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
