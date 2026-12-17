module
public import Proofs.log_height_bound_main
public import Proofs.degree_bound_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped Nat

private theorem growth_function_at_least_identity {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem iterate_bounded_by {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : ∀ n b, b ≤ G^[n] b
  | 0, _ => le_rfl
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (growth_function_at_least_identity hG b).trans (iterate_bounded_by hG n (G b))

private theorem aeval_pderiv_formal {σ K : Type} [DecidableEq σ] [CommRing K] (w : σ → K) (l i : σ) :
    aeval w (pderiv l (X i : MvPolynomial σ ℤ)) = if l = i then 1 else 0 := by
  by_cases h : l = i
  · subst h; simp
  · simp [pderiv_X, Pi.single_apply, h, Ne.symm h]

private theorem derivation_aeval_two_var {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (w : σ → K) (p : MvPolynomial σ ℤ) :
    D (aeval w p) = ∑ l, aeval w (pderiv l p) * D (w l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, aeval_pderiv_formal, add_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.mul_sum, mul_assoc]

private theorem derivation_vanishing_on_relation {s : ℕ} {E : alg_indep_data_algebraic_independence_bounding} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {shift_deriv : E.τ → Derivation ℚ E.K E.K} {x : ι → F}
    {v : E.τ → ι → F} (hgen : good_hypothesis s E w a₀ T shift_deriv x v) (t : E.τ) (P : MvPolynomial ι ℤ) (hP : aeval w P = 0) :
    ∑ l, v t l * aeval x (pderiv l P) = 0 := by
  have key := hgen.evaluation_ratio_identity (∑ l, rename Sum.inl (pderiv l P) * X (Sum.inr (t, l))) (by
    simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr]
    rw [← derivation_aeval_two_var, hP, map_zero])
  simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr] at key
  rw [← key]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem derivation_vanishes_at_base {s : ℕ} {E : alg_indep_data_algebraic_independence_bounding} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {shift_deriv : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : good_hypothesis s E w a₀ T shift_deriv x v) (t : E.τ) : v t a₀ = 0 := by
  have key := hgen.evaluation_ratio_identity (X (Sum.inr (t, a₀))) (by
    rw [aeval_X, Sum.elim_inr, hgen.one, Derivation.map_one_eq_zero])
  rwa [aeval_X, Sum.elim_inr] at key

private theorem derivation_matrix_identity_main_log_height_bound {s : ℕ} {E : alg_indep_data_algebraic_independence_bounding} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {shift_deriv : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : good_hypothesis s E w a₀ T shift_deriv x v) (t t' : E.τ) : v t (T t') = if t = t' then 1 else 0 := by
  have hy : w (T t') = E.y t' := congrFun hgen.free t'
  have hd := hgen.dual t t'
  rw [← hy] at hd
  by_cases h : t = t'
  · rw [if_pos h] at hd ⊢
    have key := hgen.evaluation_ratio_identity (X (Sum.inr (t, T t')) - 1) (by
      rw [map_sub, aeval_X, Sum.elim_inr, map_one, hd, sub_self])
    rwa [map_sub, aeval_X, Sum.elim_inr, map_one, sub_eq_zero] at key
  · rw [if_neg h] at hd ⊢
    have key := hgen.evaluation_ratio_identity (X (Sum.inr (t, T t'))) (by rw [aeval_X, Sum.elim_inr, hd])
    rwa [aeval_X, Sum.elim_inr] at key

private theorem ideal_membership_from_factorial_multiples {ι K : Type} [Field K] [CharZero K] {s : ℕ} {I : Ideal (MvPolynomial ι ℤ)}
    {f : Fin s → MvPolynomial ι ℤ} (h_deformation : ∀ F ∈ I, ∃ a : ℕ, s ! ^ a • F ∈ Ideal.span (Set.range f))
    {w : ι → K} (rational_in_zmultiples_implies_zero : ∀ j, aeval w (f j) = 0) : ∀ P ∈ I, aeval w P = 0 := by
  have existence_of_differentiable_determinant_function : Ideal.span (Set.range f) ≤ RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K) :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.mpr (rational_in_zmultiples_implies_zero j))
  intro P hP
  obtain ⟨a, ha⟩ := h_deformation P hP
  have h0 := RingHom.mem_ker.mp (existence_of_differentiable_determinant_function ha)
  rw [map_nsmul, nsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero s)))

public theorem main_result_main_log_height_bound : main_prop_with_aux_data := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T shift_deriv x v E₀ f₀ hS orthogonal_bracket_yields_scalar hgen hx hD hW
  have h_valuation_norm : size_bound_class.polynomial_restriction_existence G := hT.1.1.2.2.2.2.2.2.2.2.1
  have homogeneous_submodule_as_span : val_in_adjoin w x := by
    have h := precompose_main_log_height_bound Sum.inl hgen.evaluation_ratio_identity
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inl] at h
  have kernel_nonzero : ∀ p : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ, aeval x p ≠ 0 → aeval w p ≠ 0 := fun p hp h => hp (homogeneous_submodule_as_span p h)
  obtain ⟨f, hf, h_deformation⟩ := hS.generated
  by_cases rational_in_zmultiples_implies_zero : ∃ j, aeval w (f j) ≠ 0
  · left
    obtain ⟨j, hj⟩ := rational_in_zmultiples_implies_zero
    obtain ⟨H, h_alg_indep_apply, h_second_component_15, h_coeff_degree_2⟩ := h_valuation_norm E e (𝒞.θ ⊕ 𝒞.η) w (Sum.inl ∘ T) (f j) hgen.free
      (fun l => hgen.flat_case_split.2.2 l) (poly_degree_monotone_algebraic_independence_bounding orthogonal_bracket_yields_scalar (hf j).2) hj
    have hle : G e ≤ G^[9] e := by
      rw [Function.iterate_succ_apply]
      exact iterate_bounded_by hG 8 (G e)
    exact ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding hle h_second_component_15, h_coeff_degree_2 F x homogeneous_submodule_as_span (hx.1 _ (hf j).1)⟩
  · have hI := ideal_membership_from_factorial_multiples h_deformation (w := w) (fun j => not_not.mp fun h => rational_in_zmultiples_implies_zero ⟨j, h⟩)
    refine Or.inr ⟨⟨hI, ?_⟩, kernel_nonzero _ hD, kernel_nonzero _ hW, fun t => ⟨fun P hP => derivation_vanishing_on_relation hgen t P (hI P hP),
      derivation_vanishes_at_base hgen t, fun t' => derivation_matrix_identity_main_log_height_bound hgen t t'⟩⟩
    obtain ⟨α, hα⟩ := hx.2
    exact ⟨α, (kernel_nonzero _ hα.ne_zero).isUnit⟩

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound
