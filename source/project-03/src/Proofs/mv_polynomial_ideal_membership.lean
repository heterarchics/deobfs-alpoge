module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.cyclotomic_integrality

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aeval_split_sum_eval (P : structure_weighted_generators g M) (F : MvPolynomial P.witt_polynomial_data_index_type ℤ) :
    aeval P.eval_map_cyclotomic_quotient_ring_construction (int_to_ring_map ℚ F) = aeval P.eval_map_cyclotomic_quotient_ring_construction F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [int_to_ring_map]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem clear_denominators_mv_polynomial_simultaneous_vanishing_lift {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem ideal_membership_via_integer_span (P : structure_weighted_generators g M) {m : ℕ}
    (f : Fin m → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (h_deformation : ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    {Q : MvPolynomial P.witt_polynomial_data_index_type ℚ} (hQ : aeval P.eval_map_cyclotomic_quotient_ring_construction Q = 0) :
    Q ∈ Ideal.span (Set.range fun j => int_to_ring_map ℚ (f j)) := by
  obtain ⟨N, hN, z, hz⟩ := clear_denominators_mv_polynomial_simultaneous_vanishing_lift Q
  have hzI : z ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
    refine RingHom.mem_ker.mpr ?_
    rw [← aeval_split_sum_eval, hz, map_mul, hQ, mul_zero]
  obtain ⟨n, hn, hnz⟩ := h_deformation z hzI
  have hmem : int_to_ring_map ℚ (n • z) ∈ Ideal.span (Set.range fun j => int_to_ring_map ℚ (f j)) := by
    have h := Ideal.mem_map_of_mem (int_to_ring_map ℚ) hnz
    rw [Ideal.map_span, ← Set.range_comp] at h
    exact h
  have complex_sign_to_zmod2 : int_to_ring_map ℚ (n • z) = C ((n : ℚ) * N) * Q := by
    rw [nsmul_eq_mul, map_mul, map_natCast, hz]
    simp only [map_mul, map_natCast]
    ring
  have kernel_nonzero : (n : ℚ) * N ≠ 0 := by positivity
  have hQ' : Q = C (((n : ℚ) * N)⁻¹) * int_to_ring_map ℚ (n • z) := by
    rw [complex_sign_to_zmod2, ← mul_assoc, ← C_mul, inv_mul_cancel₀ kernel_nonzero, C_1, one_mul]
  rw [hQ']
  exact Ideal.mul_mem_left _ _ hmem
def extended_ideal_span (P : structure_weighted_generators g M) {m : ℕ} (f : Fin m → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) : Ideal (MvPolynomial P.witt_polynomial_data_index_type ℚ) :=
  Ideal.span (Set.range fun o : Option (Fin m) =>
    o.elim (int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := P.η) σ₀)) fun j => int_to_ring_map ℚ (f j))

theorem main_equivalence_characterization {P : structure_weighted_generators g M} {m : ℕ} (f : Fin m → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hf : ∀ j, f j ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) (h_deformation : ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) (n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ) :
    valuation_bounded_pair_condition P σ₀ n₂ ↔ parity_preserving_map σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → parity_preserving_map σ) ∧
      (product_over_parity_maps M σ₀).1 ≠ 0 ∧ weighted_sum_element_gaussian_theta_transformations M n₂ ≠ 0 ∧
        ∀ x, int_to_ring_map ℚ (polynomial_from_integer_function (η := P.η) n₂) * x ∈ extended_ideal_span P f σ₀ → x ∈ extended_ideal_span P f σ₀ := by
  have aeval_in_ring_2 : ∀ Q : MvPolynomial P.witt_polynomial_data_index_type ℚ, aeval P.eval_map_cyclotomic_quotient_ring_construction Q ∈ P.ring := fun Q => by
    rw [structure_weighted_generators.ring, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨Q, rfl⟩
  set ψ : MvPolynomial P.witt_polynomial_data_index_type ℚ →+* P.ring :=
    (aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_polynomial_data_index_type ℚ →ₐ[ℚ] fraction_ring_of_integral_domain g).toRingHom.codRestrict P.ring aeval_in_ring_2 with h_cod_restrict
  have h_psi_eq : ∀ Q, (ψ Q : fraction_ring_of_integral_domain g) = aeval P.eval_map_cyclotomic_quotient_ring_construction Q := fun Q => rfl
  have hψs : Function.Surjective ψ := by
    intro y
    have hy : (y : fraction_ring_of_integral_domain g) ∈ (aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_polynomial_data_index_type ℚ →ₐ[ℚ] fraction_ring_of_integral_domain g).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact y.2
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨Q, Subtype.ext hQ⟩
  have ht : (ψ (int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := P.η) σ₀)) : fraction_ring_of_integral_domain g) =
      algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1 := by
    rw [h_psi_eq, aeval_split_sum_eval, P.aeval_monomial_product]
  have hc : (ψ (int_to_ring_map ℚ (polynomial_from_integer_function (η := P.η) n₂)) : fraction_ring_of_integral_domain g) =
      algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) := by
    rw [h_psi_eq, aeval_split_sum_eval, P.aeval_polynomial_sum]
  set t := int_to_ring_map ℚ (monomial_product_gaussian_theta_transformations (η := P.η) σ₀) with t_def
  set c := int_to_ring_map ℚ (polynomial_from_integer_function (η := P.η) n₂) with h_c_def_4
  set I := extended_ideal_span P f σ₀ with eq_i_def
  set J : Ideal P.ring := Ideal.span {ψ t} with def_j_eq
  have h_is_integral_10 : t ∈ I := Ideal.subset_span ⟨none, rfl⟩
  have hKI : Ideal.span (Set.range fun j => int_to_ring_map ℚ (f j)) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨some j, rfl⟩)
  set π : MvPolynomial P.witt_polynomial_data_index_type ℚ →+* P.ring ⧸ J := (Ideal.Quotient.mk J).comp ψ with pi_def_eq
  have h_norm_le_add : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hψs
  have hπ : ∀ x, π x = 0 ↔ x ∈ I := by
    intro x
    rw [pi_def_eq, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, def_j_eq, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hψs y
      have h : aeval P.eval_map_cyclotomic_quotient_ring_construction z * aeval P.eval_map_cyclotomic_quotient_ring_construction t = aeval P.eval_map_cyclotomic_quotient_ring_construction x := congrArg Subtype.val hy
      have existence_of_differentiable_determinant_function : x - z * t ∈ Ideal.span (Set.range fun j => int_to_ring_map ℚ (f j)) := by
        refine ideal_membership_via_integer_span P f h_deformation ?_
        rw [map_sub, map_mul, h, sub_self]
      have hsum := I.add_mem (hKI existence_of_differentiable_determinant_function) (I.mul_mem_left z h_is_integral_10)
      rwa [sub_add_cancel] at hsum
    · intro hx
      have hle : I ≤ J.comap ψ := Ideal.span_le.mpr (by
        rintro _ ⟨o, rfl⟩
        cases o with
        | none => exact Ideal.subset_span (Set.mem_singleton _)
        | some j =>
          have h0 : ψ (int_to_ring_map ℚ (f j)) = 0 :=
            Subtype.ext (by rw [h_psi_eq, aeval_split_sum_eval]; exact RingHom.mem_ker.mp (hf j))
          show ψ (int_to_ring_map ℚ (f j)) ∈ J
          rw [h0]
          exact J.zero_mem)
      exact Ideal.mem_span_singleton'.mp (hle hx)
  have hreg : IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) ↔ ∀ x, c * x ∈ I → x ∈ I := by
    have h_quotient_eq_2 : Ideal.Quotient.mk J (ψ c) = π c := rfl
    rw [h_quotient_eq_2]
    constructor
    · intro h x hx
      rw [← hπ] at hx ⊢
      refine h (?_ : π c • π x = π c • 0)
      simp only [smul_eq_mul, mul_zero]
      rw [← map_mul, hx]
    · intro h
      refine fun a b hab => ?_
      obtain ⟨x, rfl⟩ := h_norm_le_add a
      obtain ⟨y, rfl⟩ := h_norm_le_add b
      simp only [smul_eq_mul] at hab
      rw [← map_mul, ← map_mul] at hab
      rw [← sub_eq_zero, ← map_sub, hπ]
      apply h
      rw [← hπ, mul_sub, map_sub, hab, sub_self]
  have cubic_diophantine_bound_for_helper_fn : (∀ x₁ x₂ : P.ring,
      (x₁ : fraction_ring_of_integral_domain g) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1 →
      (x₂ : fraction_ring_of_integral_domain g) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) ↔
        IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) := by
    constructor
    · intro h
      exact h _ _ ht hc
    · intro h x₁ x₂ h₁ h₂
      obtain rfl : x₁ = ψ t := Subtype.ext (h₁.trans ht.symm)
      obtain rfl : x₂ = ψ c := Subtype.ext (h₂.trans hc.symm)
      exact h
  unfold valuation_bounded_pair_condition
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (cubic_diophantine_bound_for_helper_fn.trans hreg))))

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
