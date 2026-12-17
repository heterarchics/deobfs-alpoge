import Proofs.irreducibility_degree_bounds
import Proofs.charpoly_module_invariant

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial
open bounded_height_framework.D hiding polynomial_system_hypotheses cost_structure ceiling_quotient_formula arithmetic_expression_p_a_N closure_properties_root_height_bounds_3 nondivisibility_under_bound matrix_column_space existence_with_degree_constraints nonvanishing_factorization coefficient_congruence_refinement module_rank_lower_bound_main_theorem

theorem module_rank_lower_bound_main_theorem : matrix_column_space := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hR⟩ := hA.R
  have hprime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.irreducible_of_monic_mod_maximal
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hprime
  let A_j_is_valid_bound := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis A_j_is_valid_bound
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis A_j_is_valid_bound
  set x : AdjoinRoot G := AdjoinRoot.mk G (derivative G ^ p) with h_x_def
  set y : AdjoinRoot G := AdjoinRoot.mk G (coeff_derivative_sum G ^ p) with h_y_def_2
  set w : AdjoinRoot G := AdjoinRoot.mk G ((u * derivative G + v * coeff_derivative_sum G) ^ p) with h_w_def_2
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * coeff_derivative_sum G)) with mobius_periodicity_diff
  have hw : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [h_w_def_2, h_x_def, h_y_def_2, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have h_ne_zero_right : Δ ≠ 0 := by
    intro h
    have := hA.degree_bound_from_conditions
    rw [h, natDegree_zero] at this
    omega
  have phi_zero : Φ ≠ 0 := by
    intro h
    have := hR Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [h_x_def, map_pow, map_pow, ← hA.norm]
  have norm_sq_bound : Algebra.norm K[X] w = Φ ^ p := by rw [h_w_def_2, map_pow, map_pow]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnx
    exact pow_ne_zero _ h_ne_zero_right hnx.symm
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at norm_sq_bound
    exact pow_ne_zero _ phi_zero norm_sq_bound.symm
  obtain ⟨hfx, h_witness_61⟩ := charpoly_associated_to_norm_KX (K := K) A_j_is_valid_bound hx0
  obtain ⟨hfw, h_charpoly_result⟩ := charpoly_associated_to_norm_KX (K := K) A_j_is_valid_bound hw0
  set J := Ideal.span {x, w} with def_j_eq
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have h_pos_weight : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) := finite_quotient_of_ideal_inclusion hxJ
  have charpoly_dvd_delta_pow : (multiplication_by_X_endomorphism K (AdjoinRoot G ⧸ J)).charpoly ∣ Δ ^ p :=
    (charpoly_divisibility_ideal_inclusion hxJ).trans (hnx ▸ h_witness_61.dvd)
  have h_charpoly_dvd : (multiplication_by_X_endomorphism K (AdjoinRoot G ⧸ J)).charpoly ∣ Φ ^ p :=
    (charpoly_divisibility_ideal_inclusion h_pos_weight).trans (norm_sq_bound ▸ h_charpoly_result.dvd)
  set γ := gcd Δ Φ with h_gcd_def
  have h_diag_bound : γ ≠ 0 := fun h => h_ne_zero_right ((gcd_eq_zero_iff Δ Φ).mp h).1
  have hcop : IsCoprime (Δ / γ) (Φ / γ) := isCoprime_div_gcd_div_gcd phi_zero
  obtain ⟨α, β, hαβ⟩ := hcop.pow (m := p) (n := p)
  have h_delta_bound : Δ = γ * (Δ / γ) := (EuclideanDomain.mul_div_cancel' h_diag_bound (gcd_dvd_left Δ Φ)).symm
  have h_phi_prop : Φ = γ * (Φ / γ) := (EuclideanDomain.mul_div_cancel' h_diag_bound (gcd_dvd_right Δ Φ)).symm
  have v_le_bound_expr : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    set D := Δ / γ
    set F := Φ / γ
    rw [h_delta_bound, h_phi_prop]
    linear_combination (-(γ ^ p)) * hαβ
  have h_charpoly_divides : (multiplication_by_X_endomorphism K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    v_le_bound_expr ▸ dvd_add (dvd_mul_of_dvd_right charpoly_dvd_delta_pow α) (dvd_mul_of_dvd_right h_charpoly_dvd β)
  have hM : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (multiplication_by_X_endomorphism K _), ← natDegree_pow]
    exact natDegree_le_of_dvd h_charpoly_divides (pow_ne_zero _ h_diag_bound)
  have h_degree_bound_21 : γ.natDegree + N < Δ.natDegree := by
    exact hR γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (multiplication_by_X_endomorphism K _), ← natDegree_pow, ← hnx]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated h_witness_61)
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y) with hessian_def
  let phi_is_nonzero : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have existence_of_differentiable_determinant_function : J.restrictScalars K ≤ LinearMap.ker phi_is_nonzero := by
    intro z hz
    obtain ⟨α', β', rfl⟩ := Ideal.mem_span_pair.mp hz
    rw [LinearMap.mem_ker]
    have hx : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    show Submodule.mkQ _ (Ideal.Quotient.mk (Ideal.span {x}) (α' * x + β' * w)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Ideal.Quotient.mk _ (β' * AdjoinRoot.mk G (v ^ p)), ?_⟩
    rw [LinearMap.mulLeft_apply, hw]
    simp only [map_add, map_mul, hx]
    ring
  let φ : (AdjoinRoot G ⧸ J) →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (J.restrictScalars K).liftQ phi_is_nonzero existence_of_differentiable_determinant_function ∘ₗ (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have h_finrank_le := LinearMap.finrank_le_finrank_of_surjective hφ
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [hQ] at hsum
  have h1 : p * (γ.natDegree + (N + 1)) ≤ p * Δ.natDegree := Nat.mul_le_mul_left p (by omega)
  rw [mul_add] at h1
  show p * (N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

end bounded_height_framework.irreducibility_height_bounds
