module
public import Proofs.torsion_height_sign_consistency

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

open Polynomial

private theorem homogenization_continuous (P : ℂ[X][X]) :
    Continuous fun p : ℂ × ℂ =>
      ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval p.1 * p.2 ^ (P.natDegree - k) :=
  continuous_finsetSum _ fun k _ =>
    ((P.coeff k).continuous.comp continuous_fst).mul (continuous_snd.pow _)

private theorem homogenization_at_zero (P : ℂ[X][X]) (y : ℂ) :
    ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval y * (0 : ℂ) ^ (P.natDegree - k) =
      P.leadingCoeff.eval y := by
  rw [Finset.sum_eq_single P.natDegree]
  · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
  · intro k hk kernel_nonzero
    have hpos : 0 < P.natDegree - k := by
      have := Finset.mem_range.mp hk
      omega
    simp [zero_pow hpos.ne']
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem homogenization_eval_factorization (P : ℂ[X][X]) (y u : ℂ) (hu : u ≠ 0) :
    (P.map (evalRingHom y)).eval u = u ^ P.natDegree *
      ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval y * u⁻¹ ^ (P.natDegree - k) := by
  rw [eval_map, eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coe_evalRingHom]
  calc (P.coeff k).eval y * u ^ k
      = (P.coeff k).eval y *
          (u ^ k * (u ^ (P.natDegree - k) * u⁻¹ ^ (P.natDegree - k))) := by
        rw [← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]
    _ = u ^ P.natDegree * ((P.coeff k).eval y * u⁻¹ ^ (P.natDegree - k)) := by
        rw [← mul_assoc (u ^ k), ← pow_add, Nat.add_sub_cancel' hk']
        ring

theorem determinant_leading_coefficient_limit : determinant_leading_coefficient_limit_2 := by
  intro ι _ _ A y₀ h
  by_contra kernel_nonzero
  set P := char_poly_of_matrix A
  have hcont := (homogenization_continuous P).continuousAt (x := (y₀, (0 : ℂ)))
  have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hmem : ∑ k ∈ Finset.range (P.natDegree + 1),
      (P.coeff k).eval y₀ * (0 : ℂ) ^ (P.natDegree - k) ∈ ({0}ᶜ : Set ℂ) := by
    rw [homogenization_at_zero]
    exact kernel_nonzero
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont (hopen.mem_nhds hmem))
  obtain ⟨u, y, hu, hy, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := h δ hδ (2 / δ)
  have u_pos_at_places : 0 < 2 / δ := by positivity
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hu
    linarith
  have hinv : ‖u⁻¹‖ < δ := by
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    rw [norm_inv, inv_lt_comm₀ hpos hδ]
    have : δ⁻¹ < 2 / δ := by
      rw [div_eq_mul_inv]
      linarith [inv_pos.mpr hδ]
    linarith
  have hd : dist (y, u⁻¹) (y₀, (0 : ℂ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
    exact ⟨hy, hinv⟩
  have hne' := hball hd
  rw [homogenization_eval_factorization P y u hu0] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact hne' ((mul_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials).resolve_left (pow_ne_zero _ hu0))

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
