module
public import Proofs.cyclotomic_integrality
public import Proofs.parity_map_radical_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

namespace structure_weighted_generators

variable (P : structure_weighted_generators g M)

private theorem ideal_nat_scalar_multiple {σ : Type*} {I : Ideal (MvPolynomial σ ℤ)} {a : ℕ} (b : ℕ)
    {x : MvPolynomial σ ℤ} (hx : C (a : ℤ) * x ∈ I) : C ((a * b : ℕ) : ℤ) * x ∈ I := by
  have h : C ((a * b : ℕ) : ℤ) * x = C (b : ℤ) * (C (a : ℤ) * x) := by
    rw [Nat.cast_mul, C_mul]
    ring
  rw [h]
  exact I.mul_mem_left _ hx

private theorem radical_ideal_scalar_lift {α : Type*} (F : α → generated_subalgebra_closure g M) {c : ℕ} (hc : 0 < c)
    (W : α → MvPolynomial P.witt_eval2_map_commute ℤ)
    (hW : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (F f).1)
    {y : generated_subalgebra_closure g M} (hy : y ∈ (Ideal.span (Set.range F)).radical) {q : MvPolynomial P.witt_eval2_map_commute ℤ}
    (hq : aeval P.eval_map_cyclotomic_quotient_ring_construction q = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) y.1) :
    ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * q ∈ (P.invariant_subspace_under_lie_action ⊔ Ideal.span (Set.range W)).radical := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨a, ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hm
  choose n G hn hG using fun i => P.aeval_surjective (a i).2
  set L : ℕ := ∏ i ∈ a.support, n i with hessian_def
  have hL : 0 < L := Finset.prod_pos fun i _ => hn i
  set H : α → MvPolynomial P.witt_eval2_map_commute ℤ := fun i => C ((L / n i : ℕ) : ℤ) * G i with h_height_def
  have hH : ∀ i ∈ a.support, aeval P.eval_map_cyclotomic_quotient_ring_construction (H i) =
      L * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (a i).1 := by
    intro i hi
    have hdvd : n i ∣ L := Finset.dvd_prod_of_mem n hi
    simp only [h_height_def, map_mul, map_natCast, hG]
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  let φ : generated_subalgebra_closure g M →+* fraction_ring_of_integral_domain g :=
    (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)).comp (generated_subalgebra_closure g M).val.toRingHom
  have hφ : ∀ z : generated_subalgebra_closure g M, φ z = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) z.1 := fun _ => rfl
  have hsum : φ (y ^ m) = ∑ i ∈ a.support, φ (a i) * φ (F i) := by
    rw [← ha, Finsupp.sum, map_sum]
    simp only [map_mul]
  set Q : MvPolynomial P.witt_eval2_map_commute ℤ :=
    C ((c * L : ℕ) : ℤ) * q ^ m - ∑ i ∈ a.support, H i * W i with q_zero_eq
  have hQ : Q ∈ P.invariant_subspace_under_lie_action := by
    change Q ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    have e1 : aeval P.eval_map_cyclotomic_quotient_ring_construction (∑ i ∈ a.support, H i * W i) =
        ∑ i ∈ a.support, (c * L : fraction_ring_of_integral_domain g) * (φ (a i) * φ (F i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, hH i hi, hW i, ← hφ, ← hφ]
      ring
    rw [q_zero_eq, map_sub, e1, ← Finset.mul_sum, ← hsum, map_mul, map_pow, hq, ← hφ, map_pow]
    simp only [map_mul, map_natCast, Nat.cast_mul]
    ring
  refine ⟨c * L, Nat.mul_pos hc hL, m + 1, ?_⟩
  have hmem : C ((c * L : ℕ) : ℤ) * q ^ m ∈ P.invariant_subspace_under_lie_action ⊔ Ideal.span (Set.range W) := by
    have h : C ((c * L : ℕ) : ℤ) * q ^ m = Q + ∑ i ∈ a.support, H i * W i := by
      rw [q_zero_eq, sub_add_cancel]
    rw [h]
    refine Ideal.add_mem _ (Ideal.mem_sup_left hQ) (Ideal.sum_mem _ fun i _ => ?_)
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have h : (C ((c * L : ℕ) : ℤ) * q) ^ (m + 1) =
      (C ((c * L : ℕ) : ℤ) ^ m * q) * (C ((c * L : ℕ) : ℤ) * q ^ m) := by
    ring
  rw [h]
  exact Ideal.mul_mem_left _ _ hmem

theorem uniform_integer_multiplication_in_radical (delta_bound_hypothesis : ideal_radical_nonvanishing g M) {c : ℕ} (hc : 0 < c)
    (W : Frame g M → MvPolynomial P.witt_eval2_map_commute ℤ)
    (hW : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f))
    (D : (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial P.witt_eval2_map_commute ℤ)
    (hD : ∀ E, aeval P.eval_map_cyclotomic_quotient_ring_construction (D E) = c * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.witt_eval2_map_commute ℤ)
    (hch : ∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ,
      (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
        aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n)) :
    ∃ N : ℕ, 0 < N ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.invariant_subspace_under_lie_action ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.invariant_subspace_under_lie_action ⊔ Ideal.span (Set.range D)).radical := by
  classical
  choose n hn hnq using hch
  let y : Fin r → generated_subalgebra_closure g M := fun k => ∑ σ, (n k σ : generated_subalgebra_closure g M) * product_over_parity_maps M σ
  have hy : ∀ k, aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (y k).1 := by
    intro k
    rw [hnq k, weighted_sum_element_gaussian_theta_transformations]
    congr 1
    simp [y]
  have hmem : ∀ k (S : Set (generated_subalgebra_closure g M)),
      (∀ σ, parity_preserving_map σ → product_over_parity_maps M σ ∈ (Ideal.span S).radical) →
        y k ∈ (Ideal.span S).radical := by
    intro k S hS
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases h0 : n k σ = 0
    · simp [h0]
    · exact Ideal.mul_mem_left _ _ (hS σ (hn k σ h0))
  have monic_mapped : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.invariant_subspace_under_lie_action ⊔ Ideal.span (Set.range W)).radical :=
    fun k => P.radical_ideal_scalar_lift (fun f => ⟨frame_polynomial_gaussian_theta_transformations M f, frame_product_in_lattice M f⟩) hc W hW
      (hmem k _ fun σ hσ => (delta_bound_hypothesis.1 σ hσ).1) (hy k)
  have mul_ineq : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.invariant_subspace_under_lie_action ⊔ Ideal.span (Set.range D)).radical :=
    fun k => P.radical_ideal_scalar_lift (fun E => ⟨frame_determinant_element M E, multi_eisenstein_in_lattice M E⟩) hc D hD
      (hmem k _ fun σ hσ => (delta_bound_hypothesis.1 σ hσ).2) (hy k)
  choose cross_ratio_def h_cross_ratio_2 cross_ratio_witness using monic_mapped
  choose number_field_height_bounds_2 h_nonneg_product_13 h_second_8 using mul_ineq
  refine ⟨∏ k, cross_ratio_def k * number_field_height_bounds_2 k, Finset.prod_pos fun k _ => Nat.mul_pos (h_cross_ratio_2 k) (h_nonneg_product_13 k), fun k => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun k => cross_ratio_def k * number_field_height_bounds_2 k) (Finset.mem_univ k)
  constructor
  · have h := ideal_nat_scalar_multiple (number_field_height_bounds_2 k * e) (cross_ratio_witness k)
    rwa [← mul_assoc, ← he] at h
  · have h := ideal_nat_scalar_multiple (cross_ratio_def k * e) (h_second_8 k)
    rwa [← mul_assoc, mul_comm (number_field_height_bounds_2 k), ← he] at h

end structure_weighted_generators

end bounded_height_framework_2.gaussian_theta_transformations
