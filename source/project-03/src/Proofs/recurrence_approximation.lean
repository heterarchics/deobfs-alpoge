import Proofs.poly_recurrence_number_field

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem linear_recurrence_decomposition {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : bounded_nonzero_poly_sequence k H a u) :
    ∃ (n : ℕ) (γ : Fin n → ℂ) (μ : Fin n → ℕ) (R : Fin n → ℂ[X]) (π : Equiv.Perm (Fin n)),
      Function.Injective γ ∧ (∀ i, γ i ≠ 0) ∧ ∑ i, μ i = k ∧ (∀ i, (R i).natDegree < μ i) ∧
      (∀ m, (u m : ℂ) = weighted_polynomial_eval_sum γ R m) ∧
      (∀ i, γ (π i) = starRingEnd ℂ (γ i) ∧ R (π i) = (R i).map (starRingEnd ℂ)) ∧
      ∀ i j, (∃ M : ℕ, 0 < M ∧ (γ i / γ j) ^ M = 1) → (γ i / γ j) ^ double_factorial_bound_height_and_lattice_definitions k = 1 := by
  classical
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, total_coeff_degree, hστ, hinj, kernel_nonzero, -, hμ, -, h_tau_ne_zero_2, hD, -, h_find_spec_2, -,
    hPe⟩ := existence_number_field_decomposition hu
  have unitary_from_special : σ D ≠ 0 := (map_ne_zero σ).2 hD
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin n → ℂ, ∀ i, γ i = σ (α i) := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin n → ℂ[X], ∀ i, R i = C (σ D)⁻¹ * (P i).map σ := ⟨_, fun _ => rfl⟩
  have h_injective_10 : Function.Injective γ := fun i j h => hinj (σ.injective (by rw [← hγ, ← hγ, h]))
  have pair_snd : ∀ i, γ i ≠ 0 := fun i => by rw [hγ]; exact (map_ne_zero σ).2 (kernel_nonzero i)
  have h_sign_order_bounds : ∀ i, (R i).natDegree < μ i := fun i => by
    rw [hR]
    exact (natDegree_C_mul_le _ _).trans_lt (natDegree_map_le.trans_lt (h_find_spec_2 i))
  have group_convolution_form : ∀ m, (u m : ℂ) = weighted_polynomial_eval_sum γ R m := by
    intro m
    have hσ := congrArg σ (hPe m)
    rw [map_mul, map_intCast, ring_hom_commutes_with_weighted_polynomial_eval_sum] at hσ
    unfold weighted_polynomial_eval_sum at hσ ⊢
    simp only [hγ, hR, eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← hσ, ← mul_assoc, inv_mul_cancel₀ unitary_from_special, one_mul]
  choose h_witness_29 h_choice_4 h_chosen using h_tau_ne_zero_2
  have tau_in_coset : ∀ x, τ (τ x) = x := fun x => σ.injective (by rw [hστ, hστ]; simp)
  have hinv : Function.Involutive h_witness_29 := fun i => hinj (by rw [h_choice_4, h_choice_4, tau_in_coset])
  let π := Function.Involutive.toPerm h_witness_29 hinv
  have h_pi_product_ne_zero : ∀ i, π (π i) = i := hinv
  have h_rewrite_4 : ∀ i, γ (π i) = starRingEnd ℂ (γ i) := fun i => by
    rw [hγ, hγ]
    change σ (α (h_witness_29 i)) = _
    rw [h_choice_4, hστ]
  have eval_sum_eq_2 : ∀ m, (u m : ℂ) = weighted_polynomial_eval_sum γ (fun i => (R (π i)).map (starRingEnd ℂ)) m := by
    intro m
    have h := congrArg (starRingEnd ℂ) (group_convolution_form m)
    rw [map_intCast, ring_hom_commutes_with_weighted_polynomial_eval_sum] at h
    rw [h]
    unfold weighted_polynomial_eval_sum
    refine Fintype.sum_equiv π _ _ fun i => ?_
    simp only [h_pi_product_ne_zero, h_rewrite_4]
  have h_homogeneous_in_set := polynomial_vandermonde_uniqueness_instance ℂ k n γ (fun i => R i - (R (π i)).map (starRingEnd ℂ))
    h_injective_10 pair_snd (by
      rw [← hμ]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := h_sign_order_bounds i
      have h2 := h_sign_order_bounds (π i)
      have h3 : μ (π i) = μ i := h_chosen i
      have h4 := natDegree_sub_le (R i) ((R (π i)).map (starRingEnd ℂ))
      have h5 : ((R (π i)).map (starRingEnd ℂ)).natDegree ≤ (R (π i)).natDegree :=
        natDegree_map_le
      omega)
    (fun m _ => by
      have h1 := group_convolution_form m
      have h2 := eval_sum_eq_2 m
      unfold weighted_polynomial_eval_sum at h1 h2 ⊢
      simp only [eval_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← h1, ← h2, sub_self])
  refine ⟨n, γ, μ, R, π, h_injective_10, pair_snd, hμ, h_sign_order_bounds, group_convolution_form, fun i => ⟨h_rewrite_4 i, ?_⟩, ?_⟩
  · have h := h_homogeneous_in_set (π i)
    simp only [h_pi_product_ne_zero] at h
    exact sub_eq_zero.1 h
  · rintro i j ⟨M, hM, h⟩
    have hζ : (α i / α j) ^ double_factorial_bound_height_and_lattice_definitions k = 1 := root_of_unity_order_divides_factorial total_coeff_degree
      ⟨M, hM, σ.injective (by rw [map_pow, map_div₀, map_one, ← hγ, ← hγ, h])⟩
    rw [hγ, hγ, ← map_div₀, ← map_pow, hζ, map_one]


theorem recurrence_height_bound {u : ℕ → ℤ} {n k L : ℕ} {γ : Fin n → ℂ} {μ : Fin n → ℕ}
    {R : Fin n → ℂ[X]} (π : Equiv.Perm (Fin n)) (hinj : Function.Injective γ)
    (kernel_nonzero : ∀ i, γ i ≠ 0) (hμ : ∑ i, μ i = k) (hR : ∀ i, (R i).natDegree < μ i)
    (hu : ∀ m, (u m : ℂ) = weighted_polynomial_eval_sum γ R m)
    (hπ : ∀ i, γ (π i) = starRingEnd ℂ (γ i) ∧ R (π i) = (R i).map (starRingEnd ℂ)) (hL : 0 < L)
    (bounded_integral_power_and_root : ∀ i j, (∃ M : ℕ, 0 < M ∧ (γ i / γ j) ^ M = 1) → (γ i / γ j) ^ L = 1) (r : ℕ) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u L r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ multiplicative_independence_height_and_lattice_definitions β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ) := by
  classical
  set q : ℂ[X] := C (L : ℂ) * X + C (r : ℂ) with hq
  let G : ℂ → ℂ[X] := fun b =>
    ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), C (γ i ^ r) * (R i).comp q
  let B : Finset ℂ := (Finset.univ.image fun i => γ i ^ L).filter fun b => G b ≠ 0
  let e := B.equivFin.symm
  have h_bound_ge : ∀ b ∈ B, G b ≠ 0 := fun b hb => (Finset.mem_filter.1 hb).2
  have h_exists_b : ∀ b ∈ B, ∃ i, γ i ^ L = b := fun b hb => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hb).1
    exact ⟨i, hi⟩
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), γ i ^ L ∈ Finset.univ.image fun i => γ i ^ L :=
    fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have fiber_product_construction : ∀ m : ℕ, (u (L * m + r) : ℂ) = ∑ b ∈ B, (G b).eval (m : ℂ) * b ^ m := by
    intro m
    have log_height_bound_2 : ∀ i, (R i).eval ((L * m + r : ℕ) : ℂ) * γ i ^ (L * m + r) =
        (C (γ i ^ r) * (R i).comp q).eval (m : ℂ) * (γ i ^ L) ^ m := by
      intro i
      have pair_fst_arg : ((L * m + r : ℕ) : ℂ) = (L : ℂ) * m + r := by push_cast; ring
      rw [pair_fst_arg, eval_mul, eval_C, eval_comp, hq, eval_add, eval_mul, eval_C, eval_C, eval_X,
        pow_add, pow_mul]
      ring
    have last_component_2 : ∀ b, ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b),
        (C (γ i ^ r) * (R i).comp q).eval (m : ℂ) * (γ i ^ L) ^ m = (G b).eval (m : ℂ) * b ^ m := by
      intro b
      rw [eval_finsetSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    calc (u (L * m + r) : ℂ) = ∑ i, (C (γ i ^ r) * (R i).comp q).eval (m : ℂ) * (γ i ^ L) ^ m := by
          rw [hu]; unfold weighted_polynomial_eval_sum; exact Finset.sum_congr rfl fun i _ => log_height_bound_2 i
      _ = ∑ b ∈ Finset.univ.image (fun i => γ i ^ L), (G b).eval (m : ℂ) * b ^ m := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          exact Finset.sum_congr rfl fun b _ => last_component_2 b
      _ = ∑ b ∈ B, (G b).eval (m : ℂ) * b ^ m := by
          refine (Finset.sum_filter_of_ne fun b _ hb => ?_).symm
          intro h0
          apply hb
          rw [h0, eval_zero, zero_mul]
  have total_coeff_degree : ∀ b ∈ B,
      (G b).natDegree + 1 ≤ ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ i := by
    intro b hb
    obtain ⟨i₀, hi₀⟩ := h_exists_b b hb
    have hle : ∀ i ∈ Finset.univ.filter (fun i => γ i ^ L = b),
        μ i ≤ ∑ j ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ j :=
      fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have integral_valued_implies_bounded_denominator : q.natDegree ≤ 1 := natDegree_linear_le
    have hG : (G b).natDegree ≤ (∑ j ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ j) - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      have h1 := natDegree_C_mul_le (γ i ^ r) ((R i).comp q)
      have h2 : ((R i).comp q).natDegree ≤ (R i).natDegree :=
        natDegree_comp_le.trans ((Nat.mul_le_mul_left _ integral_valued_implies_bounded_denominator).trans (by rw [mul_one]))
      have h3 := hR i
      have h4 := hle i hi
      omega
    have h5 := hle i₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩)
    have reduction_coordinate_height_dichotomy := hR i₀
    omega
  have hqc : q.map (starRingEnd ℂ) = q := by
    rw [hq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      map_natCast, Polynomial.map_natCast]
  have star_ring_commutes : ∀ b, G (starRingEnd ℂ b) = (G b).map (starRingEnd ℂ) := by
    intro b
    change (∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = starRingEnd ℂ b),
      C (γ i ^ r) * (R i).comp q) = (∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b),
        C (γ i ^ r) * (R i).comp q).map (starRingEnd ℂ)
    rw [Polynomial.map_sum]
    symm
    refine Finset.sum_equiv π (fun i => ?_) (fun i _ => ?_)
    · rw [Finset.mem_filter, Finset.mem_filter, (hπ i).1, ← map_pow]
      simp only [Finset.mem_univ, true_and]
      exact ((starRingEnd ℂ).injective.eq_iff).symm
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hqc, (hπ i).1, (hπ i).2,
        map_pow]
  have h_beta : ∀ t, (e t : ℂ) ≠ 0 := fun t => by
    obtain ⟨i, hi⟩ := h_exists_b _ (e t).2
    rw [← hi]
    exact pow_ne_zero _ (kernel_nonzero i)
  refine ⟨B.card, fun t => (e t : ℂ), fun t => G (e t),
    ⟨fun t t' h => e.injective (Subtype.ext h), h_beta, fun t => h_bound_ge _ (e t).2, fun m => ?_⟩,
    ?_, ⟨h_beta, fun t t' htt' M hM h => htt' ?_⟩, fun t => ?_⟩
  · rw [fiber_product_construction m]
    unfold weighted_polynomial_eval_sum
    exact (Finset.sum_coe_sort B fun b => (G b).eval (m : ℂ) * b ^ m).symm.trans
      (Equiv.sum_comp e (fun b : B => (G b).eval (m : ℂ) * (b : ℂ) ^ m)).symm
  · calc ∑ t, ((G (e t)).natDegree + 1) = ∑ b ∈ B, ((G b).natDegree + 1) :=
          (Equiv.sum_comp e (fun b : B => (G b).natDegree + 1)).trans
            (Finset.sum_coe_sort B fun b => (G b).natDegree + 1)
      _ ≤ ∑ b ∈ B, ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ i := Finset.sum_le_sum total_coeff_degree
      _ ≤ ∑ b ∈ Finset.univ.image (fun i => γ i ^ L),
            ∑ i ∈ Finset.univ.filter (fun i => γ i ^ L = b), μ i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = k := by rw [Finset.sum_fiberwise_of_maps_to hmaps, hμ]
  · obtain ⟨i, hi⟩ := h_exists_b _ (e t).2
    obtain ⟨j, hj⟩ := h_exists_b _ (e t').2
    have h' : (γ i / γ j) ^ (L * M) = 1 := by
      simp only at h
      rw [pow_mul, div_pow, hi, hj, h]
    have h1 := bounded_integral_power_and_root i j ⟨L * M, Nat.mul_pos hL hM, h'⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (kernel_nonzero j)), hi, hj] at h1
    exact e.injective (Subtype.ext h1)
  · obtain ⟨i, hi⟩ := h_exists_b _ (e t).2
    have hmem : starRingEnd ℂ (e t : ℂ) ∈ B := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨π i, Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [(hπ i).1, ← map_pow, hi]
      · rw [star_ring_commutes]
        exact (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).2 (h_bound_ge _ (e t).2)
    refine ⟨e.symm ⟨_, hmem⟩, by simp, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact star_ring_commutes _

theorem complex_approximation_conjugate_symmetry_main : complex_approximation_with_conjugate_symmetry := by
  intro k H a u hu r _
  obtain ⟨n, γ, μ, R, π, hinj, kernel_nonzero, hμ, hR, group_convolution_form, hπ, bounded_integral_power_and_root⟩ := linear_recurrence_decomposition hu
  exact recurrence_height_bound π hinj kernel_nonzero hμ hR group_convolution_form hπ (Nat.factorial_pos _) bounded_integral_power_and_root r

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
