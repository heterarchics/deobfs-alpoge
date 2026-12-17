import Proofs.integer_kernel_decomposition
import Proofs.lattice_point_approximation

namespace bounded_height_framework_2.algebraic_number_theory_minkowski

open Matrix Submodule
open scoped InnerProductSpace

private lemma inner_product_as_dot_product {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (g : Fin N → ℝ) :
    ⟪y, WithLp.toLp 2 g⟫_ℝ = ∑ j, y j * g j := by
  simp [PiLp.inner_apply, mul_comm]

private lemma integer_span_preserved_under_embedding {N n : ℕ} (b : Fin n → Fin N → ℤ) (k : Fin N → ℤ)
    (hk : k ∈ span ℤ (Set.range b)) :
    WithLp.toLp 2 (fun j => (k j : ℝ)) ∈
      span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))) := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hk
  have h : WithLp.toLp 2 (fun j => (((∑ i, c i • b i) j : ℤ) : ℝ)) =
      ∑ i, c i • WithLp.toLp 2 (fun j => (b i j : ℝ)) := by
    ext j
    simp [Finset.sum_apply]
  rw [h]
  exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _

private lemma kernel_vector_is_zero (hD : rational_functional_integer_representative_algebraic_number_theory_minkowski_3) (hR : real_row_space_decomposition_algebraic_number_theory_minkowski_3)
    {d N n : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) (b : Fin n → Fin N → ℤ)
    (bm_def : ∀ i, M.mulVec (b i) = 0)
    (h_in_span_5 : ∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ span ℤ (Set.range b))
    (h_ceil_bound_3 : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      x ∈ span ℝ (Set.range fun i j => (b i j : ℝ)))
    (ε : ℝ)
    (H : ∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) →
      ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0)
    (y : EuclideanSpace ℝ (Fin N))
    (hy : y ∈ span ℝ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))))
    (h_matrix_identity_2 : integer_inner_product (span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ)))) y)
    (h_j_bound_4 : ‖y‖ < ε) : y = 0 := by
  have hint : ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m := by
    intro k hk
    obtain ⟨m, hm⟩ := h_matrix_identity_2 _ (integer_span_preserved_under_embedding b k (h_in_span_5 k hk))
    exact ⟨m, by rw [← hm, inner_product_as_dot_product]⟩
  obtain ⟨ξ, hξ⟩ := hD d N M (fun j => y j) hint
  have hb : ∀ i, ∑ j, ((ξ j : ℝ) - y j) * (b i j : ℝ) = 0 := by
    intro i
    have h := hξ (b i) (bm_def i)
    simp only [sub_mul, Finset.sum_sub_distrib, h]
    push_cast
    ring
  have h_trace_zero : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      ∑ j, ((ξ j : ℝ) - y j) * x j = 0 := by
    intro x hx
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 (h_ceil_bound_3 x hx)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrArg (t i * ·) (hb i)
    simp only [mul_zero, Finset.mul_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨c, hc⟩ := hR d N M _ h_trace_zero
  have xi_ne_zero := H ξ c fun j => by
    rw [← hc j, sub_sub_cancel]
    exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y j)).trans h_j_bound_4.le
  have hyb : ∀ i, ⟪y, WithLp.toLp 2 (fun j => (b i j : ℝ))⟫_ℝ = 0 := by
    intro i
    rw [inner_product_as_dot_product, hξ (b i) (bm_def i)]
    have h := xi_ne_zero (b i) (bm_def i)
    simp only [dotProduct] at h
    exact_mod_cast h
  obtain ⟨s, hs⟩ := (mem_span_range_iff_exists_fun ℝ).1 hy
  have h_eval_pair : ⟪y, y⟫_ℝ = 0 := by
    nth_rewrite 2 [← hs]
    simp [inner_sum, inner_smul_right, hyb]
  exact inner_self_eq_zero.1 h_eval_pair

theorem combined_kernel_implies_integer_approximation : combined_kernel_implication := by
  intro hB hD hR d N M ε hε H x hx
  obtain ⟨n, b, hli, bm_def, h_in_span_5, h_ceil_bound_3⟩ := hB d N M
  set factorial_bound_le : Fin n → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))
    with h_b_le_e
  have h_lin_indep_3 : LinearIndependent ℝ factorial_bound_le :=
    hli.map' (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have hρ : ∀ y ∈ span ℝ (Set.range factorial_bound_le), y ≠ 0 →
      integer_inner_product (span ℤ (Set.range factorial_bound_le)) y → 1 ≤ (1 / ε) * ‖y‖ := by
    intro y hy hy0 h_matrix_identity_2
    rw [one_div, inv_mul_eq_div, one_le_div hε]
    by_contra hlt
    exact hy0 (kernel_vector_is_zero hD hR M b bm_def h_in_span_5 h_ceil_bound_3 ε H y hy h_matrix_identity_2 (not_le.1 hlt))
  have hmem : WithLp.toLp 2 x ∈ span ℝ (Set.range factorial_bound_le) := by
    obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun ℝ).1 (h_ceil_bound_3 x hx)
    refine (mem_span_range_iff_exists_fun ℝ).2 ⟨t, ?_⟩
    rw [← ht]
    ext j
    simp [h_b_le_e, Finset.sum_apply]
  obtain ⟨u, hu, hxu⟩ := approximation_by_lattice_point factorial_bound_le h_lin_indep_3 (1 / ε) hρ _ hmem
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hu
  have hnN : n ≤ N := by simpa using h_lin_indep_3.fintype_card_le_finrank
  refine ⟨∑ i, c i • b i, ?_, fun j => ?_⟩
  · rw [mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mulVec_smul, bm_def i, smul_zero]
  · have hj : x j - (((∑ i, c i • b i) j : ℤ) : ℝ) = (WithLp.toLp 2 x - u) j := by
      rw [← hc]
      simp [h_b_le_e, Finset.sum_apply]
    have hsq : √(n : ℝ) ≤ N := by
      rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast Nat.pow_le_pow_left hnN 2 |>.trans' (Nat.le_self_pow two_ne_zero n)
    have n_le_n : (n : ℝ) ≤ N := by exact_mod_cast hnN
    rw [hj]
    calc |(WithLp.toLp 2 x - u) j| = ‖(WithLp.toLp 2 x - u) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖WithLp.toLp 2 x - u‖ := PiLp.norm_apply_le _ j
      _ ≤ n * √n * (1 / ε) / 2 := hxu
      _ ≤ N * N * (1 / ε) / 2 := by gcongr
      _ ≤ (N : ℝ) ^ 2 / ε := by
        have : (0 : ℝ) ≤ (N : ℝ) ^ 2 / ε := by positivity
        rw [show (N : ℝ) * N * (1 / ε) / 2 = (N : ℝ) ^ 2 / ε / 2 by ring]
        linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski
