module
public import Proofs.bounded_kernel_lift_degree
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype Matrix
open scoped Nat

theorem one_in_span_of_nonvanishing {σ κ : Type} [Fintype σ] (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) : (1 : MvPolynomial σ ℚ) ∈ lifted_ideal ℚ f := by
  have hz : zeroLocus ℂ (lifted_ideal ℚ f) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, hj⟩ := hf x
    apply hj
    have := hx (int_to_ring_map ℚ (f j)) (Ideal.subset_span ⟨j, rfl⟩)
    rwa [int_to_ring_map, ← algebraMap_int_eq, aeval_map_algebraMap] at this
  have h1 : (1 : MvPolynomial σ ℚ) ∈ (lifted_ideal ℚ f).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz]
    simp
  rw [Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1)]
  exact Submodule.mem_top

theorem opaque_property_lift_transfer : lift_preserves_to_bounded_integral_presentation_2 := by
  intro G G' hL hS g σ κ _ _ f hcard hb hf
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp (one_in_span_of_nonvanishing f hf)
  let A : Matrix (Fin 1) κ (MvPolynomial σ ℤ) := Matrix.of fun _ j => f j
  let b : Fin 1 → MvPolynomial σ ℤ := fun _ => 1
  have h_j_bound_2 : choice_admissibility (g + 1) A := ⟨by simp; omega, fun _ j => (bounded_poly_closure_properties_holds σ σ g (g + 1) (f j) 0).1 (Nat.le_succ g) (hb j)⟩
  have h_solution_exists : ∃ x, A.map (int_to_ring_map ℚ) *ᵥ x = int_to_ring_map ℚ ∘ b := by
    refine ⟨c, funext fun _ => ?_⟩
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, A, b, Function.comp_apply, map_one]
    rw [← hc]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨N, x, hN, three_n_le_gn, -, hx⟩ := hS (g + 1) σ (Fin 1) κ A b h_j_bound_2 (fun _ => by simpa using (bounded_poly_closure_properties_holds σ σ (g + 1) (g + 1) 0 0).2.2.2.1 1 Nat.one_le_two_pow) h_solution_exists
  have hmem : ((N : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f) := by
    have h0 := congrFun hx 0
    simp only [mulVec, dotProduct, Matrix.of_apply, A, b, Pi.smul_apply, nsmul_eq_mul, mul_one] at h0
    rw [← h0]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hle : N ≤ G' g := by
    refine hL.le (i := 2) ?_ (by norm_num)
    exact three_n_le_gn.trans (hL.1.apply_G_le_next_iterate (i := 1) (hL.1.iterate_G_sum_bound 1 g))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hle
  rw [hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hmem

end bounded_height_framework.bounded_integral_presentation
