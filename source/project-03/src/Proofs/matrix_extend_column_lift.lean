module
public import Proofs.bounded_kernel_lift_degree
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype Matrix
open scoped Nat

def matrix_extend_with_column_vector {R μ ι κ : Type} [Zero R] [DecidableEq μ] (A : Matrix μ ι R) (f : κ → R) :
    Matrix μ (ι ⊕ μ × κ) R :=
  Matrix.of fun m s => Sum.elim (fun i => A m i) (fun p => if m = p.1 then f p.2 else 0) s

theorem matrix_extend_commutes_with_ring_map {R S μ ι κ : Type} [CommRing R] [CommRing S] [DecidableEq μ] (ρ : R →+* S)
    (A : Matrix μ ι R) (f : κ → R) : (matrix_extend_with_column_vector A f).map ρ = matrix_extend_with_column_vector (A.map ρ) (ρ ∘ f) := by
  ext m s
  cases s with
  | inl i => simp [matrix_extend_with_column_vector]
  | inr p => by_cases h : m = p.1 <;> simp [matrix_extend_with_column_vector, h]

theorem matrix_extend_matvec_decomposition {R μ ι κ : Type} [CommRing R] [DecidableEq μ] [Fintype μ] [Fintype ι] [Fintype κ]
    (A : Matrix μ ι R) (f : κ → R) (v : ι ⊕ μ × κ → R) (m : μ) :
    (matrix_extend_with_column_vector A f *ᵥ v) m = (A *ᵥ (v ∘ Sum.inl)) m + ∑ j, f j * v (Sum.inr (m, j)) := by
  simp [matrix_extend_with_column_vector, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right, ite_mul]

theorem lift_preserves_opaque_property_main : lift_preserves_to_bounded_integral_presentation_3 := by
  intro G G' hL hS g σ μ ι κ _ _ _ _ A f hA hκ hf
  classical
  have hG := hL.1
  have hg₀ : G (g + g * g) ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have h1 : g ≤ G^[1] g := hG.up h0 (by norm_num)
    have h2 : g + g * g ≤ G^[2] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h1 (hG.dual_scalar_mul_le h0 h0)
    exact hL.le (hG.apply_G_le_next_iterate h2) (by norm_num)
  have hμ : card μ ≤ g := by have := hA.1; omega
  have h_j_bound_2 : choice_admissibility (g + g * g) (matrix_extend_with_column_vector A f) := by
    refine ⟨?_, fun m s => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod]
      have := hA.1
      have := Nat.mul_le_mul hμ hκ
      omega
    · cases s with
      | inl i => exact (bounded_poly_closure_properties_holds σ σ g _ _ 0).1 (by omega) (hA.2 m i)
      | inr p =>
        by_cases h : m = p.1
        · simpa [matrix_extend_with_column_vector, h] using (bounded_poly_closure_properties_holds σ σ g _ _ 0).1 (by omega) (hf p.2)
        · simpa [matrix_extend_with_column_vector, h] using (bounded_poly_closure_properties_holds σ σ (g + g * g) 0 0 0).2.1
  obtain ⟨n, B', hB', hAB', h_solution_exists⟩ := hS (g + g * g) σ μ (ι ⊕ μ × κ) (matrix_extend_with_column_vector A f) h_j_bound_2
  refine ⟨n, B'.submatrix Sum.inl id, ⟨?_, fun i l => (bounded_poly_closure_properties_holds σ σ _ _ _ 0).1 hg₀ (hB'.2 _ _)⟩, ?_, ?_⟩
  · have := hB'.1
    simp only [Fintype.card_sum, Fintype.card_prod] at this
    omega
  · intro m l
    have key := matrix_extend_matvec_decomposition A f (fun s => B' s l) m
    have h0 : (matrix_extend_with_column_vector A f *ᵥ fun s => B' s l) m = 0 := by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hAB' m) l
    have hAB : (A * B'.submatrix Sum.inl id) m l = -∑ j, B' (Sum.inr (m, j)) l * f j := by
      have e : (A * B'.submatrix Sum.inl id) m l = (A *ᵥ ((fun s => B' s l) ∘ Sum.inl)) m := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [e, eq_neg_iff_add_eq_zero, ← h0, key]
      simp [mul_comm]
    rw [hAB]
    exact neg_mem (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  · intro Λ _ hunit x hx
    have coeff_zero_nonzero : IsUnit ((G (g + g * g))! : Λ) :=
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hg₀)) hunit
    choose c hc using fun m => Ideal.mem_span_range_iff_exists_fun.mp (hx m)
    let x' : ι ⊕ μ × κ → MvPolynomial σ Λ := Sum.elim x fun p => -c p.1 p.2
    have hx' : (matrix_extend_with_column_vector A f).map (int_to_ring_map Λ) *ᵥ x' = 0 := by
      rw [matrix_extend_commutes_with_ring_map]
      funext m
      rw [matrix_extend_matvec_decomposition]
      have e : x' ∘ Sum.inl = x := rfl
      rw [e, ← hc m]
      simp [x', mul_comm]
    obtain ⟨z, hz⟩ := h_solution_exists Λ trivial coeff_zero_nonzero x' hx'
    refine ⟨z, funext fun i => ?_⟩
    simpa [Matrix.mulVec, dotProduct, x'] using congrFun hz (Sum.inl i)

end bounded_height_framework.bounded_integral_presentation
