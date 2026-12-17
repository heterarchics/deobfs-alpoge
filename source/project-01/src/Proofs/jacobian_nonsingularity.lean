module
public import Proofs.bounded_kernel_lift_degree
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype Matrix
open scoped Nat

namespace refined_local_solution_data

variable {σ κ : Type}

def jacobian_matrix_aeval_pderiv {ι : Type} (T : Finset σ) (e : ι → MvPolynomial σ ℤ) (x : σ → ℂ) : Matrix ι T ℂ :=
  Matrix.of fun i j => aeval x (pderiv (j : σ) (e i))

theorem aeval_det_eq_jacobian_det [DecidableEq σ] (T : Finset σ) (e : T → MvPolynomial σ ℤ) (x : σ → ℂ) :
    aeval x (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det = (jacobian_matrix_aeval_pderiv T e x).det := by
  rw [AlgHom.map_det]
  rfl

theorem aeval_ideal_member_vanishes [Fintype κ] {f : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hf : ∀ j, aeval x (f j) = 0) {F : MvPolynomial σ ℤ} (hF : F ∈ Ideal.span (Set.range f)) :
    aeval x F = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hF
  simp [map_sum, hf]

theorem pderiv_sum_vanishing_polys [Fintype κ] {c Q : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hQ : ∀ k, aeval x (Q k) = 0) (v : σ) :
    aeval x (pderiv v (∑ k, c k * Q k)) = ∑ k, aeval x (c k) * aeval x (pderiv v (Q k)) := by
  simp [map_sum, hQ]

theorem det_product_expansion_jacobian_nonsingularity {n m R : Type} [Fintype n] [DecidableEq n] [Fintype m] [CommRing R]
    (C : Matrix n m R) (D : Matrix m n R) :
    (C * D).det = ∑ s : n → m, (∏ i, C i (s i)) * (D.submatrix s id).det := by
  classical
  have height_bound_bilinear : C * D = fun i => ∑ k, C i k • D k := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  calc (C * D).det = Matrix.detRowAlternating (fun i => ∑ k, C i k • D k) := by rw [← height_bound_bilinear]; rfl
    _ = ∑ s : n → m, Matrix.detRowAlternating (fun i => C i (s i) • D (s i)) :=
        (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap.map_sum _
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← smul_eq_mul]
        exact (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap.map_smul_univ
          (fun i => C i (s i)) (fun i => D (s i))

theorem jacobian_nonsingular_implies_selection [DecidableEq σ] [Fintype κ] {T : Finset σ} {f : κ → MvPolynomial σ ℤ}
    {x : σ → ℂ} (hf : ∀ j, aeval x (f j) = 0) {e : T → MvPolynomial σ ℤ}
    (he : ∀ i, e i ∈ Ideal.span (Set.range f)) (det_bound_divisibility : (jacobian_matrix_aeval_pderiv T e x).det ≠ 0) :
    ∃ s : T → κ, (jacobian_matrix_aeval_pderiv T (f ∘ s) x).det ≠ 0 := by
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (he i)
  have hM : jacobian_matrix_aeval_pderiv T e x = Matrix.of (fun i k => aeval x (c i k)) * jacobian_matrix_aeval_pderiv T f x := by
    ext i j
    simp only [jacobian_matrix_aeval_pderiv, Matrix.of_apply, Matrix.mul_apply]
    rw [← hc i]
    exact pderiv_sum_vanishing_polys hf j
  rw [hM, det_product_expansion_jacobian_nonsingularity] at det_bound_divisibility
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero det_bound_divisibility
  exact ⟨s, right_ne_zero_of_mul hs⟩

theorem ideal_membership_witness_existence [DecidableEq σ] [Fintype κ] {T : Finset σ} {f : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hf : ∀ j, aeval x (f j) = 0) {e : T → MvPolynomial σ ℤ} {h : MvPolynomial σ ℤ}
    (hc : integral_closure_and_intersection_property (Ideal.span (Set.range f)) T e h x) {s : T → κ} (hs : (jacobian_matrix_aeval_pderiv T (f ∘ s) x).det ≠ 0) :
    ∃ u : MvPolynomial σ ℤ, aeval x u ≠ 0 ∧ ∀ j, f j * u ∈ Ideal.span (Set.range (f ∘ s)) := by
  obtain ⟨he, hh, hx⟩ := hc
  rw [map_mul, aeval_det_eq_jacobian_det] at hx
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul hx
  have jac_det_ne_zero : (jacobian_matrix_aeval_pderiv T e x).det ≠ 0 := right_ne_zero_of_mul hx
  have hex : ∀ i, aeval x (e i) = 0 := fun i => aeval_ideal_member_vanishes hf (he i)
  choose a ha using fun t : T =>
    Ideal.mem_span_range_iff_exists_fun.mp (hh _ (Ideal.subset_span ⟨s t, rfl⟩))
  set A : Matrix T T (MvPolynomial σ ℤ) := Matrix.of a with hA
  have hM : aeval x h • jacobian_matrix_aeval_pderiv T (f ∘ s) x = A.map (aeval x) * jacobian_matrix_aeval_pderiv T e x := by
    ext t j
    have hd := pderiv_sum_vanishing_polys (c := a t) hex j
    rw [ha t] at hd
    simp only [pderiv_mul, map_add, map_mul, hf, mul_zero, zero_add] at hd
    simpa [jacobian_matrix_aeval_pderiv, Matrix.mul_apply, hA] using hd
  have hδ : aeval x A.det ≠ 0 := by
    have det_bound_divisibility := congrArg Matrix.det hM
    rw [Matrix.det_smul, Matrix.det_mul] at det_bound_divisibility
    rw [AlgHom.map_det]
    intro h0
    have k_nonneg_2 : (A.map (aeval x)).det = 0 := h0
    rw [k_nonneg_2, zero_mul] at det_bound_divisibility
    exact mul_ne_zero (pow_ne_zero _ hhx) hs det_bound_divisibility
  have submatrix_from_rows : A *ᵥ e = fun t => h * f (s t) := by
    funext t
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply]
    exact ha t
  have hmem : ∀ i, A.det * e i ∈ Ideal.span (Set.range (f ∘ s)) := by
    intro i
    have ratio_le_sum_cross : A.det * e i = (A.adjugate *ᵥ fun t => h * f (s t)) i := by
      rw [← submatrix_from_rows, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [ratio_le_sum_cross]
    exact Ideal.sum_mem _ fun t _ =>
      Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩))
  refine ⟨A.det * h, by rw [map_mul]; exact mul_ne_zero hδ hhx, fun j => ?_⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hh _ (Ideal.subset_span ⟨j, rfl⟩))
  have hsum : f j * (A.det * h) = ∑ i, b i * (A.det * e i) := by
    rw [show f j * (A.det * h) = A.det * (h * f j) by ring, ← hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hmem i)

theorem eval2Hom_eq_aeval (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (int_to_ring_map ℂ P) = aeval x P := by
  simp [int_to_ring_map, MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]

end refined_local_solution_data

open refined_local_solution_data in
theorem trivial_instance_height_bound_to_roth : height_bound_to_roth := by
  intro G G' hGG' term_tqpjvn g σ κ _ _ _ f T x hcard hf hfx ⟨e, h, hc⟩
  have det_bound_divisibility : (jacobian_matrix_aeval_pderiv T e x).det ≠ 0 := by
    have hx := hc.2.2
    rw [map_mul, aeval_det_eq_jacobian_det] at hx
    exact right_ne_zero_of_mul hx
  obtain ⟨s, hs⟩ := jacobian_nonsingular_implies_selection hfx hc.1 det_bound_divisibility
  obtain ⟨u, h_tendsto_sum, hu⟩ := ideal_membership_witness_existence hfx hc hs
  have hT : card (↥T) ≤ g + 1 := by
    have := T.card_le_univ
    simp only [Fintype.card_coe]
    omega
  obtain ⟨m, B, hBs, hAB, hB⟩ := term_tqpjvn (g + 1) σ κ Unit (↥T) (Matrix.of fun j _ => f j) (f ∘ s)
    ⟨by simp only [Fintype.card_unit]; omega, fun j _ => (bounded_poly_closure_properties_holds σ σ g (g + 1) (f j) (f j)).1 (Nat.le_succ g) (hf j)⟩ hT
    (fun t => (bounded_poly_closure_properties_holds σ σ g (g + 1) (f (s t)) (f (s t))).1 (Nat.le_succ g) (hf (s t)))
  have hunit : IsUnit ((G (g + 1))! : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ P ∈ Ideal.span (Set.range (f ∘ s)), int_to_ring_map ℂ P ∈ lifted_ideal ℂ (f ∘ s) := by
    intro P hP
    have hP' := Ideal.mem_map_of_mem (int_to_ring_map ℂ) hP
    rwa [Ideal.map_span, ← Set.range_comp] at hP'
  obtain ⟨z, hz⟩ := hB ℂ hunit (fun _ => int_to_ring_map ℂ u) fun j => by
    have hj := map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _ (hu j)
    simpa [Matrix.mulVec, dotProduct] using hj
  have h1 := congrArg (fun v => eval x (v ())) hz
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, eval2Hom_eq_aeval] at h1
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ h_tendsto_sum)
  have hl' : aeval x (B () l) ≠ 0 := left_ne_zero_of_mul hl
  refine ⟨s, B () l, (bounded_poly_closure_properties_holds σ σ _ _ (B () l) (B () l)).1 ?_ (hBs.2 () l), fun i => Ideal.subset_span ⟨s i, rfl⟩, fun F hF => ?_, ?_⟩
  · exact hGG'.le (hGG'.1.iterate_bound_apply_g (i := 1) (by simpa using hGG'.1.B_lt_C g)) (by norm_num)
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hF
    rw [Finset.mul_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    have hj := hAB j l
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton] at hj
    rw [show B () l * (c j * f j) = c j * (f j * B () l) by ring]
    exact Ideal.mul_mem_left _ _ hj
  · rw [map_mul, aeval_det_eq_jacobian_det]
    exact mul_ne_zero hl' hs

end bounded_height_framework_2.bounded_integral_presentation
