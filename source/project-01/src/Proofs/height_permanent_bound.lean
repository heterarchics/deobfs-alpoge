import Proofs.abelian_variety_heights
import Proofs.adjugate_nullspace_bounds
set_option autoImplicit false

open Matrix Equiv
namespace theta_abelian_variety_heights.P.linear_constraints

theorem mem_and_inv_mem_implies_reduction_nonzero (hk : tensor_extension_with_matrix_compatibility) {κ : Type} [Fintype κ] {y : κ → Q} (h : ∀ j, y j = 0 ∨ y j ^ 2 = 1) : ht y ≤ 0 :=
  ((hk _ κ (product_powers 0 (1 : Unit → Q)) y).2.2.2.2.2.1 fun j => (h j).imp id fun e => ⟨Fin.elim0, y j, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, e⟩, by simp [product_powers]⟩).trans_eq
    (((hk Unit κ 1 y).2.2.2.2.1 0).trans (by simp))

theorem row_at_label (hk : tensor_extension_with_matrix_compatibility) {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι Q} {H : ℝ} (H0 : 0 ≤ H) (h : ∀ l, ht (M l) ≤ H) (s : Finset ι) :
    ht (fun σ : Perm ι => ∏ l ∈ s, M l (σ l)) ≤ s.card * H := by
  induction s using Finset.induction_on with
  | empty => exact (mem_and_inv_mem_implies_reduction_nonzero hk fun _ => .inr (by simp)).trans (by simp)
  | insert a s n ih =>
    simp only [Finset.prod_insert n]
    by_cases z : M a = 0 ∨ (fun σ : Perm ι => ∏ l ∈ s, M l (σ l)) = 0
    · exact (mem_and_inv_mem_implies_reduction_nonzero hk fun σ => .inl (mul_eq_zero.2 (z.imp (congrFun · _) (congrFun · σ)))).trans (by positivity)
    rw [not_or] at z
    refine ((hk _ _ (to_function (M a) fun σ : Perm ι => ∏ l ∈ s, M l (σ l)) _).2.2.2.2.2.1 fun σ => .inr ⟨(σ a, σ), 1, IsOfFinOrder.one, (one_mul _).symm⟩).trans ?_
    rw [(hk _ _ _ _).2.2.2.1 z.1 z.2, Finset.card_insert_of_notMem n]
    push_cast
    linarith [h a]

end theta_abelian_variety_heights.P.linear_constraints
open theta_abelian_variety_heights theta_abelian_variety_heights.P.linear_constraints

theorem theta_abelian_variety_heights.P.linear_map_preserves_reduction (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) : theta_abelian_variety_heights.matrix_extension_degree_bound := by
  intro α ι _ k r hr
  classical
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := exists_submatrix_one_basis r
  refine ⟨G, fun i j => ?_, fun p => ⟨fun h => g2 p h ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun h a => ?_⟩, fun H H0 h i => ?_⟩
  · obtain ⟨c, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (G i j)).2 fun s => congrFun (galois_invariance_of_nullspace_matrix hr g1 g2 eta2_over_eta3_cubed s i) j
    exact e ▸ c.2
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
    simp [sum_dotProduct, g1]
  rcases analytic_zeta_polynomial_dependence_result i with z | ⟨o, c, c0, M, m, e⟩
  · exact (mem_and_inv_mem_implies_reduction_nonzero hk fun j => by cases j <;> simp [one_2, z]).trans (by positivity)
  refine ((hk _ _ (G i) _).2.2.2.2.2.1 fun j => .inr ⟨j.elim i id, 1, IsOfFinOrder.one, by cases j <;> simp [one_2, o]⟩).trans ?_
  rw [(hk _ Unit (G i) 1).2.1 _ ⟨c, c0, e⟩]
  refine ((hk _ ι _ 1).2.2.2.2.2.2.2 _).trans ?_
  have h1 := row_at_label hk (M := M) H0 (fun l => (m l).elim (fun ⟨a, u⟩ => u ▸ h a) fun u => (mem_and_inv_mem_implies_reduction_nonzero hk fun j => (u j).imp id fun v => by rw [v, one_pow]).trans H0) Finset.univ
  have h2 := mem_and_inv_mem_implies_reduction_nonzero hk (y := fun p : ι × Perm ι => (of fun j (σ : Perm ι) => if σ i = j then ((Perm.sign σ : ℤ) : Q) else 0) p.1 p.2) fun p => by
    simp only [of_apply]
    split_ifs
    · rcases Int.units_eq_one_or (Perm.sign p.2) with u | u <;> simp [u]
    · exact .inl rfl
  rw [Fintype.card_perm, mul_add]
  rw [Finset.card_univ] at h1
  linarith [log_factorial_le_n_squared_nullspace_matrix_height_bounds (Fintype.card ι)]
