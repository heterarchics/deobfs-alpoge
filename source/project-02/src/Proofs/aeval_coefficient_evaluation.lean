import Proofs.discriminant_trace_inverse

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.discriminant_resultant_valuation_subring
open Polynomial Module Algebra IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem aevalAeval_factorization (x y : L) (G : K[X][Y]) :
    aevalAeval x y G = (G.map (aeval x).toRingHom).eval y := by
  induction G using Polynomial.induction_on with
  | C a => simp [aevalAeval]
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n a _ => simp [aevalAeval]

theorem val_one_eq (c : reduction_problem_data K L m) (G : K[X][Y]) : c.val G = (G.map (aeval c.φ).toRingHom).eval c.z :=
  aevalAeval_factorization _ _ _

theorem constant_polynomial_val_evaluation (c : reduction_problem_data K L m) (q : K[X]) : c.val (Polynomial.C q) = aeval c.φ q := by
  simp [val_one_eq]

theorem aeval_in_span {R : Subring K} {s : Set L} {φ : L} (hφ : φ ∈ s) {p : K[X]}
    (hp : ∀ n, p.coeff n ∈ R) : aeval φ p ∈ gen R s := by
  rw [aeval_eq_sum_range]
  exact Subring.sum_mem _ fun n _ => by
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ (algebra_map_mem_gen (hp n)) (Subring.pow_mem _ (mem_gen_of_mem_set hφ) _)

theorem val_poly_in_subring {R : Subring K} (c : reduction_problem_data K L m) {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) :
    c.val p ∈ c.ring R := by
  rw [val_one_eq, eval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ (mem_gen_of_mem_set (by simp)) _)
  rw [coeff_map]
  exact aeval_in_span (by simp) (hp i)

variable [CharZero K]

theorem mem_ring_via_trace_form {f : L} (B : PowerBasis K⟮f⟯ L) [FiniteDimensional K⟮f⟯ L] (R : Subring K)
    (c : reduction_problem_data K L m) (hφ : c.φ = f) (hz : c.z = B.gen)
    (hD : ((discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R)
    (hM : ∀ i j : Fin B.dim, ((trace K⟮f⟯ L (B.gen ^ (i : ℕ) * B.gen ^ (j : ℕ)) : K⟮f⟯) : L) ∈ gen R {f})
    {y : L} (hy : ∀ i : Fin B.dim, ((trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) :
    y ∈ c.ring R := by
  have h1 := det_matrix_eval_times_element_in_subring B (gen R {f}) hM hy
  have h2 : Subring.closure ((gen R {f} : Set L) ∪ {B.gen}) ≤ c.ring R := by
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · exact gen_mono_x le_rfl (by simp [hφ]) hx
    · rw [Set.mem_singleton_iff] at hx
      exact mem_gen_of_mem_set (by simp [hz, hx])
  have h0 : ((discr K⟮f⟯ B.basis : K⟮f⟯) : L) ≠ 0 := by
    simpa using discr_not_zero_of_basis K⟮f⟯ B.basis
  have := Subring.mul_mem _ hD (h2 h1)
  rwa [← mul_assoc, inv_mul_cancel₀ h0, one_mul] at this

end bounded_height_framework.filter_structure_shift_lift_convexity.discriminant_resultant_valuation_subring
