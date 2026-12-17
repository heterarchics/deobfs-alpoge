module
public import Proofs.poly_degree_derivative_span

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem filtration_mul_closed_linear_recurrence_and_polynomial_bounds {x : F} {n j : ℕ} {f g : F} (hf : f ∈ def_zsmul_submodule k x n) (hg : g ∈ def_zsmul_submodule k x j) :
    f * g ∈ def_zsmul_submodule k x (n + j) := by
  unfold def_zsmul_submodule at *
  rw [Nat.cast_add, add_smul]
  exact valuation_set_mul_closed_valuation_derivation_degree hf hg

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem filtration_prod_mul_closed {x : F} {n j m : ℕ} {f : Fin m → F} {η : F}
    (hf : ∀ s, f s ∈ def_zsmul_submodule k x n) (hη : η ∈ def_zsmul_submodule k x j) :
    (∏ s, f s) * η ∈ def_zsmul_submodule k x (n * m + j) := by
  induction m with
  | zero => simpa using hη
  | succ m ih =>
    rw [Fin.prod_univ_succ, mul_assoc, show n * (m + 1) + j = n + (n * m + j) by ring]
    exact filtration_mul_closed_linear_recurrence_and_polynomial_bounds (hf 0) (ih fun s => hf s.succ)

theorem filtration_span_product_bound {x : F} (hx : dual_separation_condition k x) (hg : 2 ≤ genus_2 k F) {n j : ℕ}
    (hn : 2 ≤ n) (hj : n + 2 ≤ j) {ι κ : Type} {f : ι → F} {η : κ → F}
    (hf : def_zsmul_submodule k x n ≤ Submodule.span k (Set.range f))
    (hη : def_zsmul_submodule k x j ≤ Submodule.span k (Set.range η)) (m : ℕ) :
    def_zsmul_submodule k x (n * m + j) ≤
      Submodule.span k (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
  induction m with
  | zero =>
    rw [mul_zero, zero_add]
    refine hη.trans (Submodule.span_mono ?_)
    rintro _ ⟨c, rfl⟩
    exact ⟨(Fin.elim0, c), by simp⟩
  | succ m ih =>
    have hle : n + 2 ≤ n * m + j := hj.trans (Nat.le_add_left _ _)
    rw [show n * (m + 1) + j = n + (n * m + j) by ring, ← span_product_equals_set_n_plus_m hx hn hle hg,
      Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hab := Submodule.mul_mem_mul (hf ha) (ih hb)
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_mono ?_ hab
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    refine ⟨(Fin.cons i q.1, q.2), ?_⟩
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
