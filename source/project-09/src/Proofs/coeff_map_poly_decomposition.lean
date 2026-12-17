import Proofs.scheme_ideal_approximation

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.schmidt_subspace_valuation

variable {k : Type} [Field k] [Algebra k ℂ] {n : ℕ}

open Classical in
def mv_polynomial_var_image {W : Submodule k ℂ} {m : ℕ} (b : Module.Basis (Fin m) k W) (a : Fin m) (z : ℂ) : k :=
  if h : z ∈ W then b.repr ⟨z, h⟩ a else 0

theorem basis_coord_zero {W : Submodule k ℂ} {m : ℕ} (b : Module.Basis (Fin m) k W) (a : Fin m) :
    mv_polynomial_var_image b a 0 = 0 := by
  simp only [mv_polynomial_var_image, W.zero_mem, dite_true]
  rw [show (⟨0, W.zero_mem⟩ : W) = 0 from rfl, map_zero, Finsupp.zero_apply]

theorem basis_reconstruction_eval_linear_map_and_independence {W : Submodule k ℂ} {m : ℕ} (b : Module.Basis (Fin m) k W) {z : ℂ} (hz : z ∈ W) :
    ∑ a, (b a : ℂ) * algebraMap k ℂ (mv_polynomial_var_image b a z) = z := by
  have h := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
  simp only [mv_polynomial_var_image, hz, dite_true]
  rw [Submodule.coe_sum] at h
  simpa [Algebra.smul_def, mul_comm] using h

section section_main_4

omit [Algebra k ℂ]

def apply_coeff_map_to_mv_polynomial (f : ℂ → k) (q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) k :=
  ∑ α ∈ q.support, monomial α (f (q.coeff α))

theorem coeff_map_coeff (f : ℂ → k) (hf : f 0 = 0) (q : MvPolynomial (Fin n) ℂ) (α : Fin n →₀ ℕ) :
    (apply_coeff_map_to_mv_polynomial f q).coeff α = f (q.coeff α) := by
  rw [apply_coeff_map_to_mv_polynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, hf]

def apply_coeff_map_to_polynomial (f : ℂ → k) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial (MvPolynomial (Fin n) k) :=
  ∑ i ∈ Q.support, Polynomial.monomial i (apply_coeff_map_to_mv_polynomial f (Q.coeff i))

theorem poly_coeff_map_coeff (f : ℂ → k) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) (i : ℕ) :
    (apply_coeff_map_to_polynomial f Q).coeff i = apply_coeff_map_to_mv_polynomial f (Q.coeff i) := by
  rw [apply_coeff_map_to_polynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h]
    simp [apply_coeff_map_to_mv_polynomial]

end section_main_4

variable (k) in
theorem exists_linear_indep_decomposition {r : ℕ} (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (F : Fin r → Fin m → Polynomial (MvPolynomial (Fin n) k)),
      LinearIndependent k c ∧
        (∀ i, S i = ∑ a, Polynomial.C (MvPolynomial.C (c a)) * map_polynomial_to_complex (F i a)) ∧
          ∀ i a q, (S i).coeff q = 0 → (F i a).coeff q = 0 := by
  classical
  let T : Finset ℂ :=
    Finset.univ.biUnion fun i => (S i).support.biUnion fun q => ((S i).coeff q).coeffs
  let W : Submodule k ℂ := Submodule.span k (T : Set ℂ)
  have hW : ∀ i q α, ((S i).coeff q).coeff α ∈ W := by
    intro i q α
    by_cases h : ((S i).coeff q).coeff α = 0
    · rw [h]; exact W.zero_mem
    refine Submodule.subset_span ?_
    have hq : q ∈ (S i).support := by
      rw [Polynomial.mem_support_iff]
      intro h0
      rw [h0] at h
      exact h (by simp)
    simp only [T, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe]
    exact ⟨i, q, hq, coeff_mem_coeffs α h⟩
  let b := Module.finBasis k W
  refine ⟨Module.finrank k W, fun a => (b a : ℂ), fun i a => apply_coeff_map_to_polynomial (mv_polynomial_var_image b a) (S i), ?_, ?_,
    ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · intro i
    ext q α
    rw [Polynomial.finsetSum_coeff, coeff_sum]
    simp only [Polynomial.coeff_C_mul, map_polynomial_to_complex, Polynomial.coeff_map, coeff_C_mul, coeff_map,
      poly_coeff_map_coeff, coeff_map_coeff _ (basis_coord_zero b _)]
    exact (basis_reconstruction_eval_linear_map_and_independence b (hW i q α)).symm
  · intro i a q h
    rw [poly_coeff_map_coeff, h]
    simp [apply_coeff_map_to_mv_polynomial]

end bounded_height_framework.main_multivariable_approximation.schmidt_subspace_valuation
