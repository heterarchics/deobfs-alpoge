import Proofs.scheme_ideal_approximation

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.schmidt_subspace_valuation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def eval_linear_map_eval_linear_map_and_independence (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₗ[k] K where
  toFun := eval_poly_at_point_lift_preservation_main_theorems ξ t
  map_add' S S' := by simp [eval_poly_at_point_lift_preservation_main_theorems, Polynomial.eval₂_add]
  map_smul' a S := by
    rw [← algebraMap_smul (MvPolynomial (Fin n) k) a S]
    simp [eval_poly_at_point_lift_preservation_main_theorems, Algebra.smul_def]

theorem eval_linear_map_apply_eval_linear_map_and_independence (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    eval_linear_map_eval_linear_map_and_independence ξ t S = eval_poly_at_point_lift_preservation_main_theorems ξ t S := rfl

variable [Algebra k ℂ]

omit [Field K] [Algebra k K] in
theorem eval_hom_add (S S' : Polynomial (MvPolynomial (Fin n) k)) :
    map_polynomial_to_complex (S + S') = map_polynomial_to_complex S + map_polynomial_to_complex S' := by
  simp [map_polynomial_to_complex]

omit [Field K] [Algebra k K] in
theorem eval_hom_smul (a : k) (S : Polynomial (MvPolynomial (Fin n) k)) :
    map_polynomial_to_complex (a • S) = algebraMap k ℂ a • map_polynomial_to_complex S := by
  ext q α
  simp [map_polynomial_to_complex, Polynomial.coeff_map, coeff_map, Algebra.smul_def]

omit [Field K] [Algebra k K] in
theorem C_mul_eq_smul_2 (c : ℂ) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial.C (MvPolynomial.C c) * Q = c • Q := by
  ext q α
  simp

theorem swap_zero_eval {r : ℕ} (ξ : Fin n → K) (t : K) (A : Set (Polynomial (MvPolynomial (Fin n) k)))
    (hA : A.Finite) (hinj : ∀ Q ∈ Submodule.span k A, eval_poly_at_point_lift_preservation_main_theorems ξ t Q = 0 → Q = 0)
    (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ))
    (hS : LinearIndependent ℂ S) (h_deformation : ∀ i, S i ∈ Submodule.span ℂ (map_polynomial_to_complex '' A)) :
    ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, ∃ F ∈ A, s a = eval_poly_at_point_lift_preservation_main_theorems ξ t F := by
  classical
  obtain ⟨T, h_mem_3, h_linear_indep_3, h_indep_13⟩ := exists_linearIndependent k A
  have : Fintype T := (hA.subset h_mem_3).fintype
  have hcx : ∀ F ∈ Submodule.span k T,
      map_polynomial_to_complex F ∈ Submodule.span ℂ
        (Set.range fun x : T => map_polynomial_to_complex (x : Polynomial (MvPolynomial (Fin n) k))) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    | zero => simp [map_polynomial_to_complex]
    | add x y _ _ hx hy => rw [eval_hom_add]; exact add_mem hx hy
    | smul a x _ hx => rw [eval_hom_smul]; exact Submodule.smul_mem _ _ hx
  have hle : Submodule.span ℂ (Set.range S) ≤
      Submodule.span ℂ
        (Set.range fun x : T => map_polynomial_to_complex (x : Polynomial (MvPolynomial (Fin n) k))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ (h_deformation i)
    rintro _ ⟨F, hF, rfl⟩
    exact hcx F (h_linear_indep_3 ▸ Submodule.subset_span hF)
  have hr : r ≤ Fintype.card T := by
    have h1 := finrank_span_eq_card hS
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : T =>
        map_polynomial_to_complex (x : Polynomial (MvPolynomial (Fin n) k)))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have h2 := Submodule.finrank_mono hle
    have h3 := finrank_range_le_card (R := ℂ)
      fun x : T => map_polynomial_to_complex (x : Polynomial (MvPolynomial (Fin n) k))
    simp only [Fintype.card_fin] at h1
    rw [Set.finrank] at h3
    omega
  have hli : LinearIndependent k
      (eval_linear_map_eval_linear_map_and_independence ξ t ∘ (Subtype.val : T → Polynomial (MvPolynomial (Fin n) k))) := by
    refine h_indep_13.map ?_
    rw [Submodule.disjoint_def]
    intro Q hQ existence_of_differentiable_determinant_function
    rw [Subtype.range_coe, h_linear_indep_3] at hQ
    exact hinj Q hQ existence_of_differentiable_determinant_function
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := T) (by simpa using hr)
  exact ⟨fun a => eval_poly_at_point_lift_preservation_main_theorems ξ t (e a : Polynomial (MvPolynomial (Fin n) k)), hli.comp e e.injective,
    fun a => ⟨e a, h_mem_3 (e a).2, rfl⟩⟩

end bounded_height_framework.main_multivariable_approximation.schmidt_subspace_valuation
