import Mathlib
import Proofs.analytic_foundation_beta
import Proofs.matrix_content_modular_forms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.C

open Polynomial

noncomputable section

instance complex_is_alg_closed : IsAlgClosed algebraic_closure_Q_galois_stabilizer_arithmetic :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

def double_polynomial_map (k : Type) [Field k] [Algebra k ℂ] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap k ℂ))

def nonzero_divisor_bounded_evaluation {r : ℕ} (t : Fin r → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range t)

def zero_sum_existence : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), Transcendental K y →
    ∀ m : ℤ, ∃ σ : ℂ →ₐ[K] ℂ, σ y = y + (m : ℂ)

def iterated_height_bound_statement : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (Φ : Polynomial (Polynomial ℂ)),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial k)),
      LinearIndependent k b ∧ Φ = ∑ j, C (C (b j)) * double_polynomial_map k (Ψ j)

def zero_set_factorization : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ Φ : Polynomial (Polynomial ℂ),
    (∀ x y : ℂ, evalEval x y Φ = 0 ↔ j_related_by_hecke N x y) →
      ∀ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial algebraic_closure_Q_galois_stabilizer_arithmetic)),
        LinearIndependent algebraic_closure_Q_galois_stabilizer_arithmetic b → Φ = ∑ j, C (C (b j)) * double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic (Ψ j) →
          ∀ x y : ℂ, j_related_by_hecke N x y ↔ ∀ j, evalEval x y (double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic (Ψ j)) = 0

def ring_hom_commutes : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (q : ℕ) (Ψ : Fin q → Polynomial (Polynomial algebraic_closure_Q_galois_stabilizer_arithmetic)),
    ∀ x y : ℂ, j_related_by_hecke N x y ↔ ∀ j, evalEval x y (double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic (Ψ j)) = 0

def zero_set_implies_algebraic_abc_hecke_algebraicity_3 : Prop :=
  ∀ (N : ℕ) (x y : ℂ), j_related_by_hecke N x y → IsAlgebraic ℚ x → IsAlgebraic ℚ y

def small_height_null_vector : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x y : ℂ), IsAlgebraic (nonzero_divisor_bounded_evaluation t) x → IsAlgebraic (nonzero_divisor_bounded_evaluation t) y →
      (minpoly (nonzero_divisor_bounded_evaluation t) x).natDegree ≤ m → (minpoly (nonzero_divisor_bounded_evaluation t) y).natDegree ≤ m →
        ∀ b : Polynomial ℚ, aeval x b ≠ 0 →
          ∃ (a : Fin r → ℚ) (x' y' : algebraic_closure_Q_galois_stabilizer_arithmetic), aeval (x' : ℂ) b ≠ 0 ∧
            (minpoly ℚ (x' : ℂ)).natDegree ≤ m ∧ (minpoly ℚ (y' : ℂ)).natDegree ≤ m ∧
              ∀ P : MvPolynomial (Fin r ⊕ Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic,
                MvPolynomial.aeval (Sum.elim t ![x, y]) P = 0 →
                  MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(x' : ℂ), (y' : ℂ)]) P = 0

def degree_bound_over_adjoin : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x : ℂ), x ∈ algebraicClosure ℚ ℂ → (minpoly (nonzero_divisor_bounded_evaluation t) x).natDegree ≤ m →
      (minpoly ℚ x).natDegree ≤ m

def embedding_extension_property_abc_hecke_algebraicity : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Algebra K ℂ]
    (ι ι' : F →ₐ[K] ℂ), ∃ σ : ℂ →ₐ[K] ℂ, σ.comp ι = ι'

def fixed_element_in_base_image : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), IsAlgebraic K y →
    (∀ σ : ℂ →ₐ[K] ℂ, σ y = y) → y ∈ Set.range (algebraMap K ℂ)

def germ_at_zero : Prop := embedding_extension_property_abc_hecke_algebraicity ∧ fixed_element_in_base_image

def full_hypothesis_bundle_abc_hecke_algebraicity : Prop := zero_sum_existence ∧ iterated_height_bound_statement ∧ zero_set_factorization ∧ zero_set_implies_algebraic_abc_hecke_algebraicity_3 ∧ small_height_null_vector ∧ germ_at_zero

theorem evalEval_commutes_with_algebraMap (k : Type) [Field k] [Algebra k ℂ] (x y : k)
    (p : Polynomial (Polynomial k)) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (double_polynomial_map k p) = algebraMap k ℂ (evalEval x y p) := by
  unfold double_polynomial_map
  rw [Polynomial.coe_mapRingHom]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval, eval_monomial, eval_map]

theorem linear_independent_evalEval_vanishing (k : Type) [Field k] [Algebra k ℂ] {q : ℕ} (b : Fin q → ℂ)
    (Ψ : Fin q → Polynomial (Polynomial k)) (hb : LinearIndependent k b) (x y : k) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * double_polynomial_map k (Ψ j)) = 0 ↔
      ∀ j, evalEval x y (Ψ j) = 0 := by
  have hsum : evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * double_polynomial_map k (Ψ j)) =
      ∑ j, evalEval x y (Ψ j) • b j := by
    rw [Polynomial.evalEval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C, evalEval_commutes_with_algebraMap,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  constructor
  · intro h
    exact Fintype.linearIndependent_iff.1 hb _ h
  · intro h
    simp [h]

theorem main_implication_step_abc_hecke_algebraicity (left_kernel_of_one_minus_eps : abc_analytic_foundation.J.class_polynomial_exists) (hD : iterated_height_bound_statement) (hC : zero_set_factorization) : ring_hom_commutes := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := left_kernel_of_one_minus_eps N hN
  obtain ⟨q, b, Ψ, hb, h_frobenius_defect_eq⟩ := hD algebraic_closure_Q_galois_stabilizer_arithmetic Φ
  exact ⟨q, Ψ, hC N hN Φ hΦ q b Ψ hb h_frobenius_defect_eq⟩

theorem algebraic_closure_preservation (h : zero_set_implies_algebraic_abc_hecke_algebraicity_3) (N : ℕ) (x y : ℂ) (hxy : j_related_by_hecke N x y)
    (hx : x ∈ algebraicClosure ℚ ℂ) : y ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 (h N x y hxy (mem_algebraicClosure_iff.1 hx))

theorem gamma_extension_implies_degree_bound (h : small_height_null_vector) : degree_bound_over_adjoin := by
  intro r t ht m x hx total_coeff_degree
  have halg : IsAlgebraic (nonzero_divisor_bounded_evaluation t) x :=
    (mem_algebraicClosure_iff.1 hx).extendScalars (algebraMap ℚ (nonzero_divisor_bounded_evaluation t)).injective
  obtain ⟨a, x', y', -, hx', -, hP⟩ := h r t ht m x x halg halg total_coeff_degree total_coeff_degree 1 (by simp)
  have key := hP (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (⟨x, hx⟩ : algebraic_closure_Q_galois_stabilizer_arithmetic)) (by simp)
  have hxx : (x' : ℂ) = x := by
    have := key
    simp at this
    exact sub_eq_zero.1 this
  rw [← hxx]
  exact hx'

end

end abc_analytic_foundation.C
