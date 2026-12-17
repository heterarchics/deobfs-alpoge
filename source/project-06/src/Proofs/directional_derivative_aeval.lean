import Proofs.jacobian_criterion_height

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.directional_derivations
open MvPolynomial bounded_height_framework.V
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

variable {k : Type} [CommRing k]

theorem evaluation_via_sum_elim_equals_aeval {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c x P = aeval (Sum.elim c x) P := by
  rw [ring_hom_from_pq, aeval_def, algebraMap_int_eq]
  rfl

theorem aeval_composition_law_directional_derivative_aeval {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem pderiv_aeval_chain_rule_directional_derivative_aeval_2 {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m, aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section interval_difference_bound
variable {γ ι : Type} [Fintype ι]

def directional_derivative_eval_directional_derivative_aeval (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, ring_hom_from_pq c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem directional_derivative_sub_directional_derivative_aeval (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    directional_derivative_eval_directional_derivative_aeval c x w (P - Q) = directional_derivative_eval_directional_derivative_aeval c x w P - directional_derivative_eval_directional_derivative_aeval c x w Q := by
  simp [directional_derivative_eval_directional_derivative_aeval, sub_mul, Finset.sum_sub_distrib]

theorem directional_derivative_one : directional_derivative_eval_directional_derivative_aeval c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [directional_derivative_eval_directional_derivative_aeval]

theorem directional_derivative_gamma_variable (g : γ) : directional_derivative_eval_directional_derivative_aeval c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [directional_derivative_eval_directional_derivative_aeval, pderiv_X]

theorem directional_derivative_rename_inr [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    directional_derivative_eval_directional_derivative_aeval c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l, aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, evaluation_via_sum_elim_equals_aeval, aeval_rename]
  rfl

theorem directional_derivative_aeval_chain_rule {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    directional_derivative_eval_directional_derivative_aeval c x w (aeval Φ P) = ∑ m, aeval (fun n => ring_hom_from_pq c x (Φ n)) (pderiv m P) * directional_derivative_eval_directional_derivative_aeval c x w (Φ m) := by
  simp only [directional_derivative_eval_directional_derivative_aeval, pderiv_aeval_chain_rule_directional_derivative_aeval_2, map_sum, map_mul, evaluation_via_sum_elim_equals_aeval, aeval_composition_law_directional_derivative_aeval, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end interval_difference_bound

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem subst_then_aeval_equals_custom_eval (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) = ring_hom_from_pq c x P := by
  rw [subst, evaluation_via_sum_elim_equals_aeval]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem pderiv_subst_commutes_height_degree_bounds_2 [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr, smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end bounded_height_framework.field_jacobian_criterion_main.directional_derivations
