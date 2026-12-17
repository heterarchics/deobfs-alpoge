import Proofs.empty_module_15
import Proofs.valuation_height_axioms
import Proofs.polynomial_height_bounds_3
set_option autoImplicit false
open IntermediateField E291425 algebraic_height_dependence transcendental_extension_setup bounded_polynomial_systems.algebraic_independence_bounding MvPolynomial
open Fintype (card)
open scoped Classical
noncomputable section
namespace bounded_ackermann_dependence_framework
namespace transcendence_cone_data
variable {σ κ ι : Type} {e g : ℕ}
theorem tower_growth_lower_bound {P : MvPolynomial σ ℤ} (l : e ≤ g) (h : main_estimates_and_descent e P) : main_estimates_and_descent g P := hilbert_function_degree_bounds.B.Z.mv_poly_approximation_monotone h l
theorem product_D_functional {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ a ∈ s, main_estimates_and_descent e (f a)) : main_estimates_and_descent (e + s.card) (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s m ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (hilbert_function_degree_bounds.interleaved_element_construction σ σ (e + s.card) (e + s.card) _ _).2.2.2.2.2.1 (tower_growth_lower_bound le_self_add (h a (by simp))) (ih fun b k => h b (by simp [k]))
theorem support_function_set [Fintype σ] {Q : MvPolynomial σ algebraic_closure_Q_ideal_saturation_main_theorems} (h : Q.totalDegree ≤ e) : Q.support.card ≤ (e + 1) ^ card σ :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun m : σ →₀ ℕ => (m : σ → ℕ))
    (fun m k => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i k).trans ((degreeOf_le_totalDegree Q i).trans h))))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem monomial_X_mul_ball_containment (m : σ →₀ ℕ) (h : (m.sum fun _ e => e) ≤ e) (v : σ → κ) (c : κ) : main_estimates_and_descent (e + 1) (rename v (monomial m 1) * X c) :=
  hilbert_function_degree_bounds.B.Z.height_mul_approximation_height_integral (hilbert_function_degree_bounds.B.Z.height_of_rename_algebraic_adjoin_dependence ⟨(totalDegree_monomial m one_ne_zero).trans_le h, by simp [support_monomial, Nat.one_le_two_pow]⟩ v) (hilbert_function_degree_bounds.B.Z.X_is_unit c)
end transcendence_cone_data
open transcendence_cone_data
end bounded_ackermann_dependence_framework
