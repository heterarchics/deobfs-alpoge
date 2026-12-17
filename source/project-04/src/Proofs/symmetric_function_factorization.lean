module
public import Proofs.q_expansion_subring
public import Proofs.sl2_invariant_product
public import Proofs.weierstrass_eisenstein_invariants
public import Proofs.q_expansion_conjecture_2

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
theorem symmetric_function_factorization_from_q_expansion (h : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) : symmetric_function_factorization_valuation_height_bounds_5 := by
  intro A ι _ _ n N f hn exp_nilpotent_intertiner hinv
  classical
  let S := q_expansion_subring_valuation_height_bounds_5 A hn
  have bilinear_form_action_on_f_i : ∀ a, f a ∈ S := fun a => by
    obtain ⟨β, hβ, he⟩ := exp_nilpotent_intertiner a
    exact q_expansion_from_truncated hβ he
  let E := Finset.univ.filter fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a
  let Q : MvPolynomial (Option ι) S := ∏ e ∈ E, (MvPolynomial.X none -
    ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a), bilinear_form_action_on_f_i (e a)⟩ : S))
  let ev : ℍ → (S →+* ℂ) := fun τ => (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp S.subtype
  have hQ : ∀ τ, MvPolynomial.map (ev τ) Q = ∏ e ∈ E, (MvPolynomial.X none -
      ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) := by
    intro τ
    simp only [Q, map_prod, map_sub, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    rfl
  have hcoeff : ∀ m τ, ((Q.coeff m : S) : ℍ → ℂ) τ = (MvPolynomial.map (ev τ) Q).coeff m := by
    intro m τ
    rw [MvPolynomial.coeff_map]
    rfl
  have h_inv_weight_continuous : ∀ m (g : SL(2, ℤ)) τ, ((Q.coeff m : S) : ℍ → ℂ) (g • τ) =
      ((Q.coeff m : S) : ℍ → ℂ) τ := by
    intro m g τ
    rw [hcoeff, hcoeff, hQ, hQ]
    exact congrArg (fun R => R.coeff m) (sl2_action_invariant_product_equality f hinv g τ)
  have hP : ∀ m, ∃ P : Polynomial A, ∀ τ,
      ((Q.coeff m : S) : ℍ → ℂ) τ = Polynomial.eval₂ A.subtype (modular_j_invariant_ratio τ) P := by
    intro m
    obtain ⟨K, β, hβ, hs⟩ := (Q.coeff m).2
    obtain ⟨P, -, -, symplectic_period_result⟩ := h A ⊤ n K (fun k => ⟨β k, hβ k⟩) _ hn (h_inv_weight_continuous m)
      (fun _ => Submodule.mem_top) hs
    exact ⟨P, fun τ => (symplectic_period_result τ).trans (Polynomial.aeval_def _ _)⟩
  choose P hP using hP
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m (P m), fun τ => ?_⟩
  rw [← hQ τ]
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hm
  · exact hP m τ
  · rw [not_not] at hm
    rw [hm, map_zero, map_zero]

end valuation_height_bounds_4
