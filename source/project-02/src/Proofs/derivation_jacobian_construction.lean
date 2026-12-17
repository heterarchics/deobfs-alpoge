module
public import Proofs.system_height_dichotomy
public import Proofs.derivation_quotient_rule

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.def_main_prop
open MvPolynomial bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.Derivation

theorem sum_of_derivations_eval {ι A : Type} [CommRing A] [Algebra ℚ A] (s : Finset ι) (g : ι → A)
    (D : ι → Derivation ℚ A A) (y : A) : (∑ j ∈ s, g j • D j) y = ∑ j ∈ s, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

variable (S : System) (lead : S.B → S.σ)

def lift_relations_to_mv_polynomial (i : S.ν) : MvPolynomial (S.σ ⊕ S.ν) ℚ := map (algebraMap ℤ ℚ) (S.ρ i)

def relation_ideal : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Ideal.span (Set.range (lift_relations_to_mv_polynomial S) ∪ Set.range fun s : S.σ => X (.inl (lead (S.β (.inl s)))) - 1)

def jacobian_matrix_of_relations : Matrix S.ν S.ν (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Matrix.of fun i j => pderiv (.inr j) ((lift_relations_to_mv_polynomial S) i)

def derivation_coefficient_map_derivation_jacobian_construction (t : S.σ) : S.σ ⊕ S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ :=
  Sum.elim (fun s => if s = t then (jacobian_matrix_of_relations S).det else 0)
    (-(Matrix.mulVec (jacobian_matrix_of_relations S).adjugate fun i => pderiv (.inl t) ((lift_relations_to_mv_polynomial S) i)))

def derivation_on_polynomials (t : S.σ) : Derivation ℚ (MvPolynomial (S.σ ⊕ S.ν) ℚ) (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  ∑ l, (derivation_coefficient_map_derivation_jacobian_construction S) t l • pderiv l

theorem derivation_expansion_derivation_jacobian_construction (t : S.σ) (q : MvPolynomial (S.σ ⊕ S.ν) ℚ) :
    (derivation_on_polynomials S) t q = ∑ l, (derivation_coefficient_map_derivation_jacobian_construction S) t l * pderiv l q :=
  sum_of_derivations_eval _ _ _ _

theorem derivation_on_variable_derivation_jacobian_construction (t : S.σ) (l : S.σ ⊕ S.ν) : (derivation_on_polynomials S) t (X l) = (derivation_coefficient_map_derivation_jacobian_construction S) t l := by
  rw [derivation_expansion_derivation_jacobian_construction]
  simp [pderiv_X, Pi.single_apply]

theorem derivation_on_rho (t : S.σ) (i : S.ν) : (derivation_on_polynomials S) t ((lift_relations_to_mv_polynomial S) i) = 0 := by
  have h : Matrix.mulVec (jacobian_matrix_of_relations S) (Matrix.mulVec (jacobian_matrix_of_relations S).adjugate fun i => pderiv (.inl t) ((lift_relations_to_mv_polynomial S) i)) =
      (jacobian_matrix_of_relations S).det • fun i => pderiv (.inl t) ((lift_relations_to_mv_polynomial S) i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : ∀ w : S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ,
      Matrix.mulVec (jacobian_matrix_of_relations S) w = (jacobian_matrix_of_relations S).det • (fun i => pderiv (.inl t) ((lift_relations_to_mv_polynomial S) i)) →
      ∑ x, w x * pderiv (.inr x) ((lift_relations_to_mv_polynomial S) i) = (jacobian_matrix_of_relations S).det * pderiv (.inl t) ((lift_relations_to_mv_polynomial S) i) := by
    intro w hw
    have := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [derivation_expansion_derivation_jacobian_construction, Fintype.sum_sum_type]
  simp only [derivation_coefficient_map_derivation_jacobian_construction, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, Finset.sum_neg_distrib]
  rw [key _ h]
  ring

theorem lead_neq_beta_inl (hl : S.lead_is_section lead) (t : S.independent_pair_structure lead) (s : S.σ) : lead (S.β (.inl s)) ≠ t.1 := by
  intro h
  apply t.2
  have := hl s
  rw [h] at this
  rw [this, h]

theorem derivation_preserves_ideal_derivation_jacobian_construction (hl : S.lead_is_section lead) (t : S.independent_pair_structure lead) :
    ∀ a ∈ (relation_ideal S) lead, (derivation_on_polynomials S) t.1 a ∈ (relation_ideal S) lead := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · rw [derivation_on_rho]; exact zero_mem _
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, derivation_on_variable_derivation_jacobian_construction]
      simp only [derivation_coefficient_map_derivation_jacobian_construction, Sum.elim_inl, if_neg ((lead_neq_beta_inl S) lead hl t s)]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

theorem det_aeval_commute {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) :
    aeval x (jacobian_matrix_of_relations S).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [jacobian_matrix_of_relations, lift_relations_to_mv_polynomial, pderiv_map, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [aeval_map_algebraMap]

theorem aeval_rho_i {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) (i : S.ν) :
    aeval x ((lift_relations_to_mv_polynomial S) i) = aeval x (S.ρ i) := by
  rw [lift_relations_to_mv_polynomial, aeval_map_algebraMap]

end bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.def_main_prop
