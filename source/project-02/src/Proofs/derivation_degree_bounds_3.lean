module
public import Proofs.derivation_extension_kernel
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.transcendence_derivation_height
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem aeval_preserves_subring_ball_containment_transcendence {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) {σ : Type} (w : σ → K)
    (hw : ∀ i, w i ∈ L) (P : MvPolynomial σ ℤ) : aeval w P ∈ L := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem L a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hw i)

theorem derivation_preserves_field_and_degree_bound {G : ℕ → ℕ} (hG : has_nat_size.entropy_admissibility G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} (hτ : Fintype.card τ ≤ g)
    (L : IntermediateField ℚ K) (hyL : ∀ i, y i ∈ L) (D : Derivation ℚ K K)
    (hD : ∀ i, D (y i) ∈ L ∧ bounded_dependence_with_constant g y (D (y i))) {x : K} (hx : x ∈ L) (hs : bounded_dependence_with_constant g y x) :
    D x ∈ L ∧ bounded_dependence_with_constant (G g) y (D x) := by
  let B : alg_indep_data_algebraic_independence_bounding := { K := K, τ := τ, y := y, indep := hy }
  refine ⟨?_, (hG.2.2.2.2.2.2.2.1 : has_nat_size.derivation_preserves_bound G) B g D x ⟨hτ, hτ, fun i => (hD i).2⟩ hs⟩
  obtain ⟨P, -, hP0, hP1⟩ := (hG.2.2.2.2.2.2.1 : has_nat_size.finite_dg_structure G) B g x hs
  have h_witness_29 : ∀ o : Option τ, o.elim x y ∈ L := by
    rintro (_ | i)
    · exact hx
    · exact hyL i
  have hchain := derivation_extension_and_kernel_structure.phi_aeval_comp (D.restrictScalars ℤ) (fun o : Option τ => o.elim x y) P
  rw [show aeval (fun o : Option τ => o.elim x y) P = 0 from hP0, map_zero, Fintype.sum_option] at hchain
  simp only [Derivation.coe_restrictScalars, smul_eq_mul, Option.elim_none, Option.elim_some] at hchain
  have kernel_nonzero : aeval (fun o : Option τ => o.elim x y) (pderiv none P) ≠ 0 := hP1
  have rep_zero_witness : D x = -(∑ i, aeval (fun o : Option τ => o.elim x y) (pderiv (some i) P) * D (y i)) /
      aeval (fun o : Option τ => o.elim x y) (pderiv none P) := by
    rw [eq_div_iff kernel_nonzero]
    linear_combination -hchain
  rw [rep_zero_witness]
  exact div_mem (neg_mem (sum_mem fun i _ => mul_mem (aeval_preserves_subring_ball_containment_transcendence L _ h_witness_29 _) (hD i).1))
    (aeval_preserves_subring_ball_containment_transcendence L _ h_witness_29 _)

end valuation_height_bounds_3.derivation_height_main.transcendence_derivation_height
