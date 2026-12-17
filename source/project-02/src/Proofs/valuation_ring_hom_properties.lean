module
public import Proofs.finite_place_valuation_2
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.height_function_valuation_bounds
open NumberField MvPolynomial bounded_height_framework.V

section Point
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

theorem val_agrees_with_phi_height_bound_roth_theorem_2 {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  simp [pointed_stalk_hom.val, ha]

theorem val_add_height_bound_valuation_framework {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.add_mem ha hb), val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z hb, ← map_add]
  rfl

theorem valuation_val_mul {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.mul_mem ha hb), val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z hb, ← map_mul]
  rfl

theorem val_subtraction {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.sub_mem ha hb), val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z hb, ← map_sub]
  rfl

theorem ring_hom_preserves_one_discriminant_height_main : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.one_mem, ← map_one z.φ]
  rfl

theorem valuation_zero_at_zero_valuation_residue_field_approximation : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.zero_mem, ← map_zero z.φ]
  rfl

variable {k : Type} [Field k] [Algebra k K] {r : ℕ}

def ring_hom_of_val (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

variable {z} (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A)
include hk hy

theorem aeval_fin_bot_in_adjoin (p : MvPolynomial (Fin (r + 1)) k) : aeval y p ∈ z.A := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact z.A.add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact z.A.mul_mem hp (hy l)

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 (p : MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y p) = eval₂ (ring_hom_of_val z hk) (fun l => z.val (y l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eval₂_C, val_agrees_with_phi_height_bound_roth_theorem_2 z (hk a)]
    rfl
  | add p q hp hq =>
    rw [map_add, val_add_height_bound_valuation_framework z (aeval_fin_bot_in_adjoin hk hy p) (aeval_fin_bot_in_adjoin hk hy q), hp, hq, eval₂_add]
  | mul_X p l hp =>
    rw [map_mul, aeval_X, valuation_val_mul z (aeval_fin_bot_in_adjoin hk hy p) (hy l), hp, eval₂_mul, eval₂_X]

theorem finite_place_bound_on_aeval [NumberField F] (w : FinitePlace F) (R : ℕ) (p : MvPolynomial (Fin (r + 1)) k)
    (hp : ∀ m, w ((R : F) * ring_hom_of_val z hk (p.coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (z.val (aeval y p)) ≤ 1 := by
  letI : Algebra k F := (ring_hom_of_val z hk).toAlgebra
  have h := number_theoretic_property_implies_schwarz_lemma.finite_place_aeval_bound w (R : F) p (fun l => z.val (y l)) hp hw
  rw [valuation_commutes_with_aeval_algebraic_independence_derivations_2 hk hy, ← map_mul]
  exact h

theorem eval_sum_mul_eq_sum_eval_mul {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y (∑ i, a i * τ i)) = ∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i)) := by
  rw [valuation_commutes_with_aeval_algebraic_independence_derivations_2 hk hy, eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, valuation_commutes_with_aeval_algebraic_independence_derivations_2 hk hy, valuation_commutes_with_aeval_algebraic_independence_derivations_2 hk hy]

end Point

theorem exists_rep_in_span_ker {k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ} {y : Fin (r + 1) → K}
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {p : MvPolynomial (Fin (r + 1)) k}
    (hp : p ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval y : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) :
    ∃ a : ι' → MvPolynomial (Fin (r + 1)) k, aeval y p = aeval y (∑ i, a i * τ i) := by
  obtain ⟨q, hq, κ, hκ, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hq
  exact ⟨a, by rw [map_add, RingHom.mem_ker.1 hκ, add_zero]⟩


end valuation_height_bounds_3.derivation_height_main.height_function_valuation_bounds
