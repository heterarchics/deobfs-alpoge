module
public import Proofs.implicit_function_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
open MvPolynomial
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field
open Fintype (card)

namespace implicit_function_correction

theorem property_monotone_degree_transcendence_basis_existence_3_3 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, kernel_nonzero, ⟨total_coeff_degree, hsum⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  exact ⟨H, kernel_nonzero, ⟨total_coeff_degree.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩

theorem grow_function_dominates_power {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega : 1 < b + 2)))
  exact (h1.trans_le (hG.2 b)).le

theorem g_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G (G b) ≤ G^[5] b := by
  have hm : Monotone G^[2] := hG.1.iterate 2
  have h3 : b ≤ G^[3] b := by
    have h := grow_function_dominates_power hG b
    have h' := grow_function_dominates_power hG (G b)
    have h'' := grow_function_dominates_power hG (G (G b))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
    omega
  have h := hm h3
  rw [← Function.iterate_add_apply] at h
  simpa using h

def implicit_function_correction_2 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (s : σ) : σ ⊕ ν → K :=
  Sum.elim (fun t => if s = t then 1 else 0)
    (-((Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))⁻¹.mulVec fun i => aeval x (pderiv (.inl s) (ρ i))))

theorem implicit_function_solution {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (h0 : ∀ i, aeval x (ρ i) = 0)
    (det_bound_divisibility : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) :
    trivial_square_zero_spec ρ x (implicit_function_correction_2 ρ x) := by
  refine ⟨h0, det_bound_divisibility, fun s t => rfl, fun s i => ?_⟩
  set M : Matrix ν ν K := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hM
  set b : ν → K := fun i => aeval x (pderiv (.inl s) (ρ i)) with hb
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 det_bound_divisibility)
  have h_eval_property : M.mulVec (-(M⁻¹.mulVec b)) = -b := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hi := congrFun h_eval_property i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, Matrix.of_apply] at hi
  rw [Fintype.sum_sum_type]
  simp only [implicit_function_correction_2, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∑ j, (-(M⁻¹.mulVec b)) j * aeval x (pderiv (.inr j) (ρ i)) = -b i := by
    rw [← hi]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, hb]; ring

end implicit_function_correction

open implicit_function_correction in
theorem implicit_function_solution_existence_instance : implicit_function_solution_existence := by
  intro G hG hL hT g σ ν _ _ _ _ ρ S X c' x' hcard hρ hS h0 det_bound_divisibility
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := S.U ⊕ S.T, y := S.image_of_e_as_finset c' (x' ∘ .inl), indep := hS.indep }
  have boolean_component_weight := implicit_function_solution ρ x' h0 det_bound_divisibility
  obtain ⟨-, hq, left_kernel_of_one_minus_eps⟩ := hT g σ ν X.K ρ x' _ hcard hρ boolean_component_weight
  have hx : ∀ l, bounded_dependence_with_constant (G g) E.y (x' l) := hS.size.2.1
  have hR := fun z (h : bounded_rational_expression (G g) x' z) => (hL.2.1 E (G g) (σ ⊕ ν)).1 x' z hx h
  refine ⟨implicit_function_correction_2 ρ x', boolean_component_weight, fun s l => ?_, fun I => ?_⟩
  · exact property_monotone_degree_transcendence_basis_existence_3_3 (hR _ (hq s l)) (g_iterate_bound hG g)
  · exact property_monotone_degree_transcendence_basis_existence_3_3 (hR _ (left_kernel_of_one_minus_eps I)) (g_iterate_bound hG g)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
