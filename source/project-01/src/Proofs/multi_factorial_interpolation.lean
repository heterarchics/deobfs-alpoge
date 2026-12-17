import Proofs.nondegenerate_polynomial
set_option autoImplicit false

noncomputable section
open MvPolynomial

namespace derivation_frame_existence.spectral_sl2_analytic
namespace height_bound_implications
variable {n : ℕ}

theorem double_commutator_map {R : Type} [Ring R] [Algebra ℂ R] (ψ : hermitian_complex_structure n →ₐ[ℂ] R) (B : R) (δ : Derivation ℂ (hermitian_complex_structure n) (hermitian_complex_structure n)) (h : ∀ j, B * ψ (X j) = ψ (X j) * B + ψ (δ (X j)))
    (p : hermitian_complex_structure n) : B * ψ p = ψ p * B + ψ (δ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [derivation_C, map_zero, add_zero, algHom_C, Algebra.commutes]
  | add p q a b => rw [map_add, map_add, map_add, mul_add, a, b, add_mul, add_add_add_comm]
  | mul_X p j a =>
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (X j), map_add, map_mul, map_mul, map_mul, ← mul_assoc, a, add_mul, mul_assoc, h, mul_add, mul_assoc, add_assoc]

def factorization_into_roots (a : Fin n →₀ ℕ) : ℂ := ∏ i, ((a i).factorial : ℂ)
theorem multi_factorial_ne_zero (a : Fin n →₀ ℕ) : factorization_into_roots a ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
theorem multi_factorial_succ (a : Fin n →₀ ℕ) (i : Fin n) : factorization_into_roots (a + .single i 1) = factorization_into_roots a * (a i + 1) := by
  have : ∀ j, (((a + .single i 1 : Fin n →₀ ℕ) j).factorial : ℂ) = (a j).factorial * if i = j then (a j + 1 : ℂ) else 1 := fun j => by
    by_cases h : i = j
    · simp [h, Nat.factorial_succ, mul_comm]
    · simp [h]
  simp only [factorization_into_roots, this, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true]

theorem H_det_one {S : Type} [AddCommGroup S] [Module ℂ S] (φ : hermitian_complex_structure n →ₐ[ℂ] Module.End ℂ S) (T : hermitian_complex_structure n →ₗ[ℂ] S) (h : ∀ i p, φ (X i) (T p) = T (pderiv i p)) (g : hermitian_complex_structure n) :
    ∀ (p : hermitian_complex_structure n) (l : hermitian_complex_structure n →ₗ[ℂ] ℂ), (∀ a, factorization_into_roots a * p.coeff a = l (monomial a 1)) → ∃ p' : hermitian_complex_structure n, (∀ a, factorization_into_roots a * p'.coeff a = l (g * monomial a 1)) ∧ φ g (T p) = T p' := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    refine fun p l e => ⟨c • p, fun a => ?_, by rw [algHom_C, Module.algebraMap_end_apply, map_smul]⟩
    rw [C_mul', map_smul, ← e, coeff_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | add g g' a b =>
    intro p l e
    obtain ⟨q, a1, a2⟩ := a p l e
    obtain ⟨q', box_power, box_scalar_multiple⟩ := b p l e
    exact ⟨q + q', fun a => by rw [show (q + q').coeff a = q.coeff a + q'.coeff a by simp, mul_add, a1, box_power, add_mul, map_add], by rw [map_add, LinearMap.add_apply, a2, box_scalar_multiple, map_add]⟩
  | mul_X g i a =>
    intro p l e
    obtain ⟨q, a1, a2⟩ := a (pderiv i p) (l ∘ₗ LinearMap.mulRight ℂ (X i)) fun b => by
      rw [coeff_pderiv, LinearMap.comp_apply, LinearMap.mulRight_apply, ← pow_one (X i : hermitian_complex_structure n), ← monomial_add_single, ← e, multi_factorial_succ]
      ring
    exact ⟨q, fun b => (a1 b).trans (congrArg l (mul_right_comm _ _ _)), by rw [map_mul, Module.End.mul_apply, h, a2]⟩

theorem step_indicator_diff_orthogonal_pair_lattice_steps {d e : ℕ} {G : hermitian_complex_structure n} (h : G.IsHomogeneous e) (b : Fin n →₀ ℕ) :
    homogeneousComponent d (G * monomial b 1) = if d = e + b.degree then G * monomial b 1 else 0 :=
  homogeneousComponent_of_mem (h.mul (isHomogeneous_monomial 1 rfl))
theorem top {d : ℕ} {G : hermitian_complex_structure n} (h : G.IsHomogeneous d) (b : Fin n →₀ ℕ) : homogeneousComponent d (G * monomial b 1) = if 0 = b then G else 0 := by
  rw [step_indicator_diff_orthogonal_pair_lattice_steps h]
  by_cases z : 0 = b
  · simp [← z]
  · rw [if_neg z, if_neg fun q => z ((Finsupp.degree_eq_zero_iff b).1 (by omega)).symm]

theorem ex (d : ℕ) (l : hermitian_complex_structure n →ₗ[ℂ] ℂ) : ∃ p : hermitian_complex_structure n, ∀ a, factorization_into_roots a * p.coeff a = l (homogeneousComponent d (monomial a 1)) := by
  refine ⟨∑ a ∈ (Finsupp.finite_of_degree_le (σ := Fin n) d).toFinset, monomial a (l (homogeneousComponent d (monomial a 1)) / factorization_into_roots a), fun a => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset]
  split_ifs with h
  · exact mul_div_cancel₀ _ (multi_factorial_ne_zero a)
  · rw [homogeneousComponent_of_mem (isHomogeneous_monomial 1 rfl), if_neg fun q => h q.ge, map_zero, mul_zero]
end height_bound_implications
open height_bound_implications

theorem commuting_family_algebraic_separation_implication : entropy_admissibility → pair_sum_zero_structure → coefficient_height_control → algebraic_separation_property := by
  intro _ cm _ n S _ _ M d F ξ φ d1 hφ hF hξ natural_transform_pullback_morphism
  obtain ⟨ψ, hψ⟩ := cm (Fin n) (Module.End ℂ S) (fun i => (1 / 2 : ℂ) • M.c' (.inr i)) fun i j => ((M.alg.comm' _ _).smul_left _).smul_right _
  obtain ⟨T, hT⟩ : ∃ T : hermitian_complex_structure n →ₗ[ℂ] S, ∀ p, T p = ψ p M.w := ⟨LinearMap.applyₗ M.w ∘ₗ ψ.toLinearMap, fun _ => rfl⟩
  have h1 : ∀ i p, φ (X i) (T p) = T (pderiv i p) := fun i p => by
    have := LinearMap.congr_fun (double_commutator_map ψ (φ (X i)) (pderiv i) (fun j => by
      have c := sub_eq_iff_eq_add'.1 (M.alg.commutation_rel (.inr i) (.inr j))
      rw [hφ, hψ]
      by_cases e : i = j
      · simpa [smul_smul, e] using c
      · simpa [smul_smul, e, pderiv_X_of_ne (Ne.symm e)] using c) p) M.w
    rwa [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, ← hT, ← hT, show φ (X i) M.w = 0 by rw [hφ, LinearMap.smul_apply, M.computable_snd_fst_projection, smul_zero],
      map_zero, zero_add] at this
  have h2 : ∀ i p, M.e (.inr i) (T p) = 0 := fun i p => by
    have := LinearMap.congr_fun (double_commutator_map ψ (M.e (.inr i)) 0 (fun j => by
      rw [hψ, Derivation.zero_apply, map_zero, add_zero]
      exact (M.aeval_tower_composition_algebra_tower_analytic_eval _ _).2.1.smul_right _) p) M.w
    rwa [Derivation.zero_apply, map_zero, add_zero, Module.End.mul_apply, Module.End.mul_apply, M.e_w, map_zero, ← hT] at this
  obtain ⟨l, l1, integral_operator_analytic⟩ : ∃ l : hermitian_complex_structure n →ₗ[ℂ] ℂ, l ξ = 1 ∧ ∀ i j, l (X j * pderiv i F) = 0 := by
    obtain ⟨f, f1, pair_zero_eq_eq⟩ := Submodule.exists_le_ker_of_notMem natural_transform_pullback_morphism
    exact ⟨(f ξ)⁻¹ • f, inv_mul_cancel₀ f1, fun i j => mul_eq_zero_of_right _ (pair_zero_eq_eq (Submodule.subset_span ⟨(j, i), rfl⟩))⟩
  obtain ⟨p, hp⟩ := ex d l
  refine ⟨T p, fun i => ⟨h2 i p, ?_⟩, ?_⟩
  · obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := H_det_one φ T h1 (pderiv i F) p (l ∘ₗ homogeneousComponent d) hp
    rw [existence_of_t_and_pi, show q = 0 from MvPolynomial.ext _ _ fun a => (mul_eq_zero.1 ((field_extension_valuation_closure a).trans ?_)).resolve_left (multi_factorial_ne_zero a), map_zero]
    rw [LinearMap.comp_apply]
    by_cases z : a = 0
    · rw [step_indicator_diff_orthogonal_pair_lattice_steps hF.pderiv, z, map_zero, if_neg (by omega), map_zero]
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 z
    obtain ⟨b, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (show 1 ≤ a j from Nat.pos_of_ne_zero hj))
    have g : (X j * pderiv i F).IsHomogeneous d := by
      have := (isHomogeneous_X ℂ j).mul (hF.pderiv (i := i))
      rwa [Nat.add_sub_cancel' d1] at this
    rw [monomial_single_add, pow_one, ← mul_assoc, mul_comm _ (X j), top g]
    split_ifs
    exacts [integral_operator_analytic i j, map_zero l]
  · obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := H_det_one φ T h1 ξ p (l ∘ₗ homogeneousComponent d) hp
    rw [existence_of_t_and_pi, show q = 1 from MvPolynomial.ext _ _ fun a => mul_left_cancel₀ (multi_factorial_ne_zero a) ((field_extension_valuation_closure a).trans ?_), hT, map_one, Module.End.one_apply]
    rw [LinearMap.comp_apply, top hξ, coeff_one]
    split_ifs with z
    · simp [l1, ← z, factorization_into_roots]
    · rw [map_zero, mul_zero]

end derivation_frame_existence.spectral_sl2_analytic
