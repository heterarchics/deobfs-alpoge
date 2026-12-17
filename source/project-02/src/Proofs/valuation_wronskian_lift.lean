module
public import Proofs.iterated_growth_bound
public import Proofs.degree_bound_growth
public import Proofs.vandermonde_valuation_derivation
public import Proofs.degree_ratio_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations

namespace gaussian_space_structure

theorem valuation_maximizer_exists (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = pair_key_from_index P l) (O : ValuationSubring P.K) (b : Fin (P.M + 1)) :
    ∃ I : Fin P.n → Fin t, P.determinant_ratio (u ∘ I) ≠ 0 ∧
      ∀ J : Fin P.n → Fin t,
        O.valuation (P.determinant_ratio (u ∘ J)) ≤ O.valuation (P.determinant_ratio (u ∘ I)) := by
  obtain ⟨σ, hσ⟩ := pair_matrix_nonsingular_det P b
  have : Nonempty (Fin t) := ⟨ι 0⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun J : Fin P.n → Fin t => O.valuation (P.determinant_ratio (u ∘ J))
  refine ⟨I, fun h => ?_, hI⟩
  have h₁ := hI fun i => ι (pair_index_equiv P.M (0, b, σ i))
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
  have hu : (u ∘ fun i => ι (pair_index_equiv P.M (0, b, σ i))) = fun i => P.x (σ i) / P.x b := by
    funext i
    simp [hι, pair_ratio_case_zero]
  rw [hu, Pair.determinant_ratio] at h₁
  have h₂ : (Matrix.of fun i j => P.shift_deriv j (P.x (σ i) / P.x b) / (P.x (σ i) / P.x b)) =
      Matrix.of fun i j => (P.x (σ i) / P.x b)⁻¹ * P.shift_deriv j (P.x (σ i) / P.x b) := by
    ext i j
    simp [div_eq_inv_mul]
  have h₃ := Matrix.det_mul_column (fun i => (P.x (σ i) / P.x b)⁻¹)
    (Matrix.of fun i j => P.shift_deriv j (P.x (σ i) / P.x b))
  simp only [Matrix.of_apply] at h₃
  rw [h₂, h₃] at h₁
  refine hσ ((mul_eq_zero.1 h₁).resolve_left ?_)
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (div_ne_zero (P.x_ne _) (P.x_ne _))

end gaussian_space_structure

theorem lift_preserves_pair_bound_instance : lift_preserves_pair_bound := by
  intro _ _ G G' hL f_is_additive main_result_height_bound_roth_theorem_6 alg unit g P T m k N f hP hf
  obtain ⟨t, ht, u, hu, ⟨ι, hι⟩, hlist⟩ := gaussian_space_structure.lift_existence_of_special_elements hL f_is_additive main_result_height_bound_roth_theorem_6 hP
  refine ⟨t, ht, u, hu, fun O b hQ hx => ?_⟩
  by_cases hD : ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  · obtain ⟨j, hj⟩ := hD
    obtain ⟨I, h₀, hf', hunit⟩ := gaussian_space_structure.denominator_clearing_pair_derivation_vandermonde P u ι hι f hf O b hQ hx hj
    exact ⟨I, h₀, hf', fun _ => hunit⟩
  obtain ⟨I, h₀, hmax⟩ := gaussian_space_structure.valuation_maximizer_exists P u ι hι O b
  obtain ⟨q, hq⟩ := grid_element_is_image P O b hQ hx
  refine ⟨I, h₀, fun i => ?_, fun h => absurd h hD⟩
  have hbound : ∀ i a, bounded_dependence_with_constant (G (G (G g))) (P.x ∘ T) a →
      gaussian_space_structure.pair_derivation P (u ∘ I) i a / a ∈ O := by
    intro i a ha
    obtain ⟨l, rfl⟩ := hlist a ha
    have h := gaussian_space_structure.vandermonde_update_formula P (u ∘ I) h₀ i (u l)
    rw [← Function.comp_update] at h
    rw [← O.valuation_le_one_iff, eq_div_of_mul_eq h₀ h.symm, map_div₀]
    exact div_le_one_of_le₀ (hmax _) zero_le
  obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
  rw [← div_div, heq, gaussian_space_structure.sum_prod_div_distrib]
  refine sum_mem fun a _ =>
    mul_mem (element_in_subring_from_local_valuation_condition P O b hQ hx q hq (hc a)) (prod_mem fun e _ => ?_)
  exact gaussian_space_structure.valuation_membership_main_pair_derivation_vandermonde hL.1 f_is_additive alg unit hP O b hQ hx q hq _ h₀ hbound
    (w a e) (hw a e)

end bounded_height_framework.derivation_valuation_main
