module
public import Proofs.capped_ratio_index
public import Proofs.admissible_valuation_limit

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {hp_decomp : Type}

open Classical in
def pick_value_by_class {ι : Type} (cls : hp_decomp → OnePoint K) (scaled_ker_projection : hp_decomp → filtration_structure_filtration_weight_decomposition M) (y : ι → hp_decomp) (v : OnePoint K) : filtration_structure_filtration_weight_decomposition M :=
  if h : ∃ i, cls (y i) = v then scaled_ker_projection (y h.choose) else 0

open Classical in
def finitely_supported_from_class_map {ι : Type} [Fintype ι] (cls : hp_decomp → OnePoint K) (scaled_ker_projection : hp_decomp → filtration_structure_filtration_weight_decomposition M) (y : ι → hp_decomp) : linear_recurrence_and_polynomial_bounds p M :=
  omega_comap p (Finset.univ.image (cls ∘ y)) (pick_value_by_class cls scaled_ker_projection y)

variable {p}

theorem pick_value_at_class_of_injective {ι : Type} {cls : hp_decomp → OnePoint K} (scaled_ker_projection : hp_decomp → filtration_structure_filtration_weight_decomposition M) {y : ι → hp_decomp}
    (hy : Function.Injective (cls ∘ y)) (i : ι) : pick_value_by_class cls scaled_ker_projection y (cls (y i)) = scaled_ker_projection (y i) := by
  classical
  have h : ∃ i', cls (y i') = cls (y i) := ⟨i, rfl⟩
  unfold pick_value_by_class
  rw [dif_pos h]
  have hi : h.choose = i := hy h.choose_spec
  rw [hi]

open Classical in
theorem sum_image_eq_sum_index_injective {ι : Type} [Fintype ι] {cls : hp_decomp → OnePoint K} (scaled_ker_projection : hp_decomp → filtration_structure_filtration_weight_decomposition M) {y : ι → hp_decomp}
    (hy : Function.Injective (cls ∘ y)) (f : OnePoint K → filtration_structure_filtration_weight_decomposition M → ℝ) :
    ∑ v ∈ Finset.univ.image (cls ∘ y), f v (pick_value_by_class cls scaled_ker_projection y v) = ∑ i, f (cls (y i)) (scaled_ker_projection (y i)) := by
  classical
  rw [Finset.sum_image (fun a _ b _ h => hy h)]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, pick_value_at_class_of_injective scaled_ker_projection hy i]

open Classical in
theorem dist_remove_one_bounded {ι : Type} [Fintype ι] [DecidableEq ι] {cls : hp_decomp → OnePoint K} (scaled_ker_projection : hp_decomp → filtration_structure_filtration_weight_decomposition M) {y : ι → hp_decomp}
    (hy : Function.Injective (cls ∘ y)) (i₀ : ι) :
    dist (finitely_supported_from_class_map p cls scaled_ker_projection y) (finitely_supported_from_class_map p cls scaled_ker_projection fun i : {i // i ≠ i₀} => y i) ≤ p_adic_norm_formula (scaled_ker_projection (y i₀)) := by
  classical
  set y' : {i // i ≠ i₀} → hp_decomp := fun i => y i with hy'
  have coeff_zero_injective : Function.Injective (cls ∘ y') := fun a b h => Subtype.ext (hy h)
  set N := Finset.univ.image (cls ∘ y) with hN
  set N' := Finset.univ.image (cls ∘ y') with hN'
  set z' : OnePoint K → filtration_structure_filtration_weight_decomposition M := fun v => if v = cls (y i₀) then 0 else pick_value_by_class cls scaled_ker_projection y v with hz'
  have hnot : cls (y i₀) ∉ N' := by
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp, not_exists]
    intro i hi
    exact i.2 (hy hi)
  have h_algebraic_indep_2 : N = insert (cls (y i₀)) N' := by
    ext v
    simp only [N, N', Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i = i₀
      · left; rw [h]
      · right; exact ⟨⟨i, h⟩, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨i₀, rfl⟩
      · exact ⟨i, rfl⟩
  have h_log_height_bound_10 : ∀ v ∈ N', z' v = pick_value_by_class cls scaled_ker_projection y' v := by
    intro v boolean_component_weight
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp] at boolean_component_weight
    obtain ⟨i, rfl⟩ := boolean_component_weight
    have kernel_nonzero : cls (y' i) ≠ cls (y i₀) := fun h => i.2 (hy h)
    simp only [z', if_neg kernel_nonzero]
    rw [pick_value_at_class_of_injective scaled_ker_projection coeff_zero_injective i]
    exact pick_value_at_class_of_injective scaled_ker_projection hy (i : ι)
  have h0 : z' (cls (y i₀)) = 0 := by simp [z']
  have algebraic_input : ∀ ξ : linear_recurrence_and_polynomial_bounds p M, martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z' ξ = martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N' (pick_value_by_class cls scaled_ker_projection y') ξ := by
    intro ξ
    unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration
    rw [h_algebraic_indep_2, Finset.sum_insert hnot, h0, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, zero_add,
      Finset.sum_congr rfl fun v boolean_component_weight => by rw [h_log_height_bound_10 v boolean_component_weight]]
  have H := limit_satisfies_property p N (pick_value_by_class cls scaled_ker_projection y)
  have H' := limit_satisfies_property p N' (pick_value_by_class cls scaled_ker_projection y')
  have H'' : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N z' (omega_comap p N' (pick_value_by_class cls scaled_ker_projection y')) :=
    ⟨H'.fin, fun ξ hξ => (algebraic_input ξ).le.trans (H'.le ξ hξ), (algebraic_input _).trans H'.eq⟩
  refine (H.limit_is_lipschitz H'').trans (le_of_eq ?_)
  rw [h_algebraic_indep_2, Finset.sum_insert hnot, h0]
  rw [Finset.sum_eq_zero (fun v boolean_component_weight => ?_), add_zero]
  · rw [pick_value_at_class_of_injective scaled_ker_projection hy i₀]
    rfl
  · have kernel_nonzero : v ≠ cls (y i₀) := fun h => hnot (h ▸ boolean_component_weight)
    simp [z', if_neg kernel_nonzero]

open Classical in
theorem norm_finitely_supported_bounded {ι : Type} [Fintype ι] (cls : hp_decomp → OnePoint K) {scaled_ker_projection : hp_decomp → filtration_structure_filtration_weight_decomposition M} (y : ι → hp_decomp) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (almost_every : ∀ θ, p_adic_norm_formula (scaled_ker_projection θ) ≤ ℓ) : p_adic_norm_formula (finitely_supported_from_class_map p cls scaled_ker_projection y) ≤ Fintype.card ι * ℓ := by
  classical
  unfold finitely_supported_from_class_map
  rw [circumcenter_eq_via_one_point p _ _ OnePoint.infty]
  refine (norm_sum_le_sum_norm_probabilistic_independence_bounds p _ _ _).trans ?_
  have h1 : ∀ v ∈ Finset.univ.image (cls ∘ y), p_adic_norm_formula (pick_value_by_class cls scaled_ker_projection y v) ≤ ℓ := by
    intro v _
    unfold pick_value_by_class
    split_ifs
    · exact almost_every _
    · simpa using hℓ
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have hc : ((Finset.univ.image (cls ∘ y)).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  exact mul_le_mul_of_nonneg_right hc hℓ

theorem expectation_update_invariant {Θ : Type} [Fintype Θ] [Nonempty Θ] {k : ℕ} (j : Fin k) (F : (Fin k → Θ) → ℝ) :
    (𝔼 x : Fin k → Θ, 𝔼 θ : Θ, F (Function.update x j θ)) = 𝔼 x : Fin k → Θ, F x := by
  classical
  let e : (Fin k → Θ) × Θ ≃ (Fin k → Θ) × Θ :=
    { toFun := fun q => (Function.update q.1 j q.2, q.1 j)
      invFun := fun q => (Function.update q.1 j q.2, q.1 j)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : (∑ q : (Fin k → Θ) × Θ, F (Function.update q.1 j q.2)) = ∑ q : (Fin k → Θ) × Θ, F q.1 :=
    Equiv.sum_comp e (fun q => F q.1)
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hΘ : (Fintype.card Θ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, h1]
  rw [← Finset.mul_sum]
  field_simp

end additive_combinatorics_sieve
