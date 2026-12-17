import Proofs.cone_lift_iterate_bounds
import Proofs.degree_bound_growth_iterate

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open diophantine_approximation_height_bounds MvPolynomial NumberField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

variable {n r : ℕ}

abbrev transcendence_cone_data.to_pair (X : transcendence_cone_data n) (x : Fin (r + 1) → X.K) (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) : Pair where
  K := X.K
  M := r
  x := x
  x_zero := h₀
  x_ne := hx
  adjoin_eq_top_4 := top
  n := n
  shift_deriv := X.D
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

section
variable {X : transcendence_cone_data n} {x : Fin (r + 1) → X.K} (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) {T : Fin n → Fin (r + 1)}

theorem transcendence_cone_data.pair_preserves_structure_under_map (hT : x ∘ T = X.τ) {s : ℕ} (h : X.good_tuple_structure_truncated_gauge_approximation s x) :
    pair_good_condition s (X.to_pair x h₀ hx top) T ∧ constructible_set_conclusion_bundle.pair_orthogonality_condition (X.to_pair x h₀ hx top) T := by
  refine ⟨⟨h.1, hT ▸ X.basis.1, fun b => hT ▸ h.2 b, fun _ => ⟨by simp, ?_⟩⟩, fun i j => ?_⟩
  · simpa [MvPolynomial.support_one] using Nat.one_le_two_pow
  · simpa [← hT, @eq_comm _ i j] using X.dual j i

theorem transcendence_cone_data.pair_degree_function_equality (u : Fin n → X.K) : (X.to_pair x h₀ hx top).determinant_ratio u = log_sum_over_places X.D u :=
  (Matrix.det_transpose _).symm
end

theorem iterate_bound_two_b_plus_two {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (s : ℕ) : 2 * s + 2 ≤ G^[2] s := by
  have h₁ : s + 2 ≤ G^[1] s := hG.grows_at_least_b_plus_two s
  have h₂ : s + 2 + (s + 2) ≤ G^[2] s := hG.c_plus_8_le_C h₁ h₁
  omega

theorem cone_generating_tuple_property.cone_generator_existence (present : cone_generating_tuple_property) (X : transcendence_cone_data n) {s : ℕ} (hs : has_rational_expansion s X.τ) :
    ∃ (r : ℕ) (x : Fin (r + 1) → X.K) (T : Fin n → Fin (r + 1)), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ gen x = ⊤ ∧ x ∘ T = X.τ ∧
      X.good_tuple_structure_truncated_gauge_approximation (2 * s + 2) x := by
  obtain ⟨d, y, T, inj, zero, one, top, hT, hy⟩ := (present n X).2 s hs
  have ne : ∀ i, T i ≠ 0 := fun i h => X.basis.1.ne_zero i (by rw [← hT]; simp [h, zero])
  refine ⟨d, y ∘ Fin.succ, fun i => (T i).pred (ne i), one, fun b h => Fin.succ_ne_zero b (inj (h.trans zero.symm)),
    top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_)), ?_, (Nat.le_succ _).trans hy.1, fun b => hy.2 _⟩
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [zero]
    exact zero_mem _
  · ext i
    simp [← hT]

section
variable {K E ι : Type} [Field K] [Field E] [NumberField E] (w : valuation_subring_data_reduced_basis_valuation E)

theorem norm_eq_determinant : distance_completeness.valuation_subring_data_reduced_basis_valuation.norm w = w.norm := funext fun _ => by cases w <;> rfl

theorem height_log_norm_formula_2 : distance_completeness.valuation_subring_data_reduced_basis_valuation.cone_height w = w.cone_height := by cases w <;> rfl

theorem bound_formula_finite_places (N : ℕ+) : distance_completeness.valuation_subring_data_reduced_basis_valuation.bound w N = w.bound N := by
  rw [distance_completeness.valuation_subring_data_reduced_basis_valuation.bound, valuation_subring_data_reduced_basis_valuation.bound, norm_eq_determinant]

theorem cone_val_eq_map (u : ι → E) : distance_completeness.cone_relative_height w u = w.cone_relative_height u := by
  rw [distance_completeness.cone_relative_height, valuation_subring_data_reduced_basis_valuation.cone_relative_height, norm_eq_determinant, height_log_norm_formula_2]

omit [NumberField E] in
theorem val_one_eq (z : ring_hom_data K E) : (⟨z.A, z.φ⟩ : pointed_stalk_hom K E).val = z.val := rfl

theorem cone_map_id_eq_id : distance_completeness.nat_factorial = nat_factorial := rfl
end

theorem cone_map_preserves_property (h : distance_completeness.main_hypotheses_bundle_main_approximation_theorem) : main_hypotheses_bundle_main_approximation_theorem := fun F _ _ => by
  simpa only [norm_eq_determinant, height_log_norm_formula_2, bound_formula_finite_places] using h F

end bounded_height_framework.height_bound_conjectures_2.Cone
