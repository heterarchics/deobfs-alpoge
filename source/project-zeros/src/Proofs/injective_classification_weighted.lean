module
public import Proofs.capped_ratio_index
public import Proofs.admissible_valuation_limit
public import Proofs.finitely_supported_pick

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {hp_decomp : Type} [Fintype hp_decomp]

def injective_classification_in_set (cls : hp_decomp → OnePoint K) (A : Set (OnePoint K)) {k : ℕ} (x : Fin k → hp_decomp) : Prop :=
  Function.Injective (cls ∘ x) ∧ ∀ j, cls (x j) ∈ A

open Classical in
def weighted_sum_from_classification (cls : hp_decomp → OnePoint K) (approximation_step_frobenius_approximation_convergence : hp_decomp → weight_support_and_adic_conditions M) {k : ℕ} (x : Fin k → hp_decomp) : linear_recurrence_and_polynomial_bounds p M :=
  complex_place_gaussian_factor p (Finset.univ.image (cls ∘ x)) fun v => if h : ∃ j, cls (x j) = v then approximation_step_frobenius_approximation_convergence (x h.choose) else 0

variable {p}

open Classical in
theorem expected_squared_norm_bound [Nonempty hp_decomp] (cls : hp_decomp → OnePoint K) (approximation_step_frobenius_approximation_convergence : hp_decomp → weight_support_and_adic_conditions M) (A : Set (OnePoint K)) (k : ℕ)
    (Ψ : OnePoint K → linear_recurrence_and_polynomial_bounds p M → ℝ) {ℓ mirror_pair_fn ε : ℝ} (almost_every : ∀ θ, norm_from_origin (approximation_step_frobenius_approximation_convergence θ) ≤ ℓ)
    (hΨ : ∀ s w w', Ψ s w - Ψ s w' ≤ mirror_pair_fn * dist w w') (h_mem_prime_factors : 0 ≤ mirror_pair_fn) (hε : 0 ≤ ε)
    (hyp : ∀ w : linear_recurrence_and_polynomial_bounds p M, norm_from_origin w ≤ k * ℓ → ∀ A' ⊆ A,
      (𝔼 θ, if cls θ ∈ A' then martingale_type_via_monotone_linear_growth.lipschitz_extension (cls θ) (approximation_step_frobenius_approximation_convergence θ) w - Ψ (cls θ) w else 0) ≤ ε) :
    (𝔼 x : Fin k → hp_decomp, if injective_classification_in_set cls A x then norm_from_origin (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x) ^ 2 else 0) ≤
      (𝔼 x : Fin k → hp_decomp, if injective_classification_in_set cls A x then
          (∑ j, Ψ (cls (x j)) (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x)) - (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x).sup_value else 0) +
        k * (ε + ℓ ^ 2 + ℓ * mirror_pair_fn) := by
  classical
  have hℓ : 0 ≤ ℓ := (norm_nonneg_normed_cone_structure_3 _).trans (almost_every (Classical.arbitrary hp_decomp))
  have hc0 : 0 ≤ ℓ ^ 2 + ℓ * mirror_pair_fn := by positivity
  set T : Fin k → (Fin k → hp_decomp) → ℝ := fun j x =>
    martingale_type_via_monotone_linear_growth.lipschitz_extension (cls (x j)) (approximation_step_frobenius_approximation_convergence (x j)) (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x) - Ψ (cls (x j)) (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x) with hT
  have existence_special_eigenvector : ∀ x : Fin k → hp_decomp, (if injective_classification_in_set cls A x then norm_from_origin (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x) ^ 2 else 0) =
      (if injective_classification_in_set cls A x then (∑ j, Ψ (cls (x j)) (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x)) - (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x).sup_value
        else 0) + ∑ j, (if injective_classification_in_set cls A x then T j x else 0) := by
    intro x
    by_cases hg : injective_classification_in_set cls A x
    · simp only [if_pos hg]
      have bilinear_form_action_on_basis : weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x = finitely_supported_from_class_map p cls approximation_step_frobenius_approximation_convergence x := by
        unfold weighted_sum_from_classification finitely_supported_from_class_map
        congr
        funext v
        unfold pick_value_by_class
        congr
      have H : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure (Finset.univ.image (cls ∘ x)) (pick_value_by_class cls approximation_step_frobenius_approximation_convergence x) (finitely_supported_from_class_map p cls approximation_step_frobenius_approximation_convergence x) :=
        limit_satisfies_property p (Finset.univ.image (cls ∘ x)) (pick_value_by_class cls approximation_step_frobenius_approximation_convergence x)
      rw [← bilinear_form_action_on_basis] at H
      have hs : ∑ v ∈ Finset.univ.image (cls ∘ x), martingale_type_via_monotone_linear_growth.lipschitz_extension v (pick_value_by_class cls approximation_step_frobenius_approximation_convergence x v) (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x) =
          ∑ i, martingale_type_via_monotone_linear_growth.lipschitz_extension (cls (x i)) (approximation_step_frobenius_approximation_convergence (x i)) (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x) :=
        sum_image_eq_sum_index_injective approximation_step_frobenius_approximation_convergence hg.1 (fun v z => martingale_type_via_monotone_linear_growth.lipschitz_extension v z (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x))
      have e1 : norm_from_origin (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x) ^ 2 =
          (∑ i, martingale_type_via_monotone_linear_growth.lipschitz_extension (cls (x i)) (approximation_step_frobenius_approximation_convergence (x i)) (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x)) - (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x).sup_value := by
        rw [← H.eq]
        unfold martingale_type_via_monotone_linear_growth.divisibility_relation
        rw [hs]
      rw [e1]
      simp only [hT]
      rw [Finset.sum_sub_distrib]
      ring
    · simp [if_neg hg]
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → hp_decomp, if injective_classification_in_set cls A x then T j x else 0) ≤
      ε + (ℓ ^ 2 + ℓ * mirror_pair_fn) := by
    intro j
    rw [← expectation_update_invariant j]
    refine (Finset.expect_le_expect fun x _ => ?_).trans
      (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
    set y : {i // i ≠ j} → hp_decomp := fun i => x i with hy
    set w := finitely_supported_from_class_map p cls approximation_step_frobenius_approximation_convergence y with hw
    set parametric_solver_property : Prop := Function.Injective (cls ∘ y) ∧ ∀ i, cls (y i) ∈ A with h_comap_aeval
    set A' : Set (OnePoint K) := if parametric_solver_property then A \ Set.range (cls ∘ y) else ∅ with hA'
    have h_subset_2 : A' ⊆ A := by
      simp only [hA']
      split_ifs
      · exact Set.diff_subset
      · exact Set.empty_subset _
    have h_prod_bound : ∀ θ, (fun i : {i // i ≠ j} => Function.update x j θ i) = y :=
      fun θ => funext fun i => Function.update_of_ne i.2 _ _
    have cone_satisfaction : ∀ θ, injective_classification_in_set cls A (Function.update x j θ) ↔ cls θ ∈ A' := by
      intro θ
      constructor
      · rintro ⟨hinj, opaque_X_property_from_group_data⟩
        have hG : parametric_solver_property := by
          refine ⟨fun a b hab => Subtype.ext (@hinj a b ?_), fun i => ?_⟩
          · simpa [hy, Function.comp, Function.update_of_ne a.2, Function.update_of_ne b.2] using hab
          · simpa [hy, Function.update_of_ne i.2] using opaque_X_property_from_group_data i
        simp only [hA', if_pos hG]
        refine ⟨by simpa using opaque_X_property_from_group_data j, ?_⟩
        rintro ⟨i, hi⟩
        apply i.2
        apply hinj
        simpa [hy, Function.comp, Function.update_of_ne i.2] using hi
      · intro hθ
        by_cases hG : parametric_solver_property
        · simp only [hA', if_pos hG] at hθ
          obtain ⟨theta_le_ssup, h_bounded_dependence_2⟩ := hθ
          obtain ⟨hinj, opaque_X_property_from_group_data⟩ := hG
          refine ⟨fun a b hab => ?_, fun i => ?_⟩
          · by_cases ha : a = j <;> by_cases hb : b = j
            · rw [ha, hb]
            · exfalso
              apply h_bounded_dependence_2
              refine ⟨⟨b, hb⟩, ?_⟩
              subst ha
              simpa [hy, Function.comp, Function.update_of_ne hb] using hab.symm
            · exfalso
              apply h_bounded_dependence_2
              refine ⟨⟨a, ha⟩, ?_⟩
              subst hb
              simpa [hy, Function.comp, Function.update_of_ne ha] using hab
            · have := @hinj ⟨a, ha⟩ ⟨b, hb⟩
                (by simpa [hy, Function.comp, Function.update_of_ne ha, Function.update_of_ne hb] using hab)
              exact congrArg Subtype.val this
          · by_cases hi : i = j
            · subst hi
              simpa using theta_le_ssup
            · simpa [hy, Function.update_of_ne hi] using opaque_X_property_from_group_data ⟨i, hi⟩
        · simp only [hA', if_neg hG] at hθ
          exact hθ.elim
    have hwn : norm_from_origin w ≤ k * ℓ := by
      refine (norm_finitely_supported_bounded cls y hℓ almost_every).trans (mul_le_mul_of_nonneg_right ?_ hℓ)
      exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin k))
    have h_eq_exp : ∀ θ, (if injective_classification_in_set cls A (Function.update x j θ) then T j (Function.update x j θ) else 0) ≤
        (if cls θ ∈ A' then martingale_type_via_monotone_linear_growth.lipschitz_extension (cls θ) (approximation_step_frobenius_approximation_convergence θ) w - Ψ (cls θ) w else 0) +
          (if cls θ ∈ A' then ℓ ^ 2 + ℓ * mirror_pair_fn else 0) := by
      intro θ
      by_cases hg : injective_classification_in_set cls A (Function.update x j θ)
      · have hθ : cls θ ∈ A' := (cone_satisfaction θ).1 hg
        rw [if_pos hg, if_pos hθ, if_pos hθ]
        have hxj : Function.update x j θ j = θ := by simp
        have hd : dist (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence (Function.update x j θ)) w ≤ norm_from_origin (approximation_step_frobenius_approximation_convergence θ) := by
          have h1 := dist_remove_one_bounded (p := p) approximation_step_frobenius_approximation_convergence hg.1 j
          rw [h_prod_bound θ, hxj] at h1
          have bilinear_form_action_on_basis : weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence (Function.update x j θ) = finitely_supported_from_class_map p cls approximation_step_frobenius_approximation_convergence (Function.update x j θ) := by
            unfold weighted_sum_from_classification finitely_supported_from_class_map
            congr
            funext v
            unfold pick_value_by_class
            congr
          rw [bilinear_form_action_on_basis]
          exact h1
        have hd' : dist (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence (Function.update x j θ)) w ≤ ℓ := hd.trans (almost_every θ)
        simp only [hT, hxj]
        have c1 := martingale_type_via_monotone_linear_growth.eval_lipschitz_bound_evaluation_continuity_lipschitz (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence (Function.update x j θ)) w (cls θ) (approximation_step_frobenius_approximation_convergence θ)
        have c2 := hΨ (cls θ) w (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence (Function.update x j θ))
        rw [dist_comm] at c2
        have m1 : norm_from_origin (approximation_step_frobenius_approximation_convergence θ) * dist (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence (Function.update x j θ)) w ≤ ℓ * ℓ :=
          mul_le_mul (almost_every θ) hd' dist_nonneg hℓ
        have double_poly_map : mirror_pair_fn * dist (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence (Function.update x j θ)) w ≤ mirror_pair_fn * ℓ :=
          mul_le_mul_of_nonneg_left hd' h_mem_prime_factors
        have eval_rename_sum_inr_eq_aeval_map : ℓ ^ 2 + ℓ * mirror_pair_fn = ℓ * ℓ + mirror_pair_fn * ℓ := by ring
        rw [eval_rename_sum_inr_eq_aeval_map]
        linarith
      · have hθ : cls θ ∉ A' := fun h => hg ((cone_satisfaction θ).2 h)
        rw [if_neg hg, if_neg hθ, if_neg hθ, add_zero]
    calc (𝔼 θ, if injective_classification_in_set cls A (Function.update x j θ) then T j (Function.update x j θ) else 0)
        ≤ 𝔼 θ, ((if cls θ ∈ A' then martingale_type_via_monotone_linear_growth.lipschitz_extension (cls θ) (approximation_step_frobenius_approximation_convergence θ) w - Ψ (cls θ) w else 0) +
            (if cls θ ∈ A' then ℓ ^ 2 + ℓ * mirror_pair_fn else 0)) := Finset.expect_le_expect fun θ _ => h_eq_exp θ
      _ = (𝔼 θ, if cls θ ∈ A' then martingale_type_via_monotone_linear_growth.lipschitz_extension (cls θ) (approximation_step_frobenius_approximation_convergence θ) w - Ψ (cls θ) w else 0) +
            𝔼 θ, (if cls θ ∈ A' then ℓ ^ 2 + ℓ * mirror_pair_fn else 0) := Finset.expect_add_distrib _ _ _
      _ ≤ ε + (ℓ ^ 2 + ℓ * mirror_pair_fn) := by
          gcongr
          · exact hyp w hwn A' h_subset_2
          · refine (Finset.expect_le_expect fun θ _ => ?_).trans
              (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
            split_ifs
            · exact le_rfl
            · exact hc0
  calc (𝔼 x : Fin k → hp_decomp, if injective_classification_in_set cls A x then norm_from_origin (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x) ^ 2 else 0)
      = 𝔼 x : Fin k → hp_decomp, ((if injective_classification_in_set cls A x then (∑ j, Ψ (cls (x j)) (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x)) -
          (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x).sup_value else 0) + ∑ j, (if injective_classification_in_set cls A x then T j x else 0)) :=
        Finset.expect_congr rfl fun x _ => existence_special_eigenvector x
    _ = (𝔼 x : Fin k → hp_decomp, if injective_classification_in_set cls A x then (∑ j, Ψ (cls (x j)) (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x)) -
          (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x).sup_value else 0) + ∑ j, 𝔼 x : Fin k → hp_decomp, (if injective_classification_in_set cls A x then T j x else 0) := by
        rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    _ ≤ (𝔼 x : Fin k → hp_decomp, if injective_classification_in_set cls A x then (∑ j, Ψ (cls (x j)) (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x)) -
          (weighted_sum_from_classification p cls approximation_step_frobenius_approximation_convergence x).sup_value else 0) + ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * mirror_pair_fn)) := by
        gcongr with j
        exact hj j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end additive_combinatorics_sieve
