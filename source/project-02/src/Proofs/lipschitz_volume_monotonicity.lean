import Proofs.multiplicity_chart_invariance

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma bound_transfer_via_cover {U V : structure_with_polynomial_data X n} {J : X → ℂ} (hV : U.graded_automorphism V J) {B : X → ℝ}
    (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) : V.admissible_data_condition_linear_recurrence_and_polynomial_bounds B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨h, -, sym_implies, -⟩ := hV.2.2.1
  refine ⟨r, W, fun i => hV.2.2.2.1 _ (hW i), fun x hx => hpos x ?_⟩
  rw [sym_implies] at hx
  exact hx.1

private lemma basis_decomposition_existence_valuation_dimension_and_covering_bounds {U : structure_with_polynomial_data X n} (hα : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α) {ι : Type} [Fintype ι]
    (Φ : ι → X → ℝ) (hΦ : ∀ i, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (Φ i)) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (k₀ : κ) (F : κ → X → ℝ) (c : ι → κ → ℝ),
      (∀ k, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (F k)) ∧ F k₀ = U.α ∧ ∀ i, Φ i = ∑ k, c i k • F k := by
  classical
  choose l hl using fun i => (Finsupp.mem_span_iff_linearCombination ℝ _ _).1 (hΦ i)
  let T := Finset.univ.biUnion fun i => (l i).support
  refine ⟨Option T, inferInstance, inferInstance, none, fun k => k.elim U.α fun g => g.1.1,
    fun i k => k.elim 0 fun g => l i g.1, ?_, rfl, fun i => ?_⟩
  · rintro (_ | g)
    · exact hα
    · exact g.1.2
  · rw [Fintype.sum_option]
    simp only [Option.elim, zero_smul, zero_add]
    rw [Finset.sum_coe_sort T (fun g => l i g • g.1), ← hl i, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (l i) (Finset.subset_biUnion_of_mem (fun i => (l i).support)
        (Finset.mem_univ i)) (fun g a => a • (g : X → ℝ)) (fun _ _ => zero_smul _ _)]

private lemma functional_linearity_on_span (h_weight_limit_2 : weight_asymptotic_limit_existence) {V : structure_with_polynomial_data X (n + 1)} (hV : V.valid_branch_chart) {κ : Type} [Fintype κ]
    (F : κ → X → ℝ) (hF : ∀ k, V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (F k)) (a : κ → ℝ) :
    V.limit_valuation (∑ k, a k • F k) = ∑ k, a k * V.limit_valuation (F k) := by
  classical
  have hL := (h_weight_limit_2 n X V hV).1
  have h_cong_lift : ∀ s : Finset κ, V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (∑ k ∈ s, a k • F k) := fun s =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hF k)
  suffices h : ∀ s : Finset κ, V.limit_valuation (∑ k ∈ s, a k • F k) = ∑ k ∈ s, a k * V.limit_valuation (F k) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (hL 0 (Submodule.zero_mem _)).2.1 0
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      (hL _ (Submodule.smul_mem _ _ (hF k))).2.2 _ (h_cong_lift s), (hL _ (hF k)).2.1, ih]

omit [TopologicalSpace X] in
private lemma sum_single_update_valuation_dimension_and_covering_bounds_3 {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → X → ℝ) (y : κ → ℝ) (k : κ)
    (t : ℝ) : ∑ j, (y + Pi.single k t : κ → ℝ) j • F j = ∑ j, y j • F j + t • F k := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

private lemma lipschitz_derivative_in_closure (h_approximation_3 : multiplicity_properties) (hSB : scaled_volume_lower_bound_valuation_dimension_and_covering_bounds) (h_im_pos_2 : volume_approximation_by_scaling) (h_smooth_number_bound : lipschitz_gradient_closure)
    {U : structure_with_polynomial_data X (n + 1)} (hU : U.connected_branch_chart) {κ : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (F : κ → X → ℝ) (hF : ∀ k, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (F k)) (hk₀ : F k₀ = U.α) :
    LocallyLipschitz (fun y : κ → ℝ => U.atom_2 (∑ k, y k • F k)) ∧
      ∀ y, 0 < U.atom_2 (∑ k, y k • F k) → DifferentiableAt ℝ (fun y : κ → ℝ => U.atom_2 (∑ k, y k • F k)) y →
        (fun k => fderiv ℝ (fun y : κ → ℝ => U.atom_2 (∑ k, y k • F k)) y (Pi.single k 1)) ∈
          closure {b | ∃ (V : structure_with_polynomial_data X (n + 1)) (J : X → ℂ) (c : ℝ), 0 < c ∧ U.graded_automorphism V J ∧
            b = fun k => c * V.limit_valuation (F k)} := by
  have h_cong_lift : ∀ y : κ → ℝ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (∑ k, y k • F k) := fun y =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
  have reduce_polynomial_identity_to_S : ∀ (y : κ → ℝ) (k : κ) (t : ℝ), 0 ≤ t →
      U.atom_2 (∑ j, y j • F j) ≤ U.atom_2 (∑ j, (y + Pi.single k t : κ → ℝ) j • F j) := by
    intro y k t ht
    have hL := h_approximation_3 n X U _ hU (h_cong_lift y)
    rw [sum_single_update_valuation_dimension_and_covering_bounds_3]
    exact hL.2.2.2.1 (F k) (Submodule.subset_span (hF k)) (hL.2.2.2.2.1 (F k) (hF k)) t ht
  have hmono : Monotone fun y : κ → ℝ => U.atom_2 (∑ k, y k • F k) := by
    intro y y' hyy'
    have h : ∀ s : Finset κ, U.atom_2 (∑ j, y j • F j) ≤
        U.atom_2 (∑ j, (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) j • F j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, show y + (Pi.single a ((y' - y) a) + ∑ k ∈ s, Pi.single k ((y' - y) k)) =
          (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) + Pi.single a ((y' - y) a) by abel]
        exact ih.trans (reduce_polynomial_identity_to_S _ a _ (sub_nonneg.2 (hyy' a)))
    simpa [Finset.univ_sum_single] using h Finset.univ
  refine h_smooth_number_bound κ k₀ _ _ (fun y => (h_approximation_3 n X U _ hU (h_cong_lift y)).1) hmono (fun y => ?_) (fun y hy ε hε => ?_)
  · simpa only [sum_single_update_valuation_dimension_and_covering_bounds_3, hk₀] using (h_approximation_3 n X U _ hU (h_cong_lift y)).2.2.1
  · obtain ⟨V, l, hl, h_remaining_14, hvol⟩ := h_im_pos_2 n X U _ hU (h_cong_lift y) hy ε hε
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    refine ⟨fun i => (n + 1) * V.limit_valuation (F i) / (l : ℝ) ^ n,
      ⟨V, h_remaining_14.1.choose, (n + 1) / (l : ℝ) ^ n, by positivity, h_remaining_14.1.choose_spec, by
        funext i; ring⟩, fun i t => ?_⟩
    have hs := hSB n X U V (∑ k, y k • F k + ε • U.α) (F i) l t hU
      (Submodule.add_mem _ (h_cong_lift y) (Submodule.smul_mem _ _ (hk₀ ▸ Submodule.subset_span (hF k₀)))) (hF i) hl'
      h_remaining_14
    have frame_derivative_formula : U.atom_2 (∑ k, y k • F k) ≤ V.degree_2 / (l : ℝ) ^ (n + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [sum_single_update_valuation_dimension_and_covering_bounds_3, sum_single_update_valuation_dimension_and_covering_bounds_3, hk₀]
    linarith

theorem box_twist_len_condition_implies_volume_monotonicity_lipschitz : prop_j_volume_monotonicity_lipschitz_implication := by
  intro intro_hypothesis_2 h_approximation_3 h_weight_limit_2 hSB h_im_pos_2 h_smooth_number_bound h_shifted_pair_2 n X ι _ _ U B hU hB
  have hα : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := (intro_hypothesis_2.weakly_differentiable_of_norm_bounded (n + 1) X U hU.1).2.2.2.2.2.2.1
  constructor
  · classical
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ := basis_decomposition_existence_valuation_dimension_and_covering_bounds hα B hB
    let A : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun k i => c i k))
    have hA : (fun x : ι → ℝ => U.atom_2 (∑ i, x i • B i)) = (fun y : κ → ℝ => U.atom_2 (∑ k, y k • F k)) ∘ A := by
      funext x
      simp only [Function.comp_apply, A, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
      congr 1
      simp only [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    rw [hA]
    exact (lipschitz_derivative_in_closure h_approximation_3 hSB h_im_pos_2 h_smooth_number_bound hU k₀ F hF hk₀).1.comp A.lipschitzWith.locallyLipschitz
  · intro φ β hφ hβ total_coeff_degree
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ :=
      basis_decomposition_existence_valuation_dimension_and_covering_bounds hα ![φ, β] (fun i => by fin_cases i <;> assumption)
    obtain ⟨h_intro_var_42, homogeneous_poly_deriv_at_zero⟩ := lipschitz_derivative_in_closure h_approximation_3 hSB h_im_pos_2 h_smooth_number_bound hU k₀ F hF hk₀
    have hφ' : φ = ∑ k, c 0 k • F k := by simpa using hc 0
    have hβ' : β = ∑ k, c 1 k • F k := by simpa using hc 1
    have h_cong_lift : ∀ y : κ → ℝ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (∑ k, y k • F k) := fun y =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
    have key := h_shifted_pair_2 κ (fun y : κ → ℝ => U.atom_2 (∑ k, y k • F k)) (c 1) h_intro_var_42
      (fun y => (h_approximation_3 n X U _ hU (h_cong_lift y)).1) (fun y hy hd => ?_) (c 0) 1 zero_le_one
    · simpa [hφ', hβ', add_smul, Finset.sum_add_distrib] using key
    have hD := homogeneous_poly_deriv_at_zero y hy hd
    set D := {b | ∃ (V : structure_with_polynomial_data X (n + 1)) (J : X → ℂ) (a : ℝ), 0 < a ∧ U.graded_automorphism V J ∧
      b = fun k => a * V.limit_valuation (F k)}
    have hH : IsClosed {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} :=
      isClosed_le continuous_const (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
    have h_divisor_exists_2 : D ⊆ {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} := by
      rintro b ⟨V, J, a, ha, hch, rfl⟩
      show 0 ≤ ∑ k, c 1 k * (a * V.limit_valuation (F k))
      rw [show ∑ k, c 1 k * (a * V.limit_valuation (F k)) = a * ∑ k, c 1 k * V.limit_valuation (F k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
        ← functional_linearity_on_span h_weight_limit_2 hch.1 F (fun k => Submodule.subset_span (bound_transfer_via_cover hch (hF k))) (c 1), ← hβ']
      exact mul_nonneg ha.le (total_coeff_degree V J hch)
    have h1 := closure_minimal h_divisor_exists_2 hH hD
    have hc1 : c 1 = ∑ k, c 1 k • Pi.single k (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc1, map_sum]
    simpa [mul_comm] using h1

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
