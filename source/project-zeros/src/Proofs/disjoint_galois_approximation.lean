module

public import Proofs.graded_action_equivariance
public import Proofs.sigma_disjoint_mapping
public import Proofs.good_point_approximation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_power_r_divisors (h : Ext L) {A B : Set h.W.M.F} (hAB : approximable_by_cones h A B) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
    (J₀ : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (k : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (I J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint J J₀ ∧ Disjoint I J ∧
      (∀ y ∈ A, k • y = g • y ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (k • y)) ∧ ∀ z ∈ B, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (k • z) := by
  obtain ⟨g₀, I, I', h_param, hA, hB⟩ := hAB
  obtain ⟨S, hS⟩ := (g * g₀⁻¹).2
  obtain ⟨e, I'', h_index_monotone, he⟩ := exists_disjoint_extension I' (I ∪ S ∪ J₀)
  have heR := (related_by_perm_on_finset.renaming he).1
  simp only [Finset.disjoint_union_right] at h_index_monotone
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h_index_monotone
  refine ⟨g * g₀⁻¹ * e * g₀, I ∪ S, I'', h4, Finset.disjoint_union_left.2 ⟨h2.symm, h3.symm⟩, ?_, ?_⟩
  · intro y hy
    have hfix : e • g₀ • y = g₀ • y :=
      hA y hy e (I' ∪ I'') heR (Finset.disjoint_union_right.2 ⟨h_param, h2.symm⟩)
    have hk : (g * g₀⁻¹ * e * g₀) • y = (g * g₀⁻¹) • g₀ • y := by
      simp only [mul_smul, hfix]
    refine ⟨by rw [hk, mul_smul, inv_smul_smul], ?_⟩
    rw [hk]
    exact ((hA y hy).mono Finset.subset_union_left).renaming (hS.mono Finset.subset_union_right)
  · intro z hz
    have hz' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I'' (e • g₀ • z) := by
      have := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property (I := ∅) (by simpa using hB z hz) he (Finset.disjoint_empty_left _)
      simpa using this
    have hk : (g * g₀⁻¹ * e * g₀) • z = e • g₀ • z := by
      have hfix : (g * g₀⁻¹) • e • g₀ • z = e • g₀ • z := hz' (g * g₀⁻¹) S hS h3
      rw [← hfix]
      simp only [mul_smul]
    rw [hk]
    exact hz'

theorem sigma_fixes_and_maps {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} (s : galois_descent_data_galois_descent_heights h p) (J₀ : Finset pair_index_type_entropy_decomposition_determinant)
    (hs : ∀ z ∈ s.node_field_element, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J₀ z) {I₀ J : Finset pair_index_type_entropy_decomposition_determinant} (hIJ : Disjoint I₀ J) :
    ∃ σ : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, (h.universal_parametrization_main p).map_X_group_action_on_points σ s.def_height_bounds_and_constructions_3 = s.def_height_bounds_and_constructions_3 ∧
      (∀ x : h.W.M.F, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ x → σ • (construct_from_ext h.toExt).φ x = (construct_from_ext h.toExt).φ x) ∧
      ∃ h_approx_field : Finset pair_index_type_entropy_decomposition_determinant, support_function_maximizer_membership h_approx_field ∧ Disjoint h_approx_field J₀ ∧
        ∀ x : h.W.M.F, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J x → renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 h_approx_field (σ • (construct_from_ext h.toExt).φ x) := by
  exact swap_pair_encoding_permutation.sigma_fixes_and_maps s J₀ hs hIJ

theorem approximation_within_epsilon (h : Ext L) {z : h.W.M.F} (hz : z.step_mean = 0) {J : Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, is_zero_element z' ∧ is_regular_point z' ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z' ∧ dist z z' ≤ ε := by
  exact approximation_by_good_points.approximation_within_epsilon h hz left_kernel_of_one_minus_eps hε

end spectral_character_approximation.matroid_extension
