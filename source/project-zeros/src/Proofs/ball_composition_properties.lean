module

public import Proofs.retraction_busemann_gap

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.retraction_structure.ball_composition_properties

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable {𝔏 : Type*} [valued_complete_lattice 𝔏] {X : Type*} [MetricSpace X]


variable (S : retraction_structure 𝔏 X)

theorem ball_monotone_in_radius_ball_composition_properties (is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)) (n : X) {k k' : ℕ} (h : k ≤ k') :
    S.reachable_set_iterate is_admissible_packing n k ⊆ S.reachable_set_iterate is_admissible_packing n k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun m hm => Or.inl hm

theorem ball_triangle_composition (is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)) {n m : X} {j : ℕ} (hm : m ∈ S.reachable_set_iterate is_admissible_packing n j) (i : ℕ) :
    S.reachable_set_iterate is_admissible_packing m i ⊆ S.reachable_set_iterate is_admissible_packing n (j + i) := by
  induction i with
  | zero =>
    intro μ hμ
    have h : μ = m := hμ
    subst h
    exact hm
  | succ i ih =>
    rintro μ (hμ | ⟨n', hn', z, hz, rfl⟩)
    · exact Or.inl (ih hμ)
    · exact Or.inr ⟨n', ih hn', z, hz, rfl⟩

theorem ball_radius_two_characterization {is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)} {Λ μ : X} (hμ : μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2) :
    μ = Λ ∨ (∃ z ∈ is_admissible_packing, μ = S.R Λ z) ∨ ∃ z ∈ is_admissible_packing, ∃ w ∈ is_admissible_packing, μ = S.R (S.R Λ z) w := by
  rcases hμ with (hμ | ⟨n', hn', z, hz, rfl⟩) | ⟨n', hn', w, hw, rfl⟩
  · exact Or.inl hμ
  · have h : n' = Λ := hn'
    subst h
    exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
  · rcases hn' with hn' | ⟨n'', hn'', z, hz, rfl⟩
    · have h : n' = Λ := hn'
      subst h
      exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
    · have h : n'' = Λ := hn''
      subst h
      exact Or.inr (Or.inr ⟨z, hz, w, hw, rfl⟩)

theorem bilipschitz_bilinear_form {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y) :
    |S.b y m - S.b y m'| ≤ norm_from_origin y * dist m m' := by
  have h0 : is_zero_element (0 : step_function_structure_entropy_decomposition_determinant 𝔏) := step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  have h := S.b_lipschitz m hm m' hm' y 0 hy h0
  rw [S.prime_pl_coeff_zero m hm, S.prime_pl_coeff_zero m' hm', sub_zero, sub_zero] at h
  exact h

end spectral_character_approximation.matroid_extension.retraction_structure.ball_composition_properties

