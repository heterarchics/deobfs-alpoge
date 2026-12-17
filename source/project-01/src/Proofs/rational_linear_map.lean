import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism

namespace matrix_quadratic_forms_2.height_approximation_main.theta_map_rational_linear

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry

variable {g g' G : ℕ}

theorem span_range_is_top : Submodule.span ℝ (Set.range (replace_form : pair_of_rational_vectors (Fin g) → V (Fin g))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have ratio_le_sum_cross : v = ∑ i, (v.1 i • replace_form ((Pi.single i 1, 0) : pair_of_rational_vectors (Fin g)) +
      v.2 i • replace_form ((0, Pi.single i 1) : pair_of_rational_vectors (Fin g))) := by
    ext j <;> simp [replace_form, Pi.single_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      apply_ite ((↑) : ℚ → ℝ)]
  rw [ratio_le_sum_cross]
  exact Submodule.sum_mem _ fun i _ => Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

private def map_matrix_entries {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) : V (Fin n) →ₗ[ℚ] pair_of_rational_vectors (Fin n) where
  toFun v := (fun i => π (v.1 i), fun i => π (v.2 i))
  map_add' u v := by ext <;> simp
  map_smul' t v := by ext <;> simp

private theorem rational_map_commutes_with_real_smul {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (q : pair_of_rational_vectors (Fin n)) :
    map_matrix_entries π (r • replace_form q) = π r • q := by
  ext i
  · change π (r * (q.1 i : ℝ)) = π r * q.1 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  · change π (r * (q.2 i : ℝ)) = π r * q.2 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem rational_map_naturality {n m : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (theta_series_theta_series_analytic_framework : pair_of_rational_vectors (Fin n) →ₗ[ℚ] pair_of_rational_vectors (Fin m))
    (lie_algebra_padic_definitions : V (Fin n) →ₗ[ℝ] V (Fin m)) (hT : ∀ a, lie_algebra_padic_definitions (replace_form a) = replace_form (theta_series_theta_series_analytic_framework a)) (v : V (Fin n)) :
    map_matrix_entries π (lie_algebra_padic_definitions v) = theta_series_theta_series_analytic_framework (map_matrix_entries π v) := by
  have key : ∀ u ∈ Submodule.span ℝ (Set.range (replace_form : pair_of_rational_vectors (Fin n) → V (Fin n))),
      ∀ r : ℝ, map_matrix_entries π (lie_algebra_padic_definitions (r • u)) = theta_series_theta_series_analytic_framework (map_matrix_entries π (r • u)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨q, rfl⟩ := hu
      intro r
      rw [lie_algebra_padic_definitions.map_smul, hT, rational_map_commutes_with_real_smul, rational_map_commutes_with_real_smul, map_smul]
    | zero => intro r; simp
    | add u w _ _ hu hw =>
      intro r
      simp only [smul_add, map_add]
      rw [hu r, hw r]
    | smul s u _ hu =>
      intro r
      rw [smul_smul]
      exact hu (r * s)
  simpa using key v (by rw [span_range_is_top]; exact Submodule.mem_top) 1

theorem existence_of_preimage_decomposition (h_preimage_decomp : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin G)) (h_linear_map_4 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, h_linear_map_4 (replace_form a) = replace_form (h_preimage_decomp a)) (φQ : pair_of_rational_vectors (Fin g') →ₗ[ℚ] pair_of_rational_vectors (Fin G)) (lin_map_2 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, lin_map_2 (replace_form a) = replace_form (φQ a)) (w : pair_of_rational_vectors (Fin G)) (x : V (Fin g)) (y : V (Fin g'))
    (h : h_linear_map_4 x - lin_map_2 y = replace_form w) : ∃ x₀ y₀, h_preimage_decomp x₀ - φQ y₀ = w := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  refine ⟨map_matrix_entries π x, map_matrix_entries π y, ?_⟩
  rw [← rational_map_naturality π h_preimage_decomp h_linear_map_4 hψ, ← rational_map_naturality π φQ lin_map_2 hφ, ← map_sub, h, ← one_smul ℝ (replace_form w),
    rational_map_commutes_with_real_smul, h1, one_smul]

theorem membership_in_span_comap_range (h_preimage_decomp : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin G)) (h_linear_map_4 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, h_linear_map_4 (replace_form a) = replace_form (h_preimage_decomp a)) (φQ : pair_of_rational_vectors (Fin g') →ₗ[ℚ] pair_of_rational_vectors (Fin G)) (lin_map_2 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, lin_map_2 (replace_form a) = replace_form (φQ a)) (x : V (Fin g)) (y : V (Fin g')) (h : h_linear_map_4 x = lin_map_2 y) :
    x ∈ Submodule.span ℝ (replace_form '' ((LinearMap.range φQ).comap h_preimage_decomp : Set (pair_of_rational_vectors (Fin g)))) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hU : ∀ b, map_matrix_entries (B.coord b) x ∈ (LinearMap.range φQ).comap h_preimage_decomp := fun b =>
    Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨map_matrix_entries (B.coord b) y, by
      rw [← rational_map_naturality _ φQ lin_map_2 hφ, ← h, rational_map_naturality _ h_preimage_decomp h_linear_map_4 hψ]⟩)
  let S := Finset.univ.biUnion fun j => (B.repr (x.1 j)).support ∪ (B.repr (x.2 j)).support
  have key : ∀ t : ℝ, (B.repr t).support ⊆ S → t = ∑ b ∈ S, B b * (B.repr t b : ℝ) := by
    intro t ht
    conv_lhs => rw [← B.linearCombination_repr t, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ ht (fun i a => a • B i) (fun i _ => zero_smul ℚ (B i))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  have hx : x = ∑ b ∈ S, B b • replace_form (map_matrix_entries (B.coord b) x) := by
    ext j
    · simpa [map_matrix_entries, replace_form, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.1 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hb⟩
    · simpa [map_matrix_entries, replace_form, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.2 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hb⟩
  rw [hx]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hU b, rfl⟩)

end matrix_quadratic_forms_2.height_approximation_main.theta_map_rational_linear
