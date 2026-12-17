import Proofs.shift_graded_structure

noncomputable section

open scoped Classical

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Finset shift_graded_structures

theorem main_result_195 : graded_trace_bound_from_lattice_axioms := by
  intro h_norm_bound_4 h_alg_indep_basis hSp k A B ι _ _ _ Y n state_type_bounded_approximation_arrays Γ π D e r q T α N τ hG hT hα hτ
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2, h_matroid_closure⟩ := hSp k A B ι Y n state_type_bounded_approximation_arrays Γ π D e r q hG
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := hτ
  beta_reduce at hm1 exponential_inverse_for_level_two
  obtain ⟨norm_quotient_bound, valuation_bound_submodule, corollary_Q⟩ := hT.convolution_identity_D
  have hoff : ∀ β ∈ state_type_bounded_approximation_arrays, β ∉ D.image π := fun β hβ h => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    exact hG.off x hx hβ
  have main_conjunction_third_group_holds : ∀ x ∈ D, ∀ i < 1 - (N : ℤ), α (π x) i = 0 := fun x hx i hi =>
    hα _ _ (by simp only [mem_image_of_mem π hx, ↓reduceIte]; exact hi)
  have hnd : ∀ β ∈ state_type_bounded_approximation_arrays, ∀ i < 1, α β i = 0 := fun β hβ i hi =>
    hα _ _ (by simp only [hoff β hβ, hβ, ↓reduceIte]; exact hi)
  have measurable_precomp : ∀ β, β ∉ D.image π → β ∉ state_type_bounded_approximation_arrays → ∀ i < 0, α β i = 0 := fun β hb hβ i hi =>
    hα _ _ (by simp only [hb, hβ, ↓reduceIte]; exact hi)
  have hp_prime_exists : ∀ x ∈ D, ∀ f, Y.G (π x) 0 f → Y.G (π x) (-N) (T f) := fun x hx f hf =>
    valuation_degree_bound h_alg_indep_basis hT hf (main_conjunction_third_group_holds x hx) (by omega)
  have extended_node_to_base : ∀ β ∈ state_type_bounded_approximation_arrays, ∀ f, Y.G β (-n) f → Y.G β (1 - n) (T f) := fun β hβ f hf =>
    over_coefficient_identity h_alg_indep_basis hT hf (hnd β hβ) (by ring) (by omega)
  have h_min_spec : ∀ β ∉ D.image π, ∀ f, Y.G β 0 f → Y.G β 0 (T f) := fun β hb f hf => by
    by_cases hβ : β ∈ state_type_bounded_approximation_arrays
    · exact valuation_degree_bound h_alg_indep_basis hT hf (hnd β hβ) (by omega)
    · exact over_coefficient_identity h_alg_indep_basis hT hf (measurable_precomp β hb hβ) (by ring) (by omega)
  set S : Finset (B × ℕ) := D.image π ×ˢ range N ∪ state_type_bounded_approximation_arrays ×ˢ range (n - 1).toNat
  have hdisj : Disjoint (D.image π ×ˢ range N) (state_type_bounded_approximation_arrays ×ˢ range (n - 1).toNat) :=
    disjoint_left.2 fun y h1 h2 => hoff y.1 (mem_product.1 h2).1 (mem_product.1 h1).1
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : B × ℕ → M), ∑ y ∈ S, g y =
      ∑ x ∈ D, ∑ j ∈ range N, g (π x, j) + ∑ β ∈ state_type_bounded_approximation_arrays, ∑ j ∈ range (n - 1).toNat, g (β, j) :=
    fun g => by
    rw [sum_union hdisj, sum_product, sum_image hG.inj, sum_product]
  have h_binomial_support : ∀ g, (∀ y ∈ (Y.q_cross_term g).support, y ∈ S) →
      s (Y.q_cross_term g) = ∑ x ∈ D, ∑ j ∈ range N, Y.c (π x) (neg_index_shift j) g • e x j := fun g hg => by
    have h1 : Y.q_cross_term g = ∑ y ∈ S, Finsupp.single y (Y.q_cross_term g y) := by
      conv_lhs => rw [← Finsupp.sum_single (Y.q_cross_term g)]
      exact Finsupp.sum_of_support_subset _ hg _ fun _ _ => Finsupp.single_zero _
    rw [h1, map_sum, hsum]
    have h2 : ∑ β ∈ state_type_bounded_approximation_arrays, ∑ j ∈ range (n - 1).toNat, s (Finsupp.single (β, j) (Y.q_cross_term g (β, j))) = 0 :=
      sum_eq_zero fun β hβ => sum_eq_zero fun j hj => by
        rw [← Finsupp.smul_single_one, map_smul, h_matroid_closure β hβ j (by have := mem_range.1 hj; omega), smul_zero]
    rw [h2, add_zero]
    refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, h_unit_valuation_2 x hx j, Y.dual_basis_finsupp_eval]
  have h_good_data : ∀ f, (∀ β ∉ state_type_bounded_approximation_arrays, Y.G β 0 f) → (∀ β ∈ state_type_bounded_approximation_arrays, Y.G β (-n) f) →
      ∀ y ∈ (Y.q_cross_term (T f)).support, y ∈ S := by
    rintro f h0 hn ⟨β, i⟩ hy
    rw [Finsupp.mem_support_iff, Y.dual_basis_finsupp_eval] at hy
    by_cases hb : β ∈ D.image π
    · refine mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 ?_⟩)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      by_contra hi
      exact hy (hp_prime_exists x hx f (h0 _ (hG.off x hx)) (neg_index_shift i) (by unfold neg_index_shift; omega))
    · by_cases hβ : β ∈ state_type_bounded_approximation_arrays
      · refine mem_union_right _ (mem_product.2 ⟨hβ, mem_range.2 ?_⟩)
        by_contra hi
        exact hy (extended_node_to_base β hβ f (hn β hβ) (neg_index_shift i) (by unfold neg_index_shift; omega))
      · exact absurd (h_min_spec β hb f (h0 β hβ) (neg_index_shift i) (by unfold neg_index_shift; omega)) hy
  have hq : ∀ i, q i ∈ Γ ∧ ∀ β ∉ state_type_bounded_approximation_arrays, Y.G β 0 (q i) := fun i =>
    (hG.span (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have fourier_parity := (h_norm_bound_4 k A A).2.2.2.2.1 r q m ((LinearMap.id - s ∘ₗ Y.q_cross_term) ∘ₗ T) hG.free (fun f => hs1 (T f))
    fun i => by
      change T (q i) - s (Y.q_cross_term (T (q i))) = _
      rw [h_binomial_support _ (h_good_data _ (hq i).2 (hG.up _ (hq i).1))]
      exact sub_eq_of_eq_add (hm1 i)
  have hdiag : ∀ β j, Y.component_eval_map T (Finsupp.single (β, j) 1) (β, j) = α β 1 * ((neg_index_shift j + n : ℤ) : k) := by
    intro β j
    simp only [zeta_function_structure.component_eval_map, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply, zeta_function_structure.dual_basis_finsupp_eval,
      ↓reduceIte]
    change Y.m T β (neg_index_shift j) (neg_index_shift j) = _
    rw [hT.entry, sub_self, zero_add, mul_one]
  have hF := (h_norm_bound_4 k A A).2.2.2.2.2 (B × ℕ) S (Y.q_cross_term ∘ₗ T ∘ₗ s - Y.component_eval_map T) fun v => by
    rintro ⟨β, i⟩ hy
    by_contra hyS
    apply Finsupp.mem_support_iff.1 hy
    have hloc : ∀ f', Y.G β 0 f' → Y.c β (neg_index_shift i) (T f') = 0 := by
      intro f' hf'
      by_cases hb : β ∈ D.image π
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
        have epsilon_bound_v2 : N ≤ i := by
          by_contra h
          exact hyS (mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 (by omega)⟩))
        exact hp_prime_exists x hx f' hf' (neg_index_shift i) (by unfold neg_index_shift; omega)
      · exact h_min_spec β hb f' hf' (neg_index_shift i) (by unfold neg_index_shift; omega)
    have h1 := ((h_alg_indep_basis k A B Y).2.2 T norm_quotient_bound valuation_bound_submodule corollary_Q).2.2.2 (s v) β i hloc
    change Y.q_cross_term (T (s v)) (β, i) - Y.component_eval_map T v (β, i) = 0
    rw [h1, show Y.component_eval_map T (Y.q_cross_term (s v)) (β, i) - Y.component_eval_map T v (β, i) = -Y.component_eval_map T (v - Y.q_cross_term (s v)) (β, i) by
      rw [map_sub, Finsupp.sub_apply]; ring, neg_eq_zero, zeta_function_structure.component_eval_map, Finsupp.linearCombination_apply,
      Finsupp.sum_apply]
    refine sum_eq_zero fun ⟨β', j⟩ hx => ?_
    obtain ⟨hx1, hx2⟩ := pfaffian_as_determinant_of_submatrix v _ hx
    dsimp only
    rw [Finsupp.smul_apply, Finsupp.filter_apply]
    split_ifs with hbx
    · simp only at hbx hx1 hx2
      subst hbx
      have hi : n ≤ (i : ℤ) + 1 := by
        by_contra h
        exact hyS (mem_union_right _ (mem_product.2 ⟨hx1, mem_range.2 (by omega)⟩))
      rw [Y.dual_basis_finsupp_eval, smul_eq_mul]
      refine mul_eq_zero_of_right _ (shift_coefficient_vanishing h_alg_indep_basis hT (carrier_contains_t β (neg_index_shift j)) fun l hl => ?_)
      rcases lt_or_ge (neg_index_shift i - l + 1) 1 with h | h
      · rw [hnd β hx1 _ h, zero_mul]
      · have e1 : neg_index_shift i - l + 1 = 1 := by unfold neg_index_shift at *; omega
        have e2 : l + n * 1 = 0 := by unfold   neg_index_shift at *; omega
        rw [e1, e2, Int.cast_zero, mul_zero]
    · rw [smul_zero]
  have h_f : trace_of_endomorphism (Y.q_cross_term ∘ₗ T ∘ₗ s - Y.component_eval_map T) =
      ∑ x ∈ D, ∑ j ∈ range N, (Y.c (π x) (neg_index_shift j) (T (e x j)) - α (π x) 1 * ((neg_index_shift j + n : ℤ) : k)) +
        ∑ β ∈ state_type_bounded_approximation_arrays, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((neg_index_shift j + n : ℤ) : k)) := by
    rw [hF.2, hsum]
    congr 1
    · refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
      change Y.q_cross_term (T (s _)) _ - Y.component_eval_map T _ _ = _
      rw [h_unit_valuation_2 x hx j, Y.dual_basis_finsupp_eval, hdiag]
    · refine sum_congr rfl fun β hβ => sum_congr rfl fun j hj => ?_
      change Y.q_cross_term (T (s _)) _ - Y.component_eval_map T _ _ = _
      rw [h_matroid_closure β hβ j (by have := mem_range.1 hj; omega), map_zero, map_zero, Finsupp.zero_apply, zero_sub,
        hdiag]
  have hle : LinearMap.range (LinearMap.id - s ∘ₗ Y.q_cross_term) ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩
    exact hs1 f
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  refine ⟨s, ⟨Submodule.finiteDimensional_of_le hle, ((h_norm_bound_4 k A A).2.2.2.2.2 (B × ℕ) (state_type_bounded_approximation_arrays ×ˢ range n.toNat)
    (LinearMap.id - Y.q_cross_term ∘ₗ s) fun v y hy => ?_).1⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := pfaffian_as_determinant_of_submatrix v y hy
    exact mem_product.2 ⟨h1, mem_range.2 (by omega)⟩
  · change 2 * (trace_of_endomorphism ((LinearMap.id - s ∘ₗ Y.q_cross_term) ∘ₗ T) + trace_of_endomorphism (Y.q_cross_term ∘ₗ T ∘ₗ s - Y.component_eval_map T)) = _
    rw [fourier_parity.2, h_f, exponential_inverse_for_level_two]
    have h3 : ∑ β ∈ state_type_bounded_approximation_arrays, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((neg_index_shift j + n : ℤ) : k)) =
        -((∑ β ∈ state_type_bounded_approximation_arrays, α β 1) * ∑ j ∈ range (n - 1).toNat, ((neg_index_shift j + n : ℤ) : k)) := by
      simp only [sum_neg_distrib, ← mul_sum, ← sum_mul]
    rw [h3]
    linear_combination (-∑ β ∈ state_type_bounded_approximation_arrays, α β 1) * triangular_map (k := k) hG.pos

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
