import Proofs.minkowski_gram_schmidt

namespace bounded_height_framework.algebraic_number_theory_minkowski
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem gram_schmidt_residual_in_prior_span {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    (f : ι → E) (n : ι) : f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Set.Iio n) := by
  rw [← span_gramSchmidt_Iio ℝ f n, gramSchmidt_def ℝ f n, sub_sub_cancel]
  refine Submodule.sum_mem _ fun l hl => ?_
  have hmem : gramSchmidt ℝ f l ∈ span ℝ (gramSchmidt ℝ f '' Set.Iio n) :=
    subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.1 hl))
  exact (span_singleton_le_iff_mem _ _).2 hmem (starProjection_apply_mem _ _)

private theorem gram_schmidt_uniqueness_algebraic_number_theory_minkowski_3 {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    (f : ι → E) (n : ι) (v : E) (frame_derivative_formula : f n - v ∈ span ℝ (f '' Set.Iio n)) (ho : ∀ l < n, ⟪f l, v⟫_ℝ = 0) :
    gramSchmidt ℝ f n = v := by
  have hw : gramSchmidt ℝ f n - v ∈ span ℝ (f '' Set.Iio n) := by
    have h := (span ℝ (f '' Set.Iio n)).sub_mem frame_derivative_formula (gram_schmidt_residual_in_prior_span f n)
    rwa [sub_sub_sub_cancel_left] at h
  have hK : span ℝ (f '' Set.Iio n) ≤ (ℝ ∙ (gramSchmidt ℝ f n - v))ᗮ := by
    rw [span_le]
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ), inner_sub_left,
      gramSchmidt_inv_triangular ℝ f hl, real_inner_comm, ho l hl, sub_self]
  have h := (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (hK hw)
  rwa [inner_self_eq_zero, sub_eq_zero] at h

theorem gram_schmidt_norm_inequality {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (h_k_lt_z : reduced_basis b)
    (i j : Fin d) (hij : i ≤ j) :
    ‖gramSchmidt ℝ b i‖ ^ ((j : ℕ) - i + 1) ≤
      √((j : ℕ) - i + 1 : ℕ) ^ ((j : ℕ) - i + 1) * ∏ k ∈ Finset.Icc i j, ‖gramSchmidt ℝ b k‖ := by
  classical
  set m := (j : ℕ) - i + 1 with hm
  have hij' : (i : ℕ) ≤ j := hij
  have h_j_def : (j : ℕ) < d := j.2
  let s : Fin m → Fin d := fun k => ⟨i + k, by have := k.2; omega⟩
  have integrality_under_hasse_derivative_property : ∀ k, (s k : ℕ) = i + k := fun _ => rfl
  have hs : StrictMono s := fun a b h => by
    rw [Fin.lt_def, integrality_under_hasse_derivative_property, integrality_under_hasse_derivative_property]
    have : (a : ℕ) < b := h
    omega
  set K := span ℝ (b '' Set.Iio i) with hK
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio i).image b)
  let c : Fin m → E := fun k => Kᗮ.starProjection (b (s k))
  have homogenized_eval_eq_b_pow_D_eval_div : ∀ k, c k = b (s k) - K.starProjection (b (s k)) := fun k => starProjection_orthogonal_val _
  have hP : ∀ v, ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) v = v - K.starProjection v :=
    fun v => by rw [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, starProjection_orthogonal_val]
  have h_vanishing_ext : ∀ n : Fin d, ∀ w ∈ span ℝ (b '' Set.Iio n), ⟪w, gramSchmidt ℝ b n⟫_ℝ = 0 := by
    intro n w hw
    have hle : span ℝ (b '' Set.Iio n) ≤ (ℝ ∙ gramSchmidt ℝ b n)ᗮ := by
      rw [span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).2 (gramSchmidt_inv_triangular ℝ b hl)
    rw [real_inner_comm]
    exact (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (hle hw)
  have h_val_equiv : ∀ k, K ≤ span ℝ (b '' Set.Iio (s k)) := fun k =>
    span_mono (Set.image_mono (Set.Iio_subset_Iio (by rw [Fin.le_def, integrality_under_hasse_derivative_property]; omega)))
  have hgs : ∀ k, gramSchmidt ℝ c k = gramSchmidt ℝ b (s k) := by
    intro k
    apply gram_schmidt_uniqueness_algebraic_number_theory_minkowski_3
    · have hfix : Kᗮ.starProjection (gramSchmidt ℝ b (s k)) = gramSchmidt ℝ b (s k) :=
        starProjection_eq_self_iff.2 ((mem_orthogonal _ _).2 fun u hu => h_vanishing_ext _ u (h_val_equiv k hu))
      have hle : span ℝ (b '' Set.Iio (s k)) ≤
          (span ℝ (c '' Set.Iio k)).comap (Kᗮ.starProjection : E →ₗ[ℝ] E) := by
        rw [span_le]
        rintro _ ⟨l, hl, rfl⟩
        rw [SetLike.mem_coe, mem_comap, ContinuousLinearMap.coe_coe]
        by_cases hli : l < i
        · rw [starProjection_orthogonal_val, starProjection_eq_self_iff (K := K).2 (subset_span (Set.mem_image_of_mem b hli)), sub_self]
          exact zero_mem _
        · have hl' : (l : ℕ) < s k := hl
          have h_ring_extension : (i : ℕ) ≤ l := not_lt.1 (fun h => hli (Fin.lt_def.2 h))
          rw [integrality_under_hasse_derivative_property] at hl'
          refine subset_span ⟨⟨l - i, by have := k.2; omega⟩, ?_, ?_⟩
          · show (l : ℕ) - i < k
            omega
          · show Kᗮ.starProjection (b (s _)) = _
            congr 2
            exact Fin.ext (by rw [integrality_under_hasse_derivative_property]; show (i : ℕ) + (l - i) = l; omega)
      have h := hle (gram_schmidt_residual_in_prior_span b (s k))
      rwa [mem_comap, ContinuousLinearMap.coe_coe, map_sub, hfix] at h
    · intro l hl
      rw [homogenized_eval_eq_b_pow_D_eval_div, inner_sub_left, h_vanishing_ext (s k) _ (subset_span ⟨s l, hs hl, rfl⟩),
        h_vanishing_ext (s k) _ (h_val_equiv k (K.starProjection_apply_mem _)), sub_zero]
  have hc : LinearIndependent ℝ c := by
    refine (hb.comp s hs.injective).map (f := (Kᗮ.starProjection : E →ₗ[ℝ] E)) ?_
    rw [Submodule.disjoint_def]
    intro v frame_derivative_formula cons_le_sum_pairs
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, starProjection_orthogonal_val, sub_eq_zero] at cons_le_sum_pairs
    have nat_abs_bound : v ∈ K := by rw [cons_le_sum_pairs]; exact K.starProjection_apply_mem v
    have hdis := hb.disjoint_span_image (s := Set.range s) (t := Set.Iio i) (by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ (h : s k < i)
      rw [Fin.lt_def, integrality_under_hasse_derivative_property] at h
      omega)
    rw [Set.range_comp] at frame_derivative_formula
    exact Submodule.disjoint_def.1 hdis v frame_derivative_formula nat_abs_bound
  have H_product_rule : ∏ k, ‖gramSchmidt ℝ c k‖ = ∏ k ∈ Finset.Icc i j, ‖gramSchmidt ℝ b k‖ := by
    simp_rw [hgs]
    refine Finset.prod_nbij s (fun a _ => ?_) (fun a _ a' _ h => hs.injective h) (fun l hl => ?_) fun _ _ => rfl
    · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def, integrality_under_hasse_derivative_property]
      have := a.2
      omega
    · rw [Finset.mem_coe, Finset.mem_Icc, Fin.le_def, Fin.le_def] at hl
      exact ⟨⟨l - i, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _),
        Fin.ext (by rw [integrality_under_hasse_derivative_property]; show (i : ℕ) + (l - i) = l; omega)⟩
  obtain ⟨x, hx, hx0, valuation_ring_hom_prop_2⟩ := minkowski_bound_exists_algebraic_number_theory_minkowski_2 E m c (by omega) hc
  have h_deformation : span ℤ (Set.range c) =
      (span ℤ (Set.range (b ∘ s))).map ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) := by
    rw [map_span, ← Set.range_comp]
    rfl
  rw [h_deformation] at hx
  obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.1 hx
  rw [hP] at hx0 valuation_ring_hom_prop_2
  have h_x_exists_4 : x' ∈ span ℤ (Set.range b) := span_mono (Set.range_comp_subset_range s b) hx'
  have h_x_prime_mem_2 : x' ∉ K := fun h => hx0 (by rw [starProjection_eq_self_iff.2 h, sub_self])
  have hle := h_k_lt_z i x' h_x_exists_4 h_x_prime_mem_2 (K.starProjection x') (K.starProjection_apply_mem x')
  calc ‖gramSchmidt ℝ b i‖ ^ m ≤ ‖x' - K.starProjection x'‖ ^ m := pow_le_pow_left₀ (norm_nonneg _) hle m
    _ ≤ √(m : ℝ) ^ m * ∏ k, ‖gramSchmidt ℝ c k‖ := valuation_ring_hom_prop_2
    _ = _ := by rw [H_product_rule]

end bounded_height_framework.algebraic_number_theory_minkowski
