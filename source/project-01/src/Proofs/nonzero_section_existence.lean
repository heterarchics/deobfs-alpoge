module
public import Proofs.cyclotomic_integrality
public import Proofs.associated_prime_height_one
public import Proofs.parity_map_radical_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ}

private theorem exists_nonzero_element_avoiding_finite_submodules {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V : Submodule ℚ E) (F : Finset (Submodule ℚ E)) (hV : V ≠ ⊥) (hF : ∀ U ∈ F, ¬ V ≤ U) :
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U := by
  classical
  let p : {U // U ∈ insert ⊥ F} → Submodule ℚ V := fun U => U.1.comap V.subtype
  have hp : ∀ U, p U ≠ ⊤ := by
    rintro ⟨U, hU⟩ h
    have hle : V ≤ U := Submodule.comap_subtype_eq_top.mp h
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hV (le_bot_iff.mp hle)
    · exact hF U hU hle
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x, x.2, fun h0 => hx ⟨⊥, Finset.mem_insert_self _ _⟩ ?_,
    fun U hU hxU => hx ⟨U, Finset.mem_insert_of_mem hU⟩ hxU⟩
  change (x : E) ∈ (⊥ : Submodule ℚ E)
  rw [h0]
  exact Submodule.zero_mem _

private theorem exists_section_with_nonzero_value (delta_bound_hypothesis : ideal_radical_nonvanishing g M) :
    ∃ σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, parity_preserving_map σ₀ ∧ (product_over_parity_maps M σ₀).1 ≠ 0 := by
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  obtain ⟨σ₀, h_convolution, kernel_nonzero⟩ := delta_bound_hypothesis.2 _ ht
  obtain ⟨x, h_decomposition_11, hx1⟩ := extend_invertible_matrix ht 1
  refine ⟨σ₀, h_convolution, fun h => kernel_nonzero ?_⟩
  have ratio_le_sum_cross : bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (product_over_parity_maps M σ₀).1 = 0 := by rw [h, map_zero]
  have H_product_rule : (product_over_parity_maps M σ₀).1 = ∏ s, theta_series_with_characteristic M (σ₀ s) := by
    simp [product_over_parity_maps]
  rw [H_product_rule, map_prod] at ratio_le_sum_cross
  rw [← ratio_le_sum_cross, product_theta_series_over_sigma, ← h_decomposition_11]
  refine Finset.prod_congr rfl fun s _ => ?_
  change _ = (theta_series_with_characteristic M (σ₀ s)).1 x
  rw [eval_of_single_coefficient, hx1, one_mul]

theorem structure_weighted_generators.exists_two_sections_with_regular_smul (hN2 : integral_closure_weighted_homogeneous.span_avoidance_regular_quotient) (delta_bound_hypothesis : ideal_radical_nonvanishing g M)
    (P : structure_weighted_generators g M)
    (hQ : ∀ Q : Ideal P.ring, Q.IsPrime →
      (∀ σ, parity_preserving_map σ → ∀ x : P.ring,
        (x : fraction_ring_of_integral_domain g) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ).1 → x ∈ Q) →
      2 ≤ Q.height) :
    ∃ (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) (n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ),
      parity_preserving_map σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → parity_preserving_map σ) ∧ (product_over_parity_maps M σ₀).1 ≠ 0 ∧
      weighted_sum_element_gaussian_theta_transformations M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
        (x₁ : fraction_ring_of_integral_domain g) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1 →
        (x₂ : fraction_ring_of_integral_domain g) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) →
        IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂) := by
  classical
  have hmem : ∀ σ, algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ).1 ∈ P.ring := fun σ => by
    rw [← P.aeval_monomial_product σ]
    exact P.aeval_in_ring _
  have : IsNoetherianRing P.ring := isNoetherianRing_of_fg ⟨Finset.univ.image P.eval_map_cyclotomic_quotient_ring_construction, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have : IsIntegrallyClosed P.ring := P.normal
  let χ : {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // parity_preserving_map σ} → P.ring :=
    fun σ => ⟨_, hmem σ.1⟩
  obtain ⟨σ₀, h_convolution, h₀⟩ := exists_section_with_nonzero_value (M := M) delta_bound_hypothesis
  have chi_in_span : ∀ i, χ i ∈ Submodule.span ℚ (Set.range χ) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h_embed_exists : χ ⟨σ₀, h_convolution⟩ ≠ 0 := by
    intro h
    apply h₀
    apply IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
    rw [map_zero]
    exact congrArg Subtype.val h
  have hprime : ∀ Q : Ideal P.ring, Q.IsPrime → Ideal.span (Set.range χ) ≤ Q → 2 ≤ Q.height := by
    intro Q hQp hle
    refine hQ Q hQp fun σ hσ x hx => ?_
    rw [show x = χ ⟨σ, hσ⟩ from Subtype.ext hx]
    exact hle (Ideal.subset_span ⟨_, rfl⟩)
  obtain ⟨F, h_height_bound_34, hreg, -⟩ := hN2 ℚ P.ring χ hprime (χ ⟨σ₀, h_convolution⟩) (chi_in_span _) h_embed_exists
  obtain ⟨x, hxV, hx0, hxF⟩ := exists_nonzero_element_avoiding_finite_submodules (Submodule.span ℚ (Set.range χ)) F
    (fun h => h_embed_exists ((Submodule.mem_bot ℚ).mp (h ▸ chi_in_span _))) h_height_bound_34
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxV
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  choose m hm using fun i => hb i (Finset.mem_univ i)
  have corollary_Q : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
  let n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ := fun σ =>
    if h : parity_preserving_map σ then m ⟨σ, h⟩ else 0
  let c : P.ring := ((b : ℤ) : ℚ) • x
  have c_in_span : c ∈ Submodule.span ℚ (Set.range χ) := Submodule.smul_mem _ _ hxV
  have hcF : ∀ U ∈ F, c ∉ U := fun U hU hc => hxF U hU ((U.smul_mem_iff corollary_Q).mp hc)
  have hc0 : c ≠ 0 := smul_ne_zero corollary_Q hx0
  have hmi : ∀ i, ((b : ℤ) : ℚ) * q i = (m i : ℚ) := fun i => by
    rw [← zsmul_eq_mul, ← hm i, eq_intCast]
  have e1 : (c : fraction_ring_of_integral_domain g) = ∑ i, ((m i : ℤ) : fraction_ring_of_integral_domain g) *
      algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M i.1).1 := by
    have hc : (c : fraction_ring_of_integral_domain g) = P.ring.val (∑ i, ((b : ℤ) : ℚ) • q i • χ i) := by
      rw [← Finset.smul_sum, hq]
      rfl
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_smul, hmi, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rfl
  have e2 : algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) = ∑ i, ((m i : ℤ) : fraction_ring_of_integral_domain g) *
      algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M i.1).1 := by
    rw [weighted_sum_element_gaussian_theta_transformations, map_sum, ← Fintype.sum_subtype_add_sum_subtype parity_preserving_map]
    have hz : ∀ i : {σ // ¬ parity_preserving_map σ},
        algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) ((n₂ i.1 : localized_ring_gaussian_theta_transformations g) * (product_over_parity_maps M i.1).1) = 0 :=
      fun i => by rw [show n₂ i.1 = 0 from dite_eq_right_iff.mpr fun h => absurd h i.2, Int.cast_zero, zero_mul, map_zero]
    rw [Finset.sum_eq_zero fun i _ => hz i, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₂ i.1 = m i from dite_eq_left_of_eq_true (eq_true i.2), map_mul, map_intCast]
  have c_eq_algebra_map : (c : fraction_ring_of_integral_domain g) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) := e1.trans e2.symm
  refine ⟨σ₀, n₂, h_convolution, fun σ hσ => ?_, h₀, fun h => hc0 ?_, fun x₁ x₂ h₁ h₂ => ?_⟩
  · by_contra hp
    exact hσ (by simp [n₂, hp])
  · apply Subtype.ext
    rw [c_eq_algebra_map, h, map_zero]
    rfl
  · have e₁ : x₁ = χ ⟨σ₀, h_convolution⟩ := Subtype.ext h₁
    have e₂ : x₂ = c := Subtype.ext (h₂.trans c_eq_algebra_map.symm)
    subst e₁ e₂
    rw [← Ideal.Quotient.algebraMap_eq]
    exact (isSMulRegular_algebraMap_iff _).mpr (hreg c c_in_span hcF)

end bounded_height_framework_2.gaussian_theta_transformations
