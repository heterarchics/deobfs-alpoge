import Proofs.bivariate_transcendence

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.admissible_growth
open Module IntermediateField
open LaurentSeries (derivative)
open scoped LaurentSeries

namespace adjoin_countability_preservation

theorem adjoin_image_eq_top {K L : Type} [Field K] [Field L] [Algebra K L] (S : IntermediateField K L) (T : Set S)
    (h : adjoin K (Subtype.val '' T) = S) : adjoin K T = ⊤ :=
  S.lift_injective (by rw [lift_adjoin, lift_top, h])

theorem countable_of_number_field_extension {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (h : transcendental_extension_field_extension_valuation F K) :
    Countable K := by
  obtain ⟨t, -, hfin⟩ := h
  have : Countable F := (finBasis ℚ F).equivFun.injective.countable
  have : Countable F⟮t⟯ := Cardinal.mk_le_aleph0_iff.1 ((cardinalMk_adjoin_le F _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  exact (finBasis F⟮t⟯ K).equivFun.injective.countable

theorem property_preserved_under_alg_hom {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L'] (j : L →ₐ[K] L')
    {D k : ℕ} {y z u : L} (h : bivariate_dependence K D k y z u) : bivariate_dependence K D k (j y) (j z) (j u) := by
  obtain ⟨p, q, h0, h⟩ := h
  refine ⟨p, q, h0, ?_⟩
  simpa only [eval_polynomial_family, map_mul, map_sum, map_pow, AlgHom.commutes] using congrArg j h

end adjoin_countability_preservation

open adjoin_countability_preservation in
theorem adjoin_countability_preservation : long_implication_chain_one_hahn_series_laurent_diophantine_approximation_2 := by
  classical
  intro g three pair move chain decomposition_3 k m M N hk
  obtain ⟨D, hD⟩ := three k (max (k + 1) M)
  obtain ⟨c, c1, hc⟩ := decomposition_3 k D M m N hk
  refine ⟨c, c1, ?_⟩
  rintro F K _ _ _ _ hK B ev σ Θ y z s τ hB hΘ hy hz hA htop hτ hη ⟨Z, morphism_evaluation_at_points, slope, chain_from_atTop_convergence⟩
  have := countable_of_number_field_extension hK.1
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hfin, -, hbij⟩ := g.conjecture_main_props F K hK.1
  have _ := hfin τ hτ
  have hinj := (hbij τ ⟨hτ, inferInstance⟩).1
  have hmem : ∀ f, Θ f ∈ ℂ⟮y, z⟯ := fun f => htop ▸ subset_adjoin ℂ _ ⟨f, rfl⟩
  let ψ : K →+* ℂ⟮y, z⟯ := Θ.codRestrict _ hmem
  let y' : ℂ⟮y, z⟯ := ⟨y, subset_adjoin ℂ _ (by simp)⟩
  let z' : ℂ⟮y, z⟯ := ⟨z, subset_adjoin ℂ _ (by simp)⟩
  obtain ⟨ry, derivation_int_unique⟩ := pair ℂ ℂ⟮y, z⟯ (ℂ⟮y, z⟯).val k y' z' hk hy.1 hz.1 (fun f hf => hA _ (by
    have h := Subalgebra.mem_map.2 ⟨f, hf, (rfl : (ℂ⟮y, z⟯).val f = _)⟩
    rwa [AlgHom.map_adjoin, Set.image_pair] at h)) (adjoin_image_eq_top _ _ (by rw [Set.image_pair]))
  have hψ : adjoin ℂ (Set.range ψ) = ⊤ := adjoin_image_eq_top _ _ (by rw [← Set.range_comp]; exact htop)
  refine hc B ev y z _ K Θ (Z.image fun x => (Θ x.1, s * (x.1 / x.2) ^ m)) hB hy hz hmem hη
    (Finset.card_image_le.trans morphism_evaluation_at_points) ?_ ?_
  · intro x hx
    obtain ⟨⟨u, d⟩, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2, h3⟩ := slope _ hx'
    have hu : Transcendental F u := fun h => by
      obtain ⟨a, rfl⟩ := hK.2 u h
      refine h2 (hinj ?_)
      simp only [zero_smul]
      rw [← h1]
      exact Derivation.map_algebraMap _ a
    have u0 : Θ u ≠ 0 := (map_ne_zero Θ).2 fun h => hu (h ▸ isAlgebraic_zero)
    have d0 : Θ d ≠ 0 := (map_ne_zero Θ).2 h2
    have uniform_exponent_for_power_equality_in_number_fields := move F K ℂ ℂ⟮y, z⟯ σ ψ u (max (k + 1) M)
      (RingHom.ext fun a => Subtype.ext (RingHom.congr_fun hΘ a)) hψ ⟨y', ry.1⟩
      ⟨hu, hfin u hu, h3.trans (le_max_right _ _)⟩
    have hq := property_preserved_under_alg_hom (ℂ⟮y, z⟯).val (hD ℂ ℂ⟮y, z⟯ y' z' (ψ u) ry
      ⟨derivation_int_unique.1, derivation_int_unique.2.1, derivation_int_unique.2.2.trans (le_max_left _ _)⟩ uniform_exponent_for_power_equality_in_number_fields)
    rw [show (ℂ⟮y, z⟯).val y' = y from rfl, show (ℂ⟮y, z⟯).val z' = z from rfl,
      show (ℂ⟮y, z⟯).val (ψ u) = Θ u from rfl] at hq
    simp only
    refine ⟨u0, hq, ?_⟩
    rw [chain F K ℂ σ Θ τ u d hΘ h1, map_mul, map_pow, map_div₀, mul_assoc, ← mul_pow]
    congr 2
    field_simp
  · intro χ hχ
    obtain ⟨x, hx, h⟩ := chain_from_atTop_convergence ⟨χ, RingHom.ext fun a => hχ _ _ (RingHom.congr_fun hΘ a)⟩
    exact ⟨_, Finset.mem_image_of_mem _ hx, h⟩

end bounded_height_framework.smooth_proper_integral_curve.admissible_growth
