import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain
import Proofs.real_place_product_def

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

private theorem log_embedding_in_unit_lattice_span (ε : (𝓞 K)ˣ) :
    logEmbedding K (Additive.ofMul ε) ∈
      Submodule.span ℤ (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))) := by
  rw [Module.Basis.ofZLatticeBasis_span]
  exact Submodule.mem_map.mpr ⟨Additive.ofMul ε, Submodule.mem_top, rfl⟩

private theorem log_embedding_equality_iff_torsion (ε ε₀ : (𝓞 K)ˣ) :
    logEmbedding K (Additive.ofMul ε) = logEmbedding K (Additive.ofMul ε₀) ↔
      ε / ε₀ ∈ torsion K := by
  rw [← logEmbedding_eq_zero_iff, ofMul_div, map_sub, sub_eq_zero]

theorem sum_over_units_integral_identity {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X × logSpace K → ENNReal) (hG : Measurable G) :
    ∑' ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ fundamental_domain_log_space K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) =
      ((torsionOrder K : ℕ) : ENNReal) * ∫⁻ p, G p ∂(μ.prod volume) := by
  let L : AddSubgroup (logSpace K) :=
    (Submodule.span ℤ (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)))).toAddSubgroup
  have : Countable L := by
    change Countable (Submodule.span ℤ
      (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))))
    infer_instance
  have hF : IsAddFundamentalDomain L (fundamental_domain_log_space K) (volume : Measure (logSpace K)) :=
    ZSpan.isAddFundamentalDomain' _ volume
  let φ : (𝓞 K)ˣ → L := fun ε ↦ ⟨logEmbedding K (Additive.ofMul ε), log_embedding_in_unit_lattice_span ε⟩
  let H : logSpace K → ENNReal := fun y ↦ ∫⁻ x, G (x, y) ∂μ
  let k : L → ENNReal := fun ℓ ↦ ∫⁻ y in fundamental_domain_log_space K, H (y + (ℓ : logSpace K))
  have log_height_bound_2 : ∀ c : logSpace K, ∫⁻ p in Set.univ ×ˢ fundamental_domain_log_space K, G (p.1, p.2 + c)
      ∂(μ.prod volume) = ∫⁻ y in fundamental_domain_log_space K, H (y + c) := by
    intro c
    rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm]
    exact (hG.comp (measurable_fst.prodMk (measurable_snd.add_const c))).aemeasurable
  have hR : ∫⁻ p, G p ∂(μ.prod volume) = ∑' ℓ : L, k ℓ := by
    rw [lintegral_prod_symm _ hG.aemeasurable, hF.lintegral_eq_tsum'']
    refine tsum_congr fun ℓ ↦ ?_
    refine lintegral_congr fun y ↦ ?_
    simp only [H]
    rw [add_comm]
    rfl
  have hsurj : Function.Surjective φ := by
    intro ℓ
    have h : (ℓ : logSpace K) ∈ (Submodule.span ℤ
        (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)))).toAddSubgroup := ℓ.2
    rw [Submodule.mem_toAddSubgroup, Module.Basis.ofZLatticeBasis_span] at h
    obtain ⟨y, -, hy⟩ := Submodule.mem_map.mp h
    exact ⟨Additive.toMul y, Subtype.ext hy⟩
  have last_component_5 : ∀ ℓ : L, ENat.card (φ ⁻¹' {ℓ}) = (torsionOrder K : ℕ∞) := by
    intro ℓ
    obtain ⟨ε₀, rfl⟩ := hsurj ℓ
    have hmem : ∀ ε : (𝓞 K)ˣ, ε ∈ φ ⁻¹' {φ ε₀} ↔ ε / ε₀ ∈ torsion K := by
      intro ε
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← log_embedding_equality_iff_torsion, Subtype.ext_iff]
    let e : (φ ⁻¹' {φ ε₀}) ≃ torsion K :=
      { toFun := fun ε ↦ ⟨ε.1 / ε₀, (hmem ε.1).1 ε.2⟩
        invFun := fun t ↦ ⟨t.1 * ε₀, (hmem _).2 (by rw [mul_div_cancel_right]; exact t.2)⟩
        left_inv := fun ε ↦ Subtype.ext (div_mul_cancel ε.1 ε₀)
        right_inv := fun t ↦ Subtype.ext (mul_div_cancel_right t.1 ε₀) }
    rw [ENat.card_congr e, ENat.card_eq_coe_natCard, torsionOrder]
  calc ∑' ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ fundamental_domain_log_space K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume)
      = ∑' ε : (𝓞 K)ˣ, k (φ ε) := tsum_congr fun ε ↦ log_height_bound_2 _
    _ = ∑' ℓ : L, ∑' ε : (φ ⁻¹' {ℓ}), k (φ ε) := (ENNReal.tsum_fiberwise _ φ).symm
    _ = ∑' ℓ : L, ∑' _ : (φ ⁻¹' {ℓ}), k ℓ := by
        refine tsum_congr fun ℓ ↦ tsum_congr fun ε ↦ ?_
        rw [show φ ε.1 = ℓ from ε.2]
    _ = ∑' ℓ : L, ((torsionOrder K : ℕ) : ENNReal) * k ℓ := by
        refine tsum_congr fun ℓ ↦ ?_
        rw [ENNReal.tsum_const, last_component_5]
        rfl
    _ = ((torsionOrder K : ℕ) : ENNReal) * ∫⁻ p, G p ∂(μ.prod volume) := by
        rw [ENNReal.tsum_mul_left, hR]

end mellin_transform_zeta

end invariant_function_structure
