import Proofs.base_change_admissible

noncomputable section

open scoped LaurentSeries TensorProduct
open Module

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private def submodule_of_maps_into (A : Subalgebra F F⸨X⸩) : Submodule L L⸨X⸩ where
  carrier := {f | ∀ φ : L →ₗ[F] F, f.map φ ∈ A}
  zero_mem' := fun φ => by
    have : (0 : L⸨X⸩).map φ = 0 := by ext; simp
    rw [this]; exact zero_mem A
  add_mem' := fun {x y} hx hy φ => by
    have : (x + y).map φ = x.map φ + y.map φ := by ext; simp
    rw [this]; exact add_mem (hx φ) (hy φ)
  smul_mem' := fun c x hx φ => by
    have : (c • x).map φ = x.map (φ ∘ₗ LinearMap.mulLeft F c) := by ext; simp
    rw [this]; exact hx _

private lemma map_into_submodule {A : Subalgebra F F⸨X⸩} (a : A) :
    a.1.map (algebraMap F L) ∈ submodule_of_maps_into A := fun φ => by
  have : (a.1.map (algebraMap F L)).map φ = φ 1 • a.1 := by
    ext n
    simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  rw [this]; convert A.smul_mem a.2 (φ 1) using 1
  ext n
  simp [Algebra.smul_def, LaurentSeries.algebraMap_apply]

private lemma elements_in_maps_into_submodule {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} {j : A →+* A'} (hj : compatible_field_extension j)
    (f : A') : f.1 ∈ submodule_of_maps_into A := by
  have hf : f ∈ Submodule.span L (Set.range j) := hj.2 ▸ Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [hj.1]; exact map_into_submodule a
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    convert (submodule_of_maps_into A).smul_mem c hx using 1
    ext n
    simp [Algebra.smul_def, LaurentSeries.algebraMap_apply]

private lemma hahn_series_order_eq_eventual_arithmetic_properties {R : Type} [CommRing R] {y : R⸨X⸩} {n : ℤ} (hn : y.coeff n ≠ 0)
    (hlt : ∀ m < n, y.coeff m = 0) : y.order = n := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.1 fun h => ?_)
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  exact hy (HahnSeries.coeff_order_eq_zero.1 (hlt _ h))

private lemma order_preserved_under_map (a : F⸨X⸩) (ha : a ≠ 0) : (a.map (algebraMap F L)).order = a.order :=
  hahn_series_order_eq_eventual_arithmetic_properties (by simpa using ha) fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm]

private lemma order_witnessed_in_subalgebra {A : Subalgebra F F⸨X⸩} {f : L⸨X⸩} (hf : f ∈ submodule_of_maps_into A) (h0 : f ≠ 0) :
    ∃ a ∈ A, a.order = f.order := by
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one F (HahnSeries.coeff_order_eq_zero.not.2 h0)
  exact ⟨f.map φ, hf φ, hahn_series_order_eq_eventual_arithmetic_properties (by simp [hφ])
    fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm]⟩

private lemma orders_equivalence {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} {j : A →+* A'} (hj : compatible_field_extension j)
    (n : ℤ) : (∃ f ∈ A', f.order = n) ↔ ∃ a ∈ A, a.order = n := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    by_cases h0 : f = 0
    · exact ⟨0, zero_mem A, by simp [h0]⟩
    · exact order_witnessed_in_subalgebra (elements_in_maps_into_submodule hj ⟨f, hf⟩) h0
  · rintro ⟨a, ha, rfl⟩
    by_cases h0 : a = 0
    · exact ⟨0, zero_mem A', by simp [h0]⟩
    · refine ⟨(j ⟨a, ha⟩).1, (j ⟨a, ha⟩).2, ?_⟩
      rw [hj.1]; exact order_preserved_under_map a h0

private lemma smoothness_transfer_valuation_base_change (ext : structure_embedding) {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩}
    {j : A →+* A'} (hj : compatible_field_extension j) [Algebra.Smooth F A] : Algebra.Smooth L A' := by
  let _ : Algebra F A' := ((algebraMap L A').comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L A' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : ∀ c : F, j (algebraMap F A c) = algebraMap L A' (algebraMap F L c) := fun c => Subtype.ext (by
    rw [hj.1]
    simp [LaurentSeries.algebraMap_apply]
    ext n
    by_cases h : n = 0 <;> simp [h])
  let j_invariant_abc_analytic_foundation : A →ₐ[F] A' := { j with commutes' := hc }
  let ψ : L ⊗[F] A →ₐ[L] A' := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId L A') j_invariant_abc_analytic_foundation
  obtain ⟨φ', hφ'⟩ := ((ext F L A).2 A' j hj).2 (L ⊗[F] A) Algebra.TensorProduct.includeRight.toRingHom fun c => by
    simp [Algebra.TensorProduct.algebraMap_apply]
  have h₁ : ψ.comp φ' = AlgHom.id L A' := by
    apply AlgHom.toLinearMap_injective
    refine LinearMap.ext_on hj.2 ?_
    rintro _ ⟨a, rfl⟩
    simp [hφ', ψ, j_invariant_abc_analytic_foundation]
  have h₂ : φ'.comp ψ = AlgHom.id L (L ⊗[F] A) := by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.AlgebraTensorModule.curry_injective
    ext
    simp [ψ, j_invariant_abc_analytic_foundation, hφ']
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom ψ φ' h₁ h₂)

theorem implies_base_change_preservation_valuation_base_change_2 : implies_base_change_preservation_valuation_base_change_3 := by
  intro _ ext F L _ _ _ g A A' j hj hA
  obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, add_order_eq_n, sieve_nonzero_cond⟩ := hA
  refine ⟨smoothness_transfer_valuation_base_change ext hj, fun f hf => ?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := (orders_equivalence hj f.order).1 ⟨f, hf, rfl⟩
    exact h ▸ add_order_eq_n a ha
  · rw [← sieve_nonzero_cond]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    have := orders_equivalence hj (-(k : ℤ))
    constructor
    · intro h a ha hak
      obtain ⟨f, hf, finrank_pos_6⟩ := this.2 ⟨a, ha, hak⟩
      exact h f hf finrank_pos_6
    · intro h f hf finrank_pos_6
      obtain ⟨a, ha, hak⟩ := this.1 ⟨f, hf, finrank_pos_6⟩
      exact h a ha hak

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
