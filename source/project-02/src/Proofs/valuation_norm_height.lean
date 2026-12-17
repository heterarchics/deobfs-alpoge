import Proofs.almost_everywhere_ring_hom

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter
open scoped NNReal

def valuation_to_absolute_value_valuation_norm_height_bounds {k : Type} [Field k] (β : Valuation k ℝ≥0) : AbsoluteValue k ℝ where
  toFun a := β a
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ β a + β b := (β.map_add a b).trans (max_le le_self_add le_add_self)
    exact_mod_cast h

theorem valuation_to_absolute_value_coeq {k : Type} [Field k] (β : Valuation k ℝ≥0) : ⇑(valuation_to_absolute_value_valuation_norm_height_bounds β) = fun a => (β a : ℝ) := rfl

theorem valuation_to_absolute_value_nonarchimedean {k : Type} [Field k] (β : Valuation k ℝ≥0) : IsNonarchimedean (valuation_to_absolute_value_valuation_norm_height_bounds β) := fun a b => by
  have h := β.map_add a b
  simp only [valuation_to_absolute_value_coeq]
  exact_mod_cast h

section Mat

variable {k J : Type} [Field k] {r : ℕ} (v : k → ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ)

def norm_from_origin (a : Fin r → k) : ℝ := ⨆ j, v (∑ i, a i * A i j) * ω j

def top : ℝ := ⨆ p : Fin r × J, v (A p.1 p.2) * ω p.2

def top_determinant_sup : ℝ := ⨆ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j)

def height_bound_valuation_norm_height_bounds : ℝ := max 1 (top v A ω) ^ r * max 1 (top_determinant_sup v A ω)⁻¹

def column_update_ratio (p : Fin r → k) : ℝ := (⨆ x : (Fin r → J) × Fin r,
  v ((A.submatrix id x.1).updateCol x.2 p).det * ∏ j ∈ Finset.univ.erase x.2, ω (x.1 j)) / top_determinant_sup v A ω

end Mat

structure valuation_data_valuation_norm_height_bounds (K : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : K → k
  v : AbsoluteValue k ℝ

attribute [instance] valuation_data_valuation_norm_height_bounds.field

variable {K : Type} [Field K]

variable (K) in
def gen : Filter (valuation_data_valuation_norm_height_bounds K) := ⨅ p : K × K,
  Filter.principal {τ | τ.φ (p.1 + p.2) = τ.φ p.1 + τ.φ p.2 ∧ τ.φ (p.1 * p.2) = τ.φ p.1 * τ.φ p.2 ∧ τ.φ 1 = 1}

theorem phi_converges_to_ring_hom : almost_everywhere_ring_hom_scheme_height_bounds (gen K) fun τ : valuation_data_valuation_norm_height_bounds K => τ.φ :=
  ⟨fun a b => mem_iInf_of_mem (a, b) fun _ h => h.1, fun a b => mem_iInf_of_mem (a, b) fun _ h => h.2.1,
    mem_iInf_of_mem (0, 0) fun _ h => h.2.2⟩

theorem generic_property_lifts_to_family {I k : Type} [Field k] {U : Filter I} {φ : I → K → k} (h : almost_everywhere_ring_hom_scheme_height_bounds U (B := fun _ => k) φ)
    {p : valuation_data_valuation_norm_height_bounds K → Prop} (hp : ∀ᶠ τ in gen K, p τ) : ∀ᶠ i in U, ∀ v, p ⟨k, φ i, v⟩ := by
  have ht : Tendsto (fun x : I × AbsoluteValue k ℝ => (⟨k, φ x.1, x.2⟩ : valuation_data_valuation_norm_height_bounds K)) (U ×ˢ ⊤) (gen K) :=
    tendsto_iInf.mpr fun q => tendsto_principal.mpr
      (tendsto_fst.eventually ((h.add q.1 q.2).and ((h.mul q.1 q.2).and h.one)))
  have := ht.eventually hp
  rw [← principal_univ, eventually_prod_principal_iff] at this
  exact this.mono fun i hi v => hi v trivial

theorem at_commutes_with_ring_hom {k : Type} [Field k] (φ : K →+* k) {p : valuation_data_valuation_norm_height_bounds K → Prop} (hp : ∀ᶠ τ in gen K, p τ)
    (v : AbsoluteValue k ℝ) : p ⟨k, φ, v⟩ :=
  (generic_property_lifts_to_family (almost_everywhere_ring_hom_scheme_height_bounds.ring_hom_implies_ae_ring_hom (pure ()) (B := fun _ => k) fun _ => φ) hp :) v

def valuation_data_valuation_norm_height_bounds.sup_2 (τ : valuation_data_valuation_norm_height_bounds K) (S : Finset K) : ℝ := ⨆ a : S, τ.v (τ.φ a)

variable (A : Subfield K)

def polynomial_data_structure (f : ∀ τ : valuation_data_valuation_norm_height_bounds K, τ.k) : Prop := ∃ a ∈ A, ∀ᶠ τ in gen K, f τ = τ.φ a

def grid_index_type (f : valuation_data_valuation_norm_height_bounds K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ T, t ≠ 0) ∧
  ∀ᶠ τ in gen K, f τ = τ.sup_2 S / τ.sup_2 T

def is_log_ratio_of_suprema (f : valuation_data_valuation_norm_height_bounds K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ S, t ≠ 0) ∧
  (∃ t ∈ T, t ≠ 0) ∧ ∀ᶠ τ in gen K, f τ = Real.log (τ.sup_2 S) - Real.log (τ.sup_2 T)

end bounded_height_framework.scheme_height_bounds.binary_tree
