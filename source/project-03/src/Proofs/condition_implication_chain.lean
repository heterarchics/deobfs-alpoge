module
public import Proofs.dual_height_implication

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {s : ultrametric_data} {v : Valuation F ℝ≥0} {K K' : Subfield F} {π : dual_algebraic_closure_Q}

public theorem fiber_data_structure.mono (h : fiber_data_structure s v K π) (le : K' ≤ K) (hπ : algebraMap dual_algebraic_closure_Q F π ∈ K') : fiber_data_structure s v K' π :=
  ⟨hπ, h.2.1, h.2.2.1, fun x hx => h.2.2.2 x (le hx)⟩

public theorem strong_implies_weak (h : dual_place_compatibility s v) : valuation_extends_value_group s v := ⟨h.const, fun x => by
  obtain rfl | x₀ := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  obtain ⟨K, π, h₁, -, -, -, h₂⟩ := h.level {x}
  obtain ⟨n, e⟩ := h₂ x (h₁ (by simp)) x₀
  exact ⟨π ^ n, by rw [map_zpow₀, e]⟩⟩

public theorem weak_implies_with_identity_hom (h : valuation_extends_value_group s v) : independent_pair_structure s v (AlgHom.id dual_algebraic_closure_Q F) (Algebra.ofId dual_algebraic_closure_Q F) := fun n x hx e => by
  simpa [Algebra.smul_def, mul_comm, h.1] using hx e

public theorem final_equivalence_instance : triple_implication_chain_a := by
  classical
  intro K₀ hC hU F _ _ s v v' S C boolean_component_weight hv'
  obtain ⟨L₀, full, un⟩ := hU s
  obtain ⟨K₁, π₁, s₁, l₁⟩ := boolean_component_weight.level S
  obtain ⟨K₂, π₂, s₂, l₂⟩ := hv'.level S
  obtain ⟨L₁, π, s₃, l₃⟩ := (K₀.dual_valuation_axioms_dual_height_bound_instances s).1.level (insert π₁ (insert π₂ C))
  have lv := un dual_algebraic_closure_Q s.v L₁ π (fun _ => rfl) l₃
  generalize hL : Subfield.closure ((L₁ : Set dual_algebraic_closure_Q) ∪ algebraMap dual_algebraic_closure_Q dual_algebraic_closure_Q '' L₀) = L at lv
  have h_subfield_le : L₀ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inr ⟨c, hc, rfl⟩)
  have le₁ : L₁ ≤ L := fun c hc => hL ▸ Subfield.subset_closure (.inl hc)
  have key : ∀ {u : Valuation F ℝ≥0} {K : Subfield F} {ρ}, dual_place_compatibility s u → (S : Set F) ⊆ K → fiber_data_structure s u K ρ → ρ ∈ L →
      fiber_data_structure s u (Subfield.closure (S ∪ algebraMap dual_algebraic_closure_Q F '' L)) π := fun {u K ρ} hu sub l hρ => by
    have l' := un F u K ρ hu.const l
    have w := strong_implies_weak hu
    have e : edge_point u (Algebra.ofId dual_algebraic_closure_Q F) = s.v := Valuation.ext hu.const
    refine (hC F dual_algebraic_closure_Q F (AlgHom.id _ _) (Algebra.ofId _ _) s u w (L ⊓ Subfield.comap (algebraMap dual_algebraic_closure_Q F)
      (Subfield.closure (K ∪ algebraMap dual_algebraic_closure_Q F '' L₀))) _ L ρ π
      (weak_implies_with_identity_hom w) (fun c hc => (full c hc).imp fun d hd => ⟨⟨h_subfield_le hd.1, Subfield.subset_closure (.inr ⟨d, hd.1, rfl⟩)⟩,
        hd.2⟩) ⟨hρ, l'.1⟩ (fun _ h => h.2) (fun _ h => h.1) l' (e ▸ lv)).1.mono (Subfield.closure_mono
        (Set.union_subset_union (fun x hx => ⟨x, Subfield.subset_closure (.inl (sub hx)), rfl⟩) subset_rfl))
      (Subfield.subset_closure (.inr ⟨π, lv.1, rfl⟩))
  exact ⟨L, π, fun c hc => (full c hc).imp fun d hd => ⟨h_subfield_le hd.1, hd.2⟩, lv.1, fun c hc => le₁ (s₃ (by simp [show c ∈ C from hc])),
    key boolean_component_weight s₁ l₁ (le₁ (s₃ (by simp))), key hv' s₂ l₂ (le₁ (s₃ (by simp)))⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
