module

public import Proofs.circuit_complexity_valuation

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open W (F)
noncomputable section

def circuit_element.sub_2 [V : Val] (f : circuit_element) (φ : mass_structure → F → F) : circuit_element :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma circuit_element.map_evaluation_lemma [V : Val] (f : circuit_element) (φ : mass_structure → F → F) (v : mass_structure → F) :
    (f.sub_2 φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma circuit_element.gen_sub_iterate {V V' : Val} (h : V.Le V') (f : @circuit_element V) :
    ∃ (f' : @circuit_element V') (r : @mass_structure V' → @mass_structure V), ∀ v, @circuit_element.ev V' f' (fun t => v (r t)) = @circuit_element.ev V f v := by
  rcases f with s | ⟨t, gate, lit⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, h_homogeneous_2, hφ⟩ := h t
    refine ⟨.inr (t', gate, Function.extend e lit fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [circuit_element.ev, Sum.elim_inl, Sum.elim_inr, h_homogeneous_2, hφ, e.injective.extend_apply]

lemma Val.valuation_le_self (V : Val) : Val.nil_list.Le V := fun t => t.elim

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
