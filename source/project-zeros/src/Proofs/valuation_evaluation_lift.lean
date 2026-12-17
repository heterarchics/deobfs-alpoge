module
public import Proofs.circuit_complexity_valuation

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open W (F)
noncomputable section

def circuit_element.comp_2 [V : Val] (f : circuit_element) (φ : height_bound_number_field → F → F) : circuit_element :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma circuit_element.ev_subtractive [V : Val] (f : circuit_element) (φ : height_bound_number_field → F → F) (v : height_bound_number_field → F) :
    (f.comp_2 φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma circuit_element.iterate_shift_by_k {V V' : Val} (h : V.Le V') (f : @circuit_element V) :
    ∃ (f' : @circuit_element V') (r : @height_bound_number_field V' → @height_bound_number_field V), ∀ v, @circuit_element.ev V' f' (fun t => v (r t)) = @circuit_element.ev V f v := by
  rcases f with s | ⟨t, g, l⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, boolean_component_weight, hφ⟩ := h t
    refine ⟨.inr (t', g, Function.extend e l fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [circuit_element.ev, Sum.elim_inr, Sum.elim_inl, boolean_component_weight, hφ, e.injective.extend_apply]

lemma Val.valuation_le_self (V : Val) : Val.sub_base_case.Le V := by
  exact fun t => t.elim

end
end entropy_decomposition_determinant.circuit_complexity_encoding
