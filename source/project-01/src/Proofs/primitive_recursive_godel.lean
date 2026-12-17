import Proofs.injective_encoding_instances
import Proofs.primrec_interleave
set_option autoImplicit false

namespace arithmetical_definability.primitive_recursive_foundation

theorem word_map_in_power (P : ℕ → E → Prop) (b : ℕ → ℕ) (h : good_basis_data id P) (hb : Primrec b) : good_basis_data id fun (k : ℕ) t => ∀ n < b k, P (k.pair n) t := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.multi_poly_index_map _ _ (probability_x hb) Primrec₂.right (.all φ), fun k t => ?_⟩
  simp only [tangent_space_structure.truncation_cone_approximation, Nat.unpair_pair, h, id]

theorem godel_from_consistency_proof : arithmetical_definability.construction_data_bounded_families_cusp_forms.godel_from_consistency := fun s => ⟨{
  G := good_basis_data id
  add := ⟨.multi_poly_index_map _ _ .id primrec_mod_three .add, fun _ _ => eq_comm⟩
  mul := ⟨.multi_poly_index_map _ _ .id primrec_mod_three .mul, fun _ _ => eq_comm⟩
  nat := fun p h => (word_map_in_power (fun _ _ => False) _ ⟨.and .one (.not .one), fun _ _ => (and_not_self_iff _).symm⟩ (negation_equiv h).1).imp fun _ o k t => ((negation_equiv h).2 k).trans (o k t)
  not := fun _ ⟨φ, h⟩ => ⟨.not φ, fun k t => not_congr (h k t)⟩
  and := fun _ _ ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨.and φ ψ, fun k t => and_congr (h k t) (h' k t)⟩
  multi_poly_index_map := fun _ g v ⟨φ, h⟩ hg ratio_le_sum_cross => ⟨.multi_poly_index_map g v hg ratio_le_sum_cross φ, fun k t => h (g k) (t ∘ v k)⟩
  word_map_in_power := word_map_in_power
  all := fun P b ⟨φ, h⟩ hb => ⟨.not (.ex (.and (.multi_poly_index_map _ _ .id (Primrec₂.const 1) .add) (.not (.multi_poly_index_map _ _ .id (primrec_interleave_helper hb) φ)))), fun k t =>
    (interleave_sequence_property (m := construction_data_bounded_families_cusp_forms.matrix_patch) (fun _ _ _ => rfl) b k (P k) t).trans (not_congr (exists_congr fun _ => and_congr Iff.rfl (not_congr (h k _))))⟩
  search := fun P ⟨φ, h⟩ => s (fun a => P (Nat.pair a.1 a.2)) ⟨φ, fun _ e => h _ e⟩ }⟩

end arithmetical_definability.primitive_recursive_foundation
