import Proofs.transcendence_conditions
import Proofs.packed_recurrence

set_option autoImplicit false
namespace transcendence_main_conjectures.derivation_valuation_discriminant
open arithmetical_definability.construction_data_bounded_families_cusp_forms
open derivation_frame_existence.primcodable_structure.quadratic_form_integral_limit (primrec_composition_preserves_relation pm)
open primitive_recursive_approximation (arr_2 seq_extract_extend array_seq_extract)
def rank_approximation_property (n s : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := Irreducible (mv_poly_from_option_function (arr_2 0 t (Fin s → Option (Fin (n + 1))))) → lattice_structure b (mv_poly_from_option_function (arr_2 0 t (Fin s → Option (Fin (n + 1)))))
def sign_order_encard_bounds (c : ℕ) : (ℕ → ℂ) → ℕ → Prop := rank_approximation_property c.unpair.1 c.unpair.2
theorem pair_unpair_roundtrip (n s : ℕ) : sign_order_encard_bounds (n.pair s) = rank_approximation_property n s := by simp only [sign_order_encard_bounds, Nat.unpair_pair]
theorem fin_rank_congruence (K : full_closure_structure) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {n : Γ.α → ℕ} (h : prime_ideal_with_homogeneous_conditions Γ n) : adic_completion_fundamentals Γ fun a => Fin (n a) := (K.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem binomial_congruence (K : full_closure_structure) (m_theorem : parametric_oestreicher_conjecture) (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {c b : Γ.α → ℕ} (hc : prime_ideal_with_homogeneous_conditions Γ c) (hb : prime_ideal_with_homogeneous_conditions Γ b) : formula_in_context Γ fun a => sign_order_encard_bounds (c a) (Γ.arr a) (b a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have primrec_snd_unpair : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have n : prime_ideal_with_homogeneous_conditions Γ fun a => (c a).unpair.1 := primrec_composition_preserves_relation u1 hc
  have s : prime_ideal_with_homogeneous_conditions Γ fun a => (c a).unpair.2 := primrec_composition_preserves_relation primrec_snd_unpair hc
  have n1 : prime_ideal_with_homogeneous_conditions Γ fun a => (c a).unpair.1 + 1 := primrec_composition_preserves_relation (g := fun e => e + 1) Primrec.succ n
  have p := ((K.map_aeval_2 Γ _ (fin_rank_congruence K n1)).1 _ s).2.1 _ (array_seq_extract K Γ 0 _)
  have a := m_theorem Γ b _ _ hb n p
  exact a
theorem residue_map_applies_to_element (log : arithmetical_definability.construction_data_bounded_families_cusp_forms.godel_class_exists) (full_closure_structure_instance : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) (bounded_minimization_computable_bounded_minimization : arithmetical_definability.construction_data_bounded_families_cusp_forms.bounded_minimization_computable_godel_encoding_and_encodability) : transcendence_main_conjectures.main_implication_oestreicher := by
  intro rc m_theorem
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : prime_ideal_with_homogeneous_conditions (((top L).index_reindexing_map fun _ => ℕ).index_reindexing_map fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := binomial_congruence full_closure_structure_instance m_theorem _ k (full_closure_structure_instance.mor ((top L).index_reindexing_map fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (full_closure_structure_instance.bdd ((top L).index_reindexing_map fun _ => ℕ) (fun _ => Unit) (full_closure_structure_instance.bprime_vanishes_on_shifted_rep _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (full_closure_structure_instance.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => sign_order_encard_bounds z.1.1 z.1.2 b) f
  have co : ∀ n s t, ∃ b, rank_approximation_property n s t b := fun n s t => by
    by_contra z
    exact z ⟨0, fun h => (z ((rc n _ h).imp fun _ q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := bounded_minimization_computable_bounded_minimization L (fun a M => ∃ b ≤ M, sign_order_encard_bounds a.1 a.2 b) (fun e => e.pair e) (Primrec₂.natPair.comp Primrec.id Primrec.id) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun s n l P d i => ?_⟩
  have cs : ∀ m : ℕ, prime_ideal_with_homogeneous_conditions (top L) fun _ => m := fun m => ⟨fun _ => m, Primrec.const m, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := (((full_closure_structure_instance.map_aeval_2 (top L) _ (fin_rank_congruence full_closure_structure_instance (cs (n + 1)))).1 _ (cs s)).1 (0, 0) P).1 d
  obtain ⟨W, kronecker_delta_index⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend has_injective_code.cd x 0 := ⟨fun _ => _, rfl⟩
  obtain ⟨b, lb, q⟩ := h s (n.pair s, fun n => W n.unpair.1 n.unpair.2) (pm l le_rfl)
  have q' : sign_order_encard_bounds (n.pair s) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [pair_unpair_roundtrip, rank_approximation_property, seq_extract_extend W 0 x kronecker_delta_index] at q'
  exact ⟨b, lb, q' i⟩
end transcendence_main_conjectures.derivation_valuation_discriminant
