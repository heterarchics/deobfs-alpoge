import Proofs.injective_encoding_instances
import Proofs.primrec_unpairing_closure

set_option autoImplicit false
namespace arithmetical_definability.list_encoding_and_primrec_closure
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.construction_data_bounded_families_cusp_forms.has_injective_code

theorem interleave_odd_index_measurable_operator_properties (t u : ℕ → ℂ) (n : ℕ) : matrix_patch t u (2 * n + 1) = u n := by
  have a : ¬ (2 * n + 1) % 2 = 0 := by omega
  have b : (2 * n + 1) / 2 = n := by omega
  simp only [matrix_patch, a, b, ite_false]
variable {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {P Q : Γ.α → Prop}
theorem almost_everywhere_congruent_iff (h : formula_in_context Γ P) (e : ∀ a, Q a ↔ P a) : formula_in_context Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem ae_negation (h : formula_in_context Γ P) : formula_in_context Γ fun a => ¬ P a := let ⟨_, g, e⟩ := h; ⟨_, Γ.L.not _ g, fun a => not_congr (e a)⟩
theorem ae_conjunction (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a ∧ Q a :=
  let ⟨_, g, e⟩ := h; let ⟨_, g', e'⟩ := h'; ⟨_, Γ.L.and _ _ g g', fun a => and_congr (e a) (e' a)⟩
variable {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)] (T : adic_completion_fundamentals Γ ι)
include T
theorem forall_swap_forall_indexed (P : ∀ a, ι a → Prop) (h : formula_in_context (Γ.index_reindexing_map ι) fun z => P z.1 z.2) : formula_in_context Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.word_map_in_power _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.nat _ (hm.comp primrec_unpair_fst_list_encoding_and_primrec_closure primrec_unpair_snd_list_encoding_and_primrec_closure)) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2]
  exact ⟨fun h n _ ⟨⟨i, z⟩, r⟩ => r (z ▸ (e ⟨a, i⟩).1 (h i)), fun h i => (e ⟨a, i⟩).2 (not_not.1 fun r => h _ ((H a).1 i) ⟨⟨i, rfl⟩, r⟩)⟩
theorem forall_swap_forall_function (P : ∀ a, (ι a → ℂ) → Prop) (h : formula_in_context (Γ.element_family_pullback_morphism ι) fun z => P z.1 z.2) : formula_in_context Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨R, g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.word_map_in_power _ b (Γ.L.not _ (Γ.L.and _ _ (Γ.L.not _ (Γ.L.nat _ (hm.comp primrec_unpair_fst_list_encoding_and_primrec_closure primrec_unpair_snd_list_encoding_and_primrec_closure)))
    (Γ.L.not _ (Γ.L.multi_poly_index_map _ id _ Γ.L.add Primrec.id primrec_unpair_snd_const)))) hb) (Γ.L.not _ g))) hb, fun a => ?_⟩
  simp only [Nat.unpair_pair, (H a).2, Function.comp_apply, interleave_odd_index_measurable_operator_properties, left_eq_add]
  refine ⟨fun h u z ⟨z', r⟩ => r ?_, fun h x => (e ⟨a, x⟩).2 (not_not.1 fun r => h (Function.extend cd x 0) (fun n l => Function.extend_apply' _ _ _ ?_)
    ⟨fun n _ q => q.2 (Function.extend_apply' _ _ _ q.1), r⟩)⟩
  · rw [← extend_injective_recovery (inj (T := ι a)) u fun n q => (lt_or_ge n _).elim (fun l => not_not.1 fun y => z' n l ⟨q, y⟩) (z n)]
    exact (e ⟨a, _⟩).1 (h _)
  · rintro ⟨i, rfl⟩
    exact ((H a).1 i).not_ge l
theorem subst (P : ∀ a, (ι a → ℂ) → Prop) (h : formula_in_context (Γ.element_family_pullback_morphism ι) fun z => P z.1 z.2) (x : ∀ a, ι a → ℂ) (hx : vec_2 Γ x) : formula_in_context Γ fun a => P a (x a) := by
  have T' := T
  obtain ⟨b, m, hb, hm, H⟩ := T'
  obtain ⟨R, g, e⟩ := hx
  have q : formula_in_context ((Γ.element_family_pullback_morphism ι).index_reindexing_map fun z => ι z.1) fun w => w.1.2 w.2 = x w.1.1 w.2 := by
    refine ⟨_, Γ.L.multi_poly_index_map _ id _ g Primrec.id (primrec_pairing_helper_binary hb), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (iff_of_eq (congrArg (R _) (funext fun j => ?_)))⟩
    show matrix_patch (Γ.arr a) (Function.extend cd (fun _ : Unit => y i) 0) j = matrix_patch (Γ.arr a) (Function.extend cd y 0) (fin_n_vector b ((Γ.enc a).pair (cd i)) j)
    rw [fin_n_vector, Nat.unpair_pair]
    split_ifs with h1 h2
    · simp only [matrix_patch, h1, ite_true]
    · rw [interleave_odd_index_measurable_operator_properties, inj.extend_apply]
      simp only [matrix_patch, h1, h2, ite_false]
      exact (inj (T := Unit)).extend_apply _ _ ()
    · rw [interleave_odd_index_measurable_operator_properties, Function.extend_apply' _ _ _ fun ⟨i, z⟩ => ((H a).1 i).ne z]
      simp only [matrix_patch, h1, ite_false]
      exact Function.extend_apply' _ _ _ fun ⟨_, z⟩ => h2 z.symm
  have s := forall_swap_forall_indexed (Γ := Γ.element_family_pullback_morphism ι) (ι := fun z => ι z.1) ⟨b, m, hb, hm, fun z => H z.1⟩ (fun z i => z.2 i = x z.1 i) q
  exact almost_everywhere_congruent_iff (forall_swap_forall_function T (fun a y => ¬ ((∀ i, y i = x a i) ∧ ¬ P a y)) (ae_negation (ae_conjunction s (ae_negation h)))) fun a =>
    ⟨fun p y r => r.2 ((funext r.1 : y = x a).symm ▸ p), fun p => not_not.1 fun r => p _ ⟨fun _ => rfl, r⟩⟩
omit T

theorem measurable_instance : arithmetical_definability.construction_data_bounded_families_cusp_forms.encodability_closure_axioms := ⟨fun _ _ _ h => ⟨ae_negation h, ae_conjunction h⟩, fun Γ _ ⟨q, hq, e⟩ => ⟨_, Γ.L.nat q hq, e⟩,
  fun _ _ _ _ T => ⟨forall_swap_forall_indexed T, fun P h => ⟨forall_swap_forall_function T P h, subst T P h⟩⟩⟩
end arithmetical_definability.list_encoding_and_primrec_closure
