import Proofs.injective_encoding_instances

set_option autoImplicit false
namespace arithmetical_definability.measurable_operator_properties
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.construction_data_bounded_families_cusp_forms.has_injective_code Function

theorem G_implication (L : godel_structure) {P Q : ℕ → (ℕ → ℂ) → Prop} (p : L.G P) (q : L.G Q) : L.G fun k t => P k t → Q k t := by
  simpa only [not_and, not_not] using L.not _ (L.and _ _ p (L.not _ q))
theorem primrec_compose_zero (L : godel_structure) {v : ℕ → ℕ} (h : Primrec v) : L.G fun k t => t (v k) = 0 := by
  simpa only [comp_apply, left_eq_add] using L.multi_poly_index_map _ id (fun k _ => v k) L.add Primrec.id (h.comp Primrec.fst)
theorem primrec_rel_unpair (L : godel_structure) {m : ℕ → ℕ → Prop} (h : PrimrecRel m) : L.G fun k _ => m k.unpair.1 k.unpair.2 :=
  L.nat _ (h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
theorem odd_power_in_subgroup {v : ℕ → ℕ} (h : Primrec v) : Primrec fun k => 2 * v k + 1 := Primrec.nat_double_succ.comp h
theorem interleave_odd_index_measurable_operator_properties (t u : ℕ → ℂ) (n : ℕ) : matrix_patch t u (2 * n + 1) = u n := by
  rw [matrix_patch, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

variable {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)]
theorem measurable_implication {P Q : Γ.α → Prop} (p : formula_in_context Γ P) (q : formula_in_context Γ Q) : formula_in_context Γ fun a => P a → Q a :=
  p.elim fun _ p => q.elim fun _ q => ⟨_, G_implication _ p.1 q.1, fun a => imp_congr (p.2 a) (q.2 a)⟩
theorem measurable_forall_prop (T : adic_completion_fundamentals Γ ι) {P : ∀ a, ι a → Prop} (h : formula_in_context (Γ.index_reindexing_map ι) fun z => P z.1 z.2) : formula_in_context Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, pb, pm, t⟩ := T
  obtain ⟨P', g, e⟩ := h
  refine ⟨_, Γ.L.word_map_in_power _ b (G_implication _ (primrec_rel_unpair _ pm) g) pb, fun a => ⟨fun h n _ u => ?_, fun h i => (e ⟨a, i⟩).2 (h _ ((t a).1 i) ?_)⟩⟩
  · rw [Nat.unpair_pair] at u
    obtain ⟨i, rfl⟩ := ((t a).2 n).1 u
    exact (e ⟨a, i⟩).1 (h i)
  · rw [Nat.unpair_pair]
    exact ((t a).2 _).2 ⟨i, rfl⟩
theorem measurable_forall_complex (T : adic_completion_fundamentals Γ ι) {P : ∀ a, (ι a → ℂ) → Prop} (h : formula_in_context (Γ.element_family_pullback_morphism ι) fun z => P z.1 z.2) : formula_in_context Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, pb, pm, t⟩ := T
  obtain ⟨P', g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (G_implication _ (Γ.L.word_map_in_power _ b (G_implication _ (Γ.L.not _ (primrec_rel_unpair _ pm)) (primrec_compose_zero _ (odd_power_in_subgroup (Primrec.snd.comp Primrec.unpair)))) pb) g) pb, fun a => ?_⟩
  simp only [Nat.unpair_pair, interleave_odd_index_measurable_operator_properties, (t a).2]
  refine ⟨fun h u u1 primrec_snd_unpair => ?_, fun h x => (e ⟨a, x⟩).2 (h _ (fun n l => extend_apply' _ _ _ fun ⟨i, w⟩ => (w ▸ (t a).1 i).not_ge l) fun n _ w => extend_apply' _ _ _ w)⟩
  have : u = extend cd (fun i : ι a => u (cd i)) 0 := funext fun n => by
    by_cases w : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := w
      rw [inj.extend_apply]
    · rw [extend_apply' _ _ _ w]
      exact (lt_or_ge n _).elim (primrec_snd_unpair n · w) (u1 n)
  rw [this]
  exact (e ⟨a, _⟩).1 (h _)
theorem box_f_component (T : adic_completion_fundamentals Γ ι) {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x) : formula_in_context ((Γ.element_family_pullback_morphism ι).index_reindexing_map fun z => ι z.1) fun z => z.1.2 z.2 = x z.1.1 z.2 := by
  obtain ⟨b, m, pb, -, t⟩ := T
  obtain ⟨Q, g, e⟩ := h
  refine ⟨_, Γ.L.multi_poly_index_map Q id (fun k n => if n % 2 = 0 then n else if n = 1 then 2 * k.unpair.2 + 1 else 2 * b k.unpair.1 + 1) g Primrec.id
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) Primrec.snd
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) ((odd_power_in_subgroup (Primrec.snd.comp Primrec.unpair)).comp Primrec.fst)
        ((odd_power_in_subgroup (pb.comp (Primrec.fst.comp Primrec.unpair))).comp Primrec.fst))), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (congrArg (Q _) (funext fun n => ?_)).to_iff⟩
  simp only [comp_apply, Nat.unpair_pair]
  split_ifs with p q
  · simp only [matrix_patch, p, ite_true]
  · rw [q, interleave_odd_index_measurable_operator_properties, inj.extend_apply]
    exact (interleave_odd_index_measurable_operator_properties _ _ 0).trans (inj.extend_apply _ _ ())
  · rw [interleave_odd_index_measurable_operator_properties, extend_apply' _ _ _ fun ⟨j, w⟩ => ((t a).1 j).ne w, matrix_patch, ite_eq_right p]
    exact extend_apply' _ _ _ fun ⟨_, (w : 0 = n / 2)⟩ => by omega

theorem measurable_instance : encodability_closure_axioms := ⟨fun Γ _ _ ⟨_, g, e⟩ => ⟨⟨_, Γ.L.not _ g, fun a => (e a).not⟩, fun ⟨_, g', e'⟩ => ⟨_, Γ.L.and _ _ g g', fun a => (e a).and (e' a)⟩⟩,
  fun Γ _ ⟨q, h, e⟩ => ⟨_, Γ.L.nat q h, e⟩, fun Γ ι _ _ T => ⟨fun _ => measurable_forall_prop T, fun P h => ⟨measurable_forall_complex T h, fun x v => by
    have T' : adic_completion_fundamentals (Γ.element_family_pullback_morphism ι) fun z => ι z.1 := T.imp fun _ => Exists.imp fun _ u => ⟨u.1, u.2.1, fun z => u.2.2 z.1⟩
    simpa only [← funext_iff, forall_eq] using measurable_forall_complex T (P := fun a y => (∀ i, y i = x a i) → P a y)
      (measurable_implication (measurable_forall_prop T' (P := fun z i => z.2 i = x z.1 i) (box_f_component T v)) h)⟩⟩⟩
end arithmetical_definability.measurable_operator_properties
