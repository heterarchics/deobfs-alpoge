import Proofs.transcendence_witness
import Proofs.primrec_height_bound
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.primitive_recursive_approximation
open arithmetical_definability.construction_data_bounded_families_cusp_forms
open derivation_frame_existence.primcodable_structure.quadratic_form_integral_limit (primrec_composition_preserves_relation pm)

def arr_2 (k : ℕ) (t : ℕ → ℂ) (T : Type) [has_injective_code T] (i : T) : ℂ := t (k.pair (has_injective_code.cd i))
def multi_arg_recurrence (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) (t : ℕ → ℂ) (n : ℕ) : Prop :=
  graded_data_structure m (arr_2 0 t (Fin C)) (arr_2 2 t (Fin N)) (arr_2 3 t (Fin s ⊕ Fin r)) (arr_2 4 t (Option (Fin r))) →
    conclusion_hypotheses R n m (arr_2 0 t (Fin C)) (arr_2 1 t ℕ) (arr_2 2 t (Fin N)) (arr_2 3 t (Fin s ⊕ Fin r)) (arr_2 4 t (Option (Fin r)))
def packed_recurrence (R : ℕ → ℕ → ℕ) (c : ℕ) : (ℕ → ℂ) → ℕ → Prop :=
  multi_arg_recurrence R c.unpair.1 c.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.1 c.unpair.2.unpair.2.unpair.2.unpair.2
theorem packed_recurrence_unfold (R : ℕ → ℕ → ℕ) (m C N s r : ℕ) : packed_recurrence R (m.pair (C.pair (N.pair (s.pair r)))) = multi_arg_recurrence R m C N s r := by
  simp only [packed_recurrence, Nat.unpair_pair]
theorem seq_extract_extend (W : ℕ → ℕ → ℂ) (k : ℕ) {T : Type} [has_injective_code T] (x : T → ℂ) (h : W k = Function.extend has_injective_code.cd x 0) : arr_2 k (fun n => W n.unpair.1 n.unpair.2) T = x :=
  _root_.funext fun i => by
    simp only [arr_2, Nat.unpair_pair]
    rw [h]
    exact has_injective_code.inj.extend_apply x 0 i
theorem array_seq_extract (K : full_closure_structure) (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (k : ℕ) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] : vec_2 Γ fun a => arr_2 k (Γ.arr a) (ι a) := by
  have i : prime_ideal_with_homogeneous_conditions (Γ.index_reindexing_map ι) fun z => has_injective_code.cd z.2 := (K.mor Γ ι).2.2.2.1
  have j := primrec_composition_preserves_relation (g := fun e => k.pair e) (Primrec₂.natPair.comp (Primrec.const k) Primrec.id) i
  have a := K.morphism_encodability_closure.2.2.1 (Γ.index_reindexing_map ι) _ j
  exact a
theorem primitive_recursive_packed_recurrence (K : full_closure_structure) (primitive_recursive_computation_lift : primitive_recursive_computation_lift_transcendence_main_conjectures) {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {c n : Γ.α → ℕ} (hc : prime_ideal_with_homogeneous_conditions Γ c) (hn : prime_ideal_with_homogeneous_conditions Γ n) : formula_in_context Γ fun a => packed_recurrence R (c a) (Γ.arr a) (n a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have primrec_snd_unpair : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have c1 := primrec_composition_preserves_relation primrec_snd_unpair hc
  have c2 := primrec_composition_preserves_relation primrec_snd_unpair c1
  have matrix_divisibility_implies_subspace_preservation := primrec_composition_preserves_relation primrec_snd_unpair c2
  have a := primitive_recursive_computation_lift Γ R n _ _ _ _ _ _ _ _ _ _ hR hn (primrec_composition_preserves_relation u1 hc) (primrec_composition_preserves_relation u1 c1) (primrec_composition_preserves_relation u1 c2) (primrec_composition_preserves_relation u1 matrix_divisibility_implies_subspace_preservation) (primrec_composition_preserves_relation primrec_snd_unpair matrix_divisibility_implies_subspace_preservation) (array_seq_extract K Γ 0 _) (array_seq_extract K Γ 1 fun _ => ℕ) (array_seq_extract K Γ 2 _) (array_seq_extract K Γ 3 _) (array_seq_extract K Γ 4 _)
  exact a

theorem primitive_recursive_computation_lift_primitive_recursive_approximation (log : arithmetical_definability.construction_data_bounded_families_cusp_forms.godel_class_exists) (full_closure_structure_instance : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) (bounded_minimization_computable_bounded_minimization : arithmetical_definability.construction_data_bounded_families_cusp_forms.bounded_minimization_computable_godel_encoding_and_encodability) (primitive_recursive_computation_lift : transcendence_main_conjectures.primitive_recursive_computation_lift_transcendence_main_conjectures) : transcendence_main_conjectures.unbounded_implies_bounded_transcendence_main_conjectures := by
  intro qc E R kl
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : prime_ideal_with_homogeneous_conditions (((top L).index_reindexing_map fun _ => ℕ).index_reindexing_map fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := primitive_recursive_packed_recurrence full_closure_structure_instance primitive_recursive_computation_lift kl.1 _ k (full_closure_structure_instance.mor ((top L).index_reindexing_map fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (full_closure_structure_instance.bdd ((top L).index_reindexing_map fun _ => ℕ) (fun _ => Unit) (full_closure_structure_instance.bprime_vanishes_on_shifted_rep _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (full_closure_structure_instance.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => packed_recurrence R z.1.1 z.1.2 b) f
  have p : ∀ {v : ℕ → ℕ}, Primrec v → Primrec fun e : ℕ => e.pair (v e) := fun h => Primrec₂.natPair.comp Primrec.id h
  have co : ∀ m C N s r t, ∃ n, multi_arg_recurrence R m C N s r t n := fun m C N s r t => by
    by_contra z
    exact z ⟨0, fun h => (z ((qc E R kl m C N s r _ (arr_2 1 t ℕ) _ _ _ h).imp fun n q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := bounded_minimization_computable_bounded_minimization L (fun a M => ∃ b ≤ M, packed_recurrence R a.1 a.2 b) (fun e => e.pair (e.pair (e.pair (e.pair e)))) (p (p (p (p Primrec.id)))) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ _ _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun σ m C N s r κ e ξ η v hy l => ?_⟩
  have l' : m + C + N + s + r ≤ σ := l
  obtain ⟨W, kronecker_delta_index, period_matrix_col0, period_matrix_col1, third_moment_residual, fourth_moment_residual⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend has_injective_code.cd κ 0 ∧ W 1 = Function.extend has_injective_code.cd e 0 ∧ W 2 = Function.extend has_injective_code.cd ξ 0 ∧
      W 3 = Function.extend has_injective_code.cd η 0 ∧ W 4 = Function.extend has_injective_code.cd v 0 :=
    ⟨fun j => [Function.extend has_injective_code.cd κ 0, Function.extend has_injective_code.cd e 0, Function.extend has_injective_code.cd ξ 0, Function.extend has_injective_code.cd η 0, Function.extend has_injective_code.cd v 0].getD j 0,
      rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, lb, q⟩ := h σ (m.pair (C.pair (N.pair (s.pair r))), fun n => W n.unpair.1 n.unpair.2)
    (pm (by omega) (pm (by omega) (pm (by omega) (pm (by omega) (by omega)))))
  have q' : packed_recurrence R (m.pair (C.pair (N.pair (s.pair r)))) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [packed_recurrence_unfold, multi_arg_recurrence, seq_extract_extend W 0 κ kronecker_delta_index, seq_extract_extend W 1 e period_matrix_col0, seq_extract_extend W 2 ξ period_matrix_col1, seq_extract_extend W 3 η third_moment_residual, seq_extract_extend W 4 v fourth_moment_residual] at q'
  exact ⟨b, lb, q' hy⟩

end transcendence_main_conjectures.primitive_recursive_approximation
