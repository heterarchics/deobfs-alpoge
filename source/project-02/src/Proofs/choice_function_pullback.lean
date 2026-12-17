import Proofs.forcing_predicate_logic
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.definable_forcing_extension
open bounded_height_framework.algebraic_independence_bounding MvPolynomial computable_polynomial_axioms_and_schanuel Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem choice_function_extension (hG : admissible_growth G) (L : computable_complexity_class G) (SL : encoding_axioms) {Γ : reduction_problem_data} {W : Γ.P → Type}
    {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a : ∀ π, Γ.X π → W π → ℂ}
    (h : norm_decomposition (Γ.color_count W) fun π x => R π x.1 x.2) (ha : is_section_with_fiber Γ W a) : norm_decomposition Γ fun π x => R π x (a π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, ha⟩ := ha
  obtain ⟨d', hd', le⟩ := hd.exists_bound_on_sigma
  have hb : admissible_growth fun π => max (max (G 0) (d' π)) (c π) := ((admissible_growth.const _).max hd').max hc
  refine ⟨fun π => G (G (max (G (max (max (G 0) (d' π)) (c π))) (c π) + 2)),
    hG.comp (hG.comp (((hG.comp hb).max hc).add (.const 2))), fun π => ?_⟩
  obtain ⟨local_term_lattice_bound, ⟨E, v, hE, hR1⟩, e1⟩ := h π
  choose T twisted_derivative eT using fun j : W π => ha ⟨π, j⟩
  have hQ : bounded_complexity_transcendence_main_implications (G (max (max (G 0) (d' π)) (c π))) fun y : Γ.V π ⊕ Fin (c π) → ℂ => ∀ i, definable_at_index v T i y :=
    L.all _ _ _ _ (by simp) fun i => definable_at_index_bound L (fun j => definable_monotone_in_bound (twisted_derivative j)
      (le_max_of_le_left (le_max_of_le_right (le π j)))) (le_max_of_le_left (le_max_left _ _)) i
  have hS : bounded_complexity_transcendence_main_implications (c π) fun y : Γ.V π ⊕ Fin (c π) → ℂ => satisfiable_by_interleave E fun i => (step_indicator_diff_orthogonal_pair_lattice_steps (c π) v i).elim 0 y :=
    ⟨E, step_indicator_diff_orthogonal_pair_lattice_steps (c π) v, hE, fun _ => Iff.rfl⟩
  refine ⟨fun y => ∃ u : Fin (c π) → ℂ, (∀ i, definable_at_index v T i (Sum.elim y u)) ∧
      satisfiable_by_interleave E fun i => (step_indicator_diff_orthogonal_pair_lattice_steps (c π) v i).elim 0 (Sum.elim y u),
    L.ex _ _ _ _ (definable_conjunction_bound L (definable_monotone_in_bound hQ (le_max_left _ _)) (definable_monotone_in_bound hS (le_max_right _ _))), fun x y hr => ?_⟩
  have key : ∀ (j : W π) (t : ℂ), T j (Sum.elim y fun _ => t) ↔ t = a π x j := fun j t =>
    (eT j (x, fun _ => t) (Sum.elim y fun _ => t) ⟨hr, rfl⟩).symm
  refine (e1 (x, a π x) (Sum.elim y (a π x)) ⟨hr, rfl⟩).trans ((hR1 _).trans ?_)
  constructor
  · intro hs
    refine ⟨fun i => (v i).elim 0 (Sum.elim (fun _ => 0) (a π x)), fun i => definable_at_index_of_all fun j frame_derivative_formula =>
      (key j _).2 (by simp [frame_derivative_formula]), SL.of_target E _ _ (fun i hi =>
        (truncate_preserves_evaluation (lt_of_lt_of_le hi hE) fun j frame_derivative_formula => by simp [frame_derivative_formula]).symm) hs⟩
  · rintro ⟨u, hw, hs⟩
    refine SL.of_target E _ _ (fun i hi => truncate_preserves_evaluation (lt_of_lt_of_le hi hE) fun j frame_derivative_formula => ?_) hs
    exact (key j _).1 ((definable_at_index_iff (i := ⟨i, lt_of_lt_of_le hi hE⟩) frame_derivative_formula).1 (hw _))

theorem relation_respects_equality_definable_forcing_extension (tower_monotone_upper : model_theory_axioms) {P : Type} [has_nat_size P] {V : P → Type} {R : ∀ π, (V π → ℂ) → Prop} (h : bundle_section_predicate V R)
    (π : P) (y y' : V π → ℂ) (hs : equivalent_characters y y') (hy : R π y) : R π y' := by
  obtain ⟨c, -, h⟩ := h
  obtain ⟨R', ⟨E, v, -, hR'⟩, e⟩ := h π
  have key : ∀ z : V π → ℂ, R π z ↔ satisfiable_by_interleave E fun i => (v i).elim 0 (Sum.elim Empty.elim z) := fun z =>
    (e (PUnit.unit, z) (Sum.elim Empty.elim z) ⟨trivial, rfl⟩).trans (hR' _)
  have hf : ∀ z : V π → ℂ, (fun i => (v i).elim 0 (Sum.elim Empty.elim z)) =
      fun i => aeval z ((v i).elim 0 (Sum.elim Empty.elim X : Empty ⊕ V π → MvPolynomial (V π) ℤ)) := by
    intro z
    funext i
    cases v i with
    | none => simp
    | some s =>
      cases s with
      | inl k => exact k.elim
      | inr k => simp
  refine (key y').2 (tower_monotone_upper.shadow E _ _ (fun p => ?_) ((key y).1 hy))
  rw [hf y, hf y', ← aeval_bind₁, ← aeval_bind₁]
  exact hs _

abbrev restrict_graph_to_predicate {Γ : reduction_problem_data} (R : ∀ π, Γ.X π → Prop) : reduction_problem_data :=
  Γ.ext (fun π x => ULift.{1} (PLift (R π x))) (fun _ => Empty) (fun _ _ _ _ => True)
    fun _ _ _ => ⟨fun e => e.elim, trivial⟩

theorem exists_witness_on_restricted_graph (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {R : ∀ π, Γ.X π → Prop} (hR : norm_decomposition Γ R)
    {S : ∀ π x, R π x → Prop} (h : norm_decomposition (restrict_graph_to_predicate R) fun π x => S π x.1 x.2.down.down) :
    norm_decomposition Γ fun π x => ∃ h, S π x h :=
  (compose_extension_properties hG L (R := fun π x a => S π x a.down.down) ((hR.pull (.incl_extended Γ _)).congr fun _ _ =>
      ⟨fun ⟨a, _⟩ => a.down.down, fun h => ⟨⟨⟨h⟩⟩, trivial⟩⟩) h).congr fun _ _ =>
    ⟨fun ⟨h, hs⟩ => ⟨⟨⟨h⟩⟩, hs⟩, fun ⟨a, hs⟩ => ⟨a.down.down, hs⟩⟩

theorem choice_pullback_existential (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {R : ∀ π, Γ.X π → Prop} {S : ∀ π x, R π x → Prop}
    (hR : norm_decomposition Γ R) (h : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)),
      norm_decomposition Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) : norm_decomposition Γ fun π x => ∃ h, S π x h :=
  exists_witness_on_restricted_graph hG L hR (h _ (.incl_extended_general _ _ _ _ _) fun _ x => x.2.down.down)

theorem choice_pullback_conjunction (hG : admissible_growth G) (L : computable_complexity_class G) {Γ : reduction_problem_data} {R S : ∀ π, Γ.X π → Prop} (hR : norm_decomposition Γ R)
    (h : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ), (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) →
      norm_decomposition Γ' fun π x => S (ρ.par π) (ρ.pt x)) : norm_decomposition Γ fun π x => R π x ∧ S π x :=
  (exists_witness_on_restricted_graph hG L (S := fun π x _ => S π x) hR (h _ (.incl_extended_general _ _ _ _ _) fun _ x => x.2.down.down)).congr
    fun _ _ => ⟨fun ⟨h, hs⟩ => ⟨h, hs⟩, fun ⟨h, hs⟩ => ⟨h, hs⟩⟩

end bounded_height_framework.algebraic_independence_bounding.definable_forcing_extension
