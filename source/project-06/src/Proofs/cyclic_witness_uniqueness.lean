module

public import Proofs.permutation_coding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J ι α : Type}

lemma bounded_sum_over_fintype {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, depends_on_finitely_many_coords A (φ k)) :
    depends_on_finitely_many_coords (card K * A) fun x k => φ k x := by
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def step_update : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => step_update r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ step_update r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ step_update r ((g r)⁻¹ j))
lemma no_bad_pair_monotone {r r' j} (h : r ≤ r') : step_update g ty r' j → step_update g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
lemma bounded_pair_type_and_orbit {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, depends_on_finitely_many_coords 2 (ty · j)) (r j) :
    depends_on_finitely_many_coords (2 * 6 ^ r) fun x => (ty x j, step_update g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).pair_satisfies (depends_on_finitely_many_coords.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).pair_satisfies ((i (g r j)).pair_satisfies (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D : ℕ)
def map_scalar_mult (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def witness_condition_masking_complexity_framework (y : J) (r : Fin (D + 1)) : Prop := ty ((map_scalar_mult g D r)⁻¹ y) false ∧ step_update g ty r ((map_scalar_mult g D r)⁻¹ y) ∧ step_update g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma witness_excludes_higher_levels {y r r'} (h : witness_condition_masking_complexity_framework g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ step_update g ty r' y ∧ ¬ step_update g ty r' ((map_scalar_mult g D r)⁻¹ y) := by
  have n : r.1 ≠ D := by omega
  simp only [witness_condition_masking_complexity_framework, map_scalar_mult, n, ite_false] at h ⊢
  exact ⟨fun f => (no_bad_pair_monotone _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (no_bad_pair_monotone _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
lemma witness_level_uniqueness {y y' r r'} (h : witness_condition_masking_complexity_framework g ty D y r) (h' : witness_condition_masking_complexity_framework g ty D y' r')
    (e : y = y' ∨ (map_scalar_mult g D r)⁻¹ y = (map_scalar_mult g D r')⁻¹ y') : r = r' := by
  have := witness_excludes_higher_levels h (r' := r') (l' := r'.is_le); have := witness_excludes_higher_levels h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
lemma non_witness_implies_witness_exists {j r} (l : r ≤ D) (h : ¬ step_update g ty r j) :
    ∃ s, ty j false ∧ witness_condition_masking_complexity_framework g ty D (map_scalar_mult g D s j) s ∨ ty j true ∧ witness_condition_masking_complexity_framework g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q : step_update g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [witness_condition_masking_complexity_framework, map_scalar_mult, (Nat.lt_of_succ_le l).ne, q, step_update] at h ⊢; grind⟩
    · exact i (by omega) q
end
def if_then_pick {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose else 0

variable [Fintype J] {coproduct_type : Type} [Fintype coproduct_type] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : coproduct_type ↪ Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ coproduct_type) → F)

def base_type_assignment (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def has_transition (y : J) : Prop := ∃ s, witness_condition_masking_complexity_framework g (base_type_assignment c) D y s
def inverse_transition_map (y : J) : J := if h : has_transition g D c y then (map_scalar_mult g D h.choose)⁻¹ y else y
def state_predicate (b : Bool) (y : J) : Prop := cond b (witness_condition_masking_complexity_framework g (base_type_assignment c) D y (.last D)) (base_type_assignment c y true ∧ ¬ ∃ s, witness_condition_masking_complexity_framework g (base_type_assignment c) D y s)
def perm_from_sum_elim (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def safe_pair_index (v : J → F) (b : Bool) (y : J) : F :=
  cond b (is_unit_of_is_unit_submodule (base_type_assignment c y true) * v y) (if_then_pick (witness_condition_masking_complexity_framework g (base_type_assignment c) D y) fun s => v ((map_scalar_mult g D s)⁻¹ y))
def case_analysis_map (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (is_unit_of_is_unit_submodule (base_type_assignment c y true ∨ state_predicate g D c true y)) fun i => Fin.cases (motive := fun _ => F) (is_unit_of_is_unit_submodule (state_predicate g D c i.1 y))
    (fun j => if state_predicate g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else safe_pair_index g D c (perm_from_sum_elim e₄ c · j) i.1 y) i.2
def fin_n_vector (n : ℕ) (b : Bool) (y : J) : Fin n → F := inv_fun_decode n (rank_in_subset (state_predicate g D c b) y)

variable {g D c}
lemma false_implies_not_true_masking_complexity_framework_2 {y} (a : base_type_assignment c y false) : ¬ base_type_assignment c y true := fun b => by simpa using a.2.symm.trans b.2
lemma inverse_map_yields_false {y} (h : has_transition g D c y) : base_type_assignment c (inverse_transition_map g D c y) false := by
  simp only [inverse_transition_map, dif_pos h]; exact h.choose_spec.1
lemma inverse_map_injective {y z} (h : has_transition g D c y) (h' : has_transition g D c z) (e : inverse_transition_map g D c y = inverse_transition_map g D c z) : y = z := by
  simp only [inverse_transition_map, dif_pos h, dif_pos h'] at e
  rw [witness_level_uniqueness h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
lemma false_element_has_preimage_masking_complexity_framework_2 {x} (h : base_type_assignment c x false) : ∃ y, has_transition g D c y ∧ inverse_transition_map g D c y = x := by
  obtain ⟨s, k⟩ : ∃ s, witness_condition_masking_complexity_framework g (base_type_assignment c) D (map_scalar_mult g D s x) s := by
    by_cases f : step_update g (base_type_assignment c) D x
    · exact ⟨.last D, by simp [witness_condition_masking_complexity_framework, map_scalar_mult, h, f]⟩
    · exact (non_witness_implies_witness_exists le_rfl f).imp fun s k => (k.resolve_right fun k => false_implies_not_true_masking_complexity_framework_2 h k.1).2
  have k' : has_transition g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [inverse_transition_map, dif_pos k', witness_level_uniqueness k'.choose_spec k (.inl rfl)]; simp⟩
lemma recursive_step_false_simplified (v : J → F) (y) : safe_pair_index g D c v false y = if has_transition g D c y then v (inverse_transition_map g D c y) else 0 := by
  by_cases h : has_transition g D c y
  · rw [if_pos h, inverse_transition_map, dif_pos h]; exact dif_pos h
  · rw [if_neg h]; exact dif_neg h
lemma recursive_step_true_simplified (v : J → F) (y) : safe_pair_index g D c v true y = if base_type_assignment c y true then v y else 0 := by
  by_cases t : base_type_assignment c y true <;> simp [safe_pair_index, t]
lemma boundary_true_iff (y) : state_predicate g D c true y ↔ has_transition g D c y ∧ ¬ base_type_assignment c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, false_implies_not_true_masking_complexity_framework_2 (by simpa [map_scalar_mult] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl : s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
lemma boundary_false_iff (y) : state_predicate g D c false y ↔ base_type_assignment c y true ∧ ¬ has_transition g D c y := .rfl
lemma case_map_none_iff (ν : Bool → J → Fin n → F) (y) : case_analysis_map g D e₄ e₅ c ν y none = 1 ↔ base_type_assignment c y true ∨ has_transition g D c y :=
  bool_to_field_eq_one_iff_circuit_complexity_encoding_3.trans (by rw [boundary_true_iff]; tauto)

structure involution_pairing_structure (c : J × (Bool ⊕ coproduct_type) → F) (μ : J → J) : Prop where
  swap_pair : ∀ y, c (y, .inl true) = 1 → compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma exists_involution_pairing_masking_complexity_framework (h : mf_truncation fun j k => c (j, k)) : ∃ μ, involution_pairing_structure c μ := by
  choose! μ m1 double_poly_map implication_chain_3 using h
  exact ⟨μ, m1, double_poly_map, implication_chain_3⟩

namespace involution_pairing_structure
variable {μ : J → J} (h : involution_pairing_structure c μ)
include h
lemma pairing_preserves_relation {y b} (a : base_type_assignment c y b) : base_type_assignment c (μ y) !b := by
  have two : ∀ a b : F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.swap_pair y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
lemma transition_right_iff {y b} (z) (a : base_type_assignment c y b) (a' : base_type_assignment c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.swap_pair y a.1).2.2⟩
lemma analytic_family_inv {y b} (a : base_type_assignment c y b) : μ (μ y) = y :=
  ((h.transition_right_iff _ (h.pairing_preserves_relation a) (by simpa)).1 fun j => ((h.transition_right_iff _ a (h.pairing_preserves_relation a)).2 rfl j).symm).symm
lemma plus_two_bounded_by_l (b) : #{y | base_type_assignment c y b} ≤ #{y | base_type_assignment c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.pairing_preserves_relation (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.analytic_family_inv (y := y) (b := b) (by simpa using a), e, h.analytic_family_inv (b := b) (by simpa using a')]
lemma equal_cardinality_true_false : #{y | state_predicate g D c true y} = #{y | state_predicate g D c false y} := by
  have a : #{y | has_transition g D c y} = #{y | base_type_assignment c y false} := card_bij (fun y _ => inverse_transition_map g D c y)
    (by simpa using fun y => inverse_map_yields_false) (by simpa using fun y h z => inverse_map_injective h) (by simpa using fun y => false_element_has_preimage_masking_complexity_framework_2)
  have b := card_filter_add_card_filter_not (s := {y | has_transition g D c y}) (base_type_assignment c · true)
  have b' := card_filter_add_card_filter_not (s := {y | base_type_assignment c y true}) (has_transition g D c)
  have := h.plus_two_bounded_by_l true; have := h.plus_two_bounded_by_l false
  simp only [filter_filter, boundary_true_iff, boundary_false_iff, and_comm (a := has_transition g D c _) (b := base_type_assignment c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
lemma lower_bound_on_true_count {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | state_predicate g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.equal_cardinality_true_false ▸ H)
  have a : witness_condition_masking_complexity_framework .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [witness_condition_masking_complexity_framework, map_scalar_mult, Fin.val_last, ite_true] at a
  refine (no_bad_pair_monotone _ _ hi a.2.1).2.1 ⟨a.1, b.1, no_bad_pair_monotone _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := non_witness_implies_witness_exists le_rfl f
  exact f.elim (fun f => false_implies_not_true_masking_complexity_framework_2 f.1 b.1) fun f => b.2 ⟨s, f.2⟩
lemma weight_bound_with_pairing (ν : Bool → J → Fin n → F) :
    2 * wt (case_analysis_map g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | state_predicate g D c true y} := by
  have a : wt (case_analysis_map g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((bool_to_field_eq_one_iff_circuit_complexity_encoding_3.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | base_type_assignment c y true} {y | state_predicate g D c true y})
  have b : #{y | base_type_assignment c y true} + #{y | base_type_assignment c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => false_implies_not_true_masking_complexity_framework_2 b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.plus_two_bounded_by_l true
  simp only [Bool.not_true] at this
  omega

def pairing_relation_def (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ coproduct_type) → F) (μ : J → J) (y z : J) : Prop :=
  has_transition g D c y ∧ z = μ (inverse_transition_map g D c y) ∨ ¬ has_transition g D c y ∧ ¬ base_type_assignment c z true ∧ rank_in_subset (state_predicate g D c false) y = rank_in_subset (state_predicate g D c true) z
lemma pairing_relation_equivalence (hk : card J < 2 ^ n) {y z} (a : base_type_assignment c y true ∨ has_transition g D c y) (b : base_type_assignment c z true ∨ has_transition g D c z) :
    (∀ i, case_analysis_map g D e₄ e₅ c (fin_n_vector g D c n) y (some (false, i)) = case_analysis_map g D e₄ e₅ c (fin_n_vector g D c n) z (some (true, i))) ↔
      pairing_relation_def g D c μ y z := by
  have v : ∀ S j, fin_function_fin_equiv_combinatorics (inv_fun_decode n (rank_in_subset S j)) = rank_in_subset (J := J) S j := fun S j => encode_decode_roundtrip_combinatorics ((card_le_univ _).trans_lt hk)
  simp only [pairing_relation_def, case_analysis_map, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, recursive_step_false_simplified, recursive_step_true_simplified,
    boundary_true_iff, boundary_false_iff]
  have := fun k : has_transition g D c y => h.pairing_preserves_relation (inverse_map_yields_false k)
  have := fun k : has_transition g D c y => h.transition_right_iff z (inverse_map_yields_false k)
  by_cases p : has_transition g D c y <;> by_cases p' : base_type_assignment c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, perm_from_sum_elim, extend_injective_iff_circuit_complexity_encoding_2, fin_n_vector, ← funext_iff (β := fun _ : Fin n => F), ← encode_injective_combinatorics.eq_iff, v] <;> grind

theorem bounded_equiv (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, auxiliary_structure_hensel_lift_main_2 (case_analysis_map g D e₄ e₅ c (fin_n_vector g D c n)) π ∧ ∀ v : J → F,
    (∀ a b, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, safe_pair_index g D c v false y = safe_pair_index g D c v true (π y) := by
  choose! π p1 p2 using fun y (a : base_type_assignment c y true ∨ has_transition g D c y) =>
    show ∃ z, (base_type_assignment c z true ∨ has_transition g D c z) ∧ pairing_relation_def g D c μ y z from by
      by_cases p : has_transition g D c y
      · exact ⟨_, .inl (h.pairing_preserves_relation (inverse_map_yields_false p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := rank_surjective (S := state_predicate g D c true)
          ((rank_lt_card ((boundary_false_iff y).2 ⟨by tauto, p⟩)).trans_eq h.equal_cardinality_true_false.symm)
        exact ⟨z, .inr ((boundary_true_iff z).1 b).1, .inr ⟨p, ((boundary_true_iff z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k : has_transition g D c y) => h.pairing_preserves_relation (inverse_map_yields_false k)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := fun y (k : has_transition g D c y) => h.analytic_family_inv (inverse_map_yields_false k)
  obtain ⟨π', hπ⟩ : ∃ π' : Equiv.Perm J, ∀ y, π' y = if base_type_assignment c y true ∨ has_transition g D c y then π y else y :=
    ⟨.ofBijective (fun y => if base_type_assignment c y true ∨ has_transition g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := inverse_map_injective (g := g) (D := D) (c := c) (y := y) (z := z)
        have := boundary_false_iff (g := g) (D := D) (c := c) y; have := boundary_false_iff (g := g) (D := D) (c := c) z
        have := bound_on_bind_one_pow_lie_lattice_entry_bounds y; have := bound_on_bind_one_pow_lie_lattice_entry_bounds z; have := rank_injective_circuit_complexity_encoding (S := state_predicate g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold pairing_relation_def at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, if_neg (mt (case_map_none_iff e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [case_map_none_iff] at a b
    have := p1 y a; have := p2 y a; have := rank_injective_circuit_complexity_encoding (S := state_predicate g D c true) (i := z) (j := π y)
    have := boundary_true_iff (g := g) (D := D) (c := c) z; have := boundary_true_iff (g := g) (D := D) (c := c) (π y)
    rw [h.pairing_relation_equivalence e₄ e₅ hk a b, hπ, if_pos a]; unfold pairing_relation_def at *; grind
  simp only [recursive_step_false_simplified, recursive_step_true_simplified, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k : has_transition g D c y => H _ _ (h.swap_pair _ (inverse_map_yields_false k).1)
    unfold pairing_relation_def at *; grind
  have k : ∀ y, base_type_assignment c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := false_element_has_preimage_masking_complexity_framework_2 (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold pairing_relation_def at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b : c (y, .inl false) = 1
  · rw [k _ (h.pairing_preserves_relation (b := true) ⟨t.1, by simp [b]⟩), h.analytic_family_inv (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end involution_pairing_structure

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
