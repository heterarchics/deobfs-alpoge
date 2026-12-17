module

public import Proofs.permutation_coding_involution

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J ι α : Type}

lemma uniform_A_to_cardK_A {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, depends_on_finitely_many_coords A (φ k)) :
    depends_on_finitely_many_coords (card K * A) fun x k => φ k x := by
  unfold depends_on_finitely_many_coords at h ⊢
  choose s hs h using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans ((sum_le_sum fun k _ => hs k).trans (by simp)),
    fun x y e => funext fun k => h k x y fun i hi => e i (mem_biUnion.2 ⟨k, mem_univ _, hi⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def no_bad_pair_up_to_r : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => no_bad_pair_up_to_r r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ no_bad_pair_up_to_r r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ no_bad_pair_up_to_r r ((g r)⁻¹ j))
lemma monotone_down {r r' j} (h : r ≤ r') : no_bad_pair_up_to_r g ty r' j → no_bad_pair_up_to_r g ty r j := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun k => ih k.1
lemma uniform_pair_ty {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, depends_on_finitely_many_coords 2 (ty · j)) (r j) :
    depends_on_finitely_many_coords (2 * 6 ^ r) fun x => (ty x j, no_bad_pair_up_to_r g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact ((h j).iterate_reduction (depends_on_finitely_many_coords.const (A := 0) True) fun a b => (a, b)).mono (by simp)
  | succ r ih =>
    exact ((ih j).iterate_reduction ((ih (g r j)).iterate_reduction (ih ((g r)⁻¹ j)) Prod.mk) fun a b =>
      (a.1, a.2 ∧ ¬(a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬(a.1 true ∧ b.2.1 false ∧ b.2.2))).mono
      (by rw [pow_succ]; omega)
variable (D : ℕ)
def cyclic_permutation (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def good_element_def_masking_complexity_framework (y : J) (r : Fin (D + 1)) : Prop := ty ((cyclic_permutation g D r)⁻¹ y) false ∧ no_bad_pair_up_to_r g ty r ((cyclic_permutation g D r)⁻¹ y) ∧
    no_bad_pair_up_to_r g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma good_implies_not_higher {y r r'} (h : good_element_def_masking_complexity_framework g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ no_bad_pair_up_to_r g ty r' y ∧ ¬ no_bad_pair_up_to_r g ty r' ((cyclic_permutation g D r)⁻¹ y) := by
  have hr : r.1 ≠ D := by omega
  have e : cyclic_permutation g D r = g r := if_neg hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1 h2 ⊢
  exact ⟨fun k => (monotone_down g ty (r := r.1 + 1) l k).2.2 ⟨h4 hr, h1, h2⟩,
    fun k => (monotone_down g ty (r := r.1 + 1) l k).2.1 ⟨h1, by simpa using h4 hr, by simpa using h3⟩⟩
lemma unique_rank_from_index {y y' r r'} (h : good_element_def_masking_complexity_framework g ty D y r) (h' : good_element_def_masking_complexity_framework g ty D y' r')
    (e : y = y' ∨ (cyclic_permutation g D r)⁻¹ y = (cyclic_permutation g D r')⁻¹ y') : r = r' := by
  rcases lt_trichotomy r.1 r'.1 with l | l | l
  · have k := good_implies_not_higher h l (Nat.le_of_lt_succ r'.2)
    rcases e with rfl | e
    exacts [(k.1 h'.2.2.1).elim, (k.2 (e ▸ h'.2.1)).elim]
  · exact Fin.ext l
  · have k := good_implies_not_higher h' l (Nat.le_of_lt_succ r.2)
    rcases e with rfl | e
    exacts [(k.1 h.2.2.1).elim, (k.2 (e ▸ h.2.1)).elim]
lemma exists_witness_for_nonmembership {j r} (l : r ≤ D) (h : ¬ no_bad_pair_up_to_r g ty r j) :
    ∃ s, ty j false ∧ good_element_def_masking_complexity_framework g ty D (cyclic_permutation g D s j) s ∨ ty j true ∧ good_element_def_masking_complexity_framework g ty D j s := by
  induction r with
  | zero => exact (h trivial).elim
  | succ r ih =>
    by_cases k : no_bad_pair_up_to_r g ty r j
    · have hs : r < D + 1 := by omega
      have e : cyclic_permutation g D ⟨r, hs⟩ = g r := if_neg (show r ≠ D by omega)
      rcases not_and_or.1 (not_and.1 h k) with a | a <;> replace a := not_not.1 a
      · refine ⟨⟨r, hs⟩, .inl ⟨a.1, ?_⟩⟩
        unfold good_element_def_masking_complexity_framework; rw [e, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact ⟨a.1, k, a.2.2, fun _ => a.2.1⟩
      · refine ⟨⟨r, hs⟩, .inr ⟨a.1, ?_⟩⟩
        unfold good_element_def_masking_complexity_framework; rw [e]
        exact ⟨a.2.1, a.2.2, k, fun _ => a.1⟩
    · exact ih (by omega) k
end
def ite_choice {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose
    else 0

variable [Fintype J] {coproduct_type : Type} [Fintype coproduct_type] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : coproduct_type ↪
    Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ coproduct_type) → F)

def base_type_assignment (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def house_norm (y : J) : Prop := ∃ s, good_element_def_masking_complexity_framework g (base_type_assignment c) D y s
def inverse_transition_map (y : J) : J := if h : house_norm g D c y then (cyclic_permutation g D h.choose)⁻¹ y else y
def finsupp_char_to_coeff (b : Bool) (y : J) : Prop := cond b (good_element_def_masking_complexity_framework g (base_type_assignment c) D y (.last D)) (base_type_assignment c y true ∧ ¬ ∃ s, good_element_def_masking_complexity_framework g
    (base_type_assignment c) D y s)
def perm_from_sum_elim (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def component_map (v : J → F) (b : Bool) (y : J) : F :=
  cond b (of_submodule (base_type_assignment c y true) * v y) (ite_choice (good_element_def_masking_complexity_framework g (base_type_assignment c) D y) fun s => v ((cyclic_permutation g D s)⁻¹ y))
def indexed_function_builder (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (of_submodule (base_type_assignment c y true ∨ finsupp_char_to_coeff g D c true y)) fun i => Fin.cases (motive := fun _ => F) (of_submodule (finsupp_char_to_coeff g
      D c i.1 y))
    (fun j => if finsupp_char_to_coeff g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else component_map g D c (perm_from_sum_elim e₄ c · j)
        i.1 y) i.2
def fin_n_vector (n : ℕ) (b : Bool) (y : J) : Fin n → F := inv_fun_decode n (rank_in_subset (finsupp_char_to_coeff g D c b) y)

variable {g D c}
lemma false_implies_not_true_masking_complexity_framework_3 {y} (a : base_type_assignment c y false) : ¬ base_type_assignment c y true :=
    fun b => Bool.false_ne_true (a.2.1 (b.2.2 rfl))
lemma canonical_index_is_false {y} (h : house_norm g D c y) : base_type_assignment c (inverse_transition_map g D c y) false := by
  unfold inverse_transition_map; rw [dif_pos h]; exact h.choose_spec.1
private lemma rank_membership_decomposition {y s} (k : good_element_def_masking_complexity_framework g (base_type_assignment c) D y s) : house_norm g D c y ∧ inverse_transition_map g D c y = (cyclic_permutation g D s)⁻¹ y := by
  have a : house_norm g D c y := ⟨s, k⟩
  refine ⟨a, ?_⟩
  unfold inverse_transition_map; rw [dif_pos a, unique_rank_from_index a.choose_spec k (.inl rfl)]
lemma canonical_index_injective {y z} (h : house_norm g D c y) (h' : house_norm g D c z) (e : inverse_transition_map g D c y = inverse_transition_map g D c z) : y = z := by
  rw [(rank_membership_decomposition h.choose_spec).2, (rank_membership_decomposition h'.choose_spec).2] at e
  have s := unique_rank_from_index h.choose_spec h'.choose_spec (.inr e)
  rw [s] at e
  exact Equiv.injective _ e
lemma false_element_has_preimage_masking_complexity_framework_3 {x} (h : base_type_assignment c x false) : ∃ y, house_norm g D c y ∧ inverse_transition_map g D c y = x := by
  by_cases k : no_bad_pair_up_to_r g (base_type_assignment c) D x
  · have hx : good_element_def_masking_complexity_framework g (base_type_assignment c) D x (.last D) :=
      ⟨by simpa [cyclic_permutation] using h, by simpa [cyclic_permutation] using k, k, fun e => (e rfl).elim⟩
    exact ⟨x, (rank_membership_decomposition hx).1, (rank_membership_decomposition hx).2.trans (by simp [cyclic_permutation])⟩
  · obtain ⟨s, ⟨-, t⟩ | ⟨t, -⟩⟩ := exists_witness_for_nonmembership le_rfl k
    · exact ⟨_, (rank_membership_decomposition t).1, (rank_membership_decomposition t).2.trans (by simp)⟩
    · exact (false_implies_not_true_masking_complexity_framework_3 h t).elim
lemma false_branch_evaluation (v : J → F) (y) : component_map g D c v false y = if house_norm g D c y then v (inverse_transition_map g D c y) else 0 :=
    by
  by_cases k : ∃ s, good_element_def_masking_complexity_framework g (base_type_assignment c) D y s <;> simp [component_map, ite_choice, inverse_transition_map, house_norm, k]
lemma true_branch_evaluation (v : J → F) (y) : component_map g D c v true y = if base_type_assignment c y true then v y else 0 := by
  by_cases k : base_type_assignment c y true <;> simp [component_map, of_submodule, k]
lemma true_boundary_iff (y) : finsupp_char_to_coeff g D c true y ↔ house_norm g D c y ∧ ¬ base_type_assignment c y true :=
    ⟨fun k => ⟨⟨.last D, k⟩, false_implies_not_true_masking_complexity_framework_3 (by simpa [cyclic_permutation] using (k : good_element_def_masking_complexity_framework g (base_type_assignment c) D y (.last D)).1)⟩, fun
    ⟨⟨s, k⟩, t⟩ => by
  obtain rfl : s = .last D := Fin.ext (Classical.byContradiction fun e => t (k.2.2.2 e))
  exact k⟩
lemma false_boundary_iff (y) : finsupp_char_to_coeff g D c false y ↔ base_type_assignment c y true ∧ ¬ house_norm g D c y := Iff.rfl
lemma none_index_evaluation (ν : Bool → J → Fin n → F) (y) : indexed_function_builder g D e₄ e₅ c ν y none = 1 ↔ base_type_assignment c y true ∨ house_norm g D c
    y := by
  rw [show indexed_function_builder g D e₄ e₅ c ν y none = of_submodule (base_type_assignment c y true ∨ finsupp_char_to_coeff g D c true y) from rfl, indicator_prop_eq_one_iff,
    true_boundary_iff]
  tauto

structure involution_pairing_structure (c : J × (Bool ⊕ coproduct_type) → F) (μ : J → J) : Prop where
  swap_pair : ∀ y, c (y, .inl true) = 1 → compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma exists_mu_for_c (h : mf_truncation fun j k => c (j, k)) : ∃ μ, involution_pairing_structure c μ := by
  unfold mf_truncation at h
  choose! μ h using h
  exact ⟨μ, fun y k => (h y k).1, fun y k => (h y k).2.1, fun y k => (h y k).2.2⟩

namespace involution_pairing_structure
variable {μ : J → J} (h : involution_pairing_structure c μ)
include h
lemma relation_mu_y_maps_to_not_b {y b} (a : base_type_assignment c y b) : base_type_assignment c (μ y) !b := by
  have r := h.role y a.1
  refine ⟨(h.swap_pair y a.1).2.1, ?_⟩
  have a2 := a.2
  generalize c (y, .inl false) = u at r a2
  generalize c (μ y, .inl false) = w at r ⊢
  revert u w
  cases b <;> decide
lemma relation_agreement_iff_mu {y b} (z) (a : base_type_assignment c y b) (a' : base_type_assignment c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔
    z = μ y := ⟨fun e => (h.uniq y a.1 z ⟨a.1, a'.1, e⟩).resolve_left fun k => by
    subst k; have := a.2.symm.trans a'.2; cases b <;> simp at this,
  fun k => k ▸ (h.swap_pair y a.1).2.2⟩
lemma renaming_inv {y b} (a : base_type_assignment c y b) : μ (μ y) = y :=
    ((h.relation_agreement_iff_mu y (h.relation_mu_y_maps_to_not_b a) (by simpa using a)).1 fun i => ((h.swap_pair y a.1).2.2 i).symm).symm
lemma card_D_le_S (b) : #{y | base_type_assignment c y b} ≤ #{y | base_type_assignment c y !b} :=
    card_le_card_of_injOn μ (fun y k => by simp at k ⊢; exact h.relation_mu_y_maps_to_not_b k)
  fun y k z k' e => by simp at k k'; rw [← h.renaming_inv k, e, h.renaming_inv k']
lemma card_true_eq_card_false : #{y | finsupp_char_to_coeff g D c true y} = #{y | finsupp_char_to_coeff g D c false y} := by
  have e1 : #{y | house_norm g D c y} = #{y | base_type_assignment c y false} :=
    card_bij (fun y _ => inverse_transition_map g D c y)
      (fun y k => by simp only [mem_filter, mem_univ, true_and] at k ⊢; exact canonical_index_is_false k)
      (fun y k z k' e => canonical_index_injective (by simpa using k) (by simpa using k') e)
      (fun x k => by obtain ⟨y, a, e⟩ := false_element_has_preimage_masking_complexity_framework_3 (by simpa using k); exact ⟨y, by simpa using a,
          e⟩)
  have e2 := h.card_D_le_S false
  have eval_rename_sum_inr_eq_aeval_map := h.card_D_le_S true
  have a1 := card_filter_add_card_filter_not (s := ({y | house_norm g D c y} : Finset J)) (base_type_assignment c · true)
  have a2 := card_filter_add_card_filter_not (s := ({y | base_type_assignment c y true} : Finset J)) (house_norm g D c)
  have a3 : #{y | base_type_assignment c y true ∧ house_norm g D c y} = #{y | house_norm g D c y ∧ base_type_assignment c y true} := by
    simp only [and_comm]
  simp only [filter_filter, Bool.not_false, Bool.not_true] at a1 a2 e2 eval_rename_sum_inr_eq_aeval_map
  simp only [true_boundary_iff, false_boundary_iff]
  omega
lemma q_times_card_true_le_card_J {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r
    a ∈ B) :
    Q * #{y | finsupp_char_to_coeff g D c true y} ≤ card J := by
  by_contra! k
  have k' : card J < Q * #{y | finsupp_char_to_coeff g D c false y} := by rwa [← h.card_true_eq_card_false]
  obtain ⟨r, hr, a, ha, hb⟩ := hg _ _ k k'
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have ha' : good_element_def_masking_complexity_framework g (base_type_assignment c) D a (.last D) := ha
  have fa : no_bad_pair_up_to_r g (base_type_assignment c) D a := ha'.2.2.1
  have ta : base_type_assignment c a false := by simpa [cyclic_permutation] using ha'.1
  have fb : no_bad_pair_up_to_r g (base_type_assignment c) r (g r a) := by
    by_contra n
    obtain ⟨s, ⟨t, -⟩ | ⟨-, t⟩⟩ := exists_witness_for_nonmembership hr.le n
    · exact false_implies_not_true_masking_complexity_framework_3 t hb.1
    · exact hb.2 ⟨s, t⟩
  exact (monotone_down g (base_type_assignment c) (r := r + 1) hr fa).2.1 ⟨ta, hb.1, fb⟩
lemma weight_bound_true_fiber (ν : Bool → J → Fin n → F) :
    2 * wt (indexed_function_builder g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | finsupp_char_to_coeff g D c true y}
        := by
  have u : wt (indexed_function_builder g D e₄ e₅ c ν · none) ≤ #{y | base_type_assignment c y true} + #{y | finsupp_char_to_coeff g D c true y} := by
    unfold wt; simp only [none_index_evaluation]
    refine (card_le_card fun y k => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union, true_boundary_iff] at k ⊢; tauto
  have d : #{y | base_type_assignment c y true} + #{y | base_type_assignment c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => false_implies_not_true_masking_complexity_framework_3 b a)]
    unfold wt
    refine card_le_card fun y k => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at k ⊢
    rcases k with k | k <;> exact k.1
  have := h.card_D_le_S true
  simp only [Bool.not_true] at this
  omega

def pairing_condition_pairing_involution_cardinality (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ coproduct_type) → F) (μ : J → J) (y z : J) : Prop :=
  house_norm g D c y ∧ z = μ (inverse_transition_map g D c y) ∨ ¬ house_norm g D c y ∧ ¬ base_type_assignment c z true ∧ rank_in_subset (finsupp_char_to_coeff g D c false) y = rank_in_subset (finsupp_char_to_coeff
      g D c true) z
lemma fiber_agreement_iff_pairing (hk : card J < 2 ^ n) {y z} (a : base_type_assignment c y true ∨ house_norm g D c y) (b : base_type_assignment c z true ∨ house_norm g D c
    z) :
    (∀ i, indexed_function_builder g D e₄ e₅ c (fin_n_vector g D c n) y (some (false, i)) = indexed_function_builder g D e₄ e₅ c (fin_n_vector g D c n) z (some
        (true, i))) ↔
      pairing_condition_pairing_involution_cardinality g D c μ y z := by
  have r2 : ∀ b' x, finsupp_char_to_coeff g D c b' x → rank_in_subset (finsupp_char_to_coeff g D c b') x < 2 ^ n := fun b' x k =>
    (enumeration_index_lt_card k).trans_le ((card_le_univ _).trans hk.le)
  rw [Fin.forall_fin_succ]
  simp only [indexed_function_builder, Option.elim, Fin.cases_zero, Fin.cases_succ, eq_ite_iff_eq_one_iff, indicator_prop_eq_one_iff, false_branch_evaluation,
      true_branch_evaluation, perm_from_sum_elim]
  by_cases hy : house_norm g D c y <;> by_cases hz : base_type_assignment c z true
  · have n1 : ¬ finsupp_char_to_coeff g D c false y := fun k => k.2 hy
    have composite_ceil : ¬ finsupp_char_to_coeff g D c true z := fun k => ((true_boundary_iff z).1 k).2 hz
    simpa [n1, composite_ceil, hy, hz, extend_injective_iff_circuit_complexity_encoding_3, pairing_condition_pairing_involution_cardinality] using h.relation_agreement_iff_mu z (canonical_index_is_false hy) hz
  · have n1 : ¬ finsupp_char_to_coeff g D c false y := fun k => k.2 hy
    have hz' : finsupp_char_to_coeff g D c true z := (true_boundary_iff z).2 ⟨b.resolve_left hz, hz⟩
    refine iff_of_false (fun k => n1 (k.1.2 hz')) ?_
    rintro (⟨-, rfl⟩ | ⟨k, -⟩)
    exacts [hz (h.relation_mu_y_maps_to_not_b (canonical_index_is_false hy)), k hy]
  · have hy1 : finsupp_char_to_coeff g D c false y := ⟨a.resolve_right hy, hy⟩
    have composite_ceil : ¬ finsupp_char_to_coeff g D c true z := fun k => ((true_boundary_iff z).1 k).2 hz
    refine iff_of_false (fun k => composite_ceil (k.1.1 hy1)) ?_
    rintro (⟨k, -⟩ | ⟨-, k, -⟩)
    exacts [hy k, k hz]
  · have hy1 : finsupp_char_to_coeff g D c false y := ⟨a.resolve_right hy, hy⟩
    have hz' : finsupp_char_to_coeff g D c true z := (true_boundary_iff z).2 ⟨b.resolve_left hz, hz⟩
    simp only [hy1, hz', ↓reduceIte, iff_true, true_and, extend_injective_iff_circuit_complexity_encoding_3, pairing_condition_pairing_involution_cardinality, hy, hz, false_and, false_or,
      not_false_eq_true]
    constructor
    · intro e
      have e' := congrArg fin_function_fin_equiv_combinatorics (funext e : fin_n_vector g D c n false y = fin_n_vector g D c n true z)
      simpa only [fin_n_vector, binary_inverse_left (r2 _ _ hy1), binary_inverse_left (r2 _ _ hz')] using e'
    · intro e i; simp only [fin_n_vector, e]

theorem equiv_index (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, permutation_encoding_structure (indexed_function_builder g D e₄ e₅ c (fin_n_vector g D c n)) π ∧ ∀
    v : J → F,
    (∀ a b, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, component_map g D c v false y = component_map g D c v true
        (π y) := by
  have tm : ∀ {x}, base_type_assignment c x false → base_type_assignment c (μ x) true := fun k => h.relation_mu_y_maps_to_not_b k
  have ex : ∀ y, ∃ z, ((base_type_assignment c y true ∨ house_norm g D c y) →
      pairing_condition_pairing_involution_cardinality g D c μ y z ∧ (base_type_assignment c z true ∨ house_norm g D c z)) ∧ (¬(base_type_assignment c y true ∨ house_norm g D c y) → z = y) := by
    intro y
    by_cases a : base_type_assignment c y true ∨ house_norm g D c y
    · by_cases hy : house_norm g D c y
      · exact ⟨_, fun _ => ⟨.inl ⟨hy, rfl⟩, .inl (tm (canonical_index_is_false hy))⟩, fun k => (k a).elim⟩
      have k : finsupp_char_to_coeff g D c false y := ⟨a.resolve_right hy, hy⟩
      obtain ⟨z, hz, e⟩ := index_surjective_below_card ((enumeration_index_lt_card k).trans_eq h.card_true_eq_card_false.symm)
      exact ⟨z, fun _ => ⟨.inr ⟨hy, ((true_boundary_iff z).1 hz).2, e.symm⟩, .inr ((true_boundary_iff z).1 hz).1⟩,
        fun k => (k a).elim⟩
    · exact ⟨y, fun k => (a k).elim, fun _ => rfl⟩
  choose f fa box_projection_property using ex
  have paired_weight_bracket_h_e_op_o : ∀ {y}, house_norm g D c y → f y = μ (inverse_transition_map g D c y) := fun hy =>
    ((fa _ (.inr hy)).1.resolve_right fun k => k.1 hy).2
  have nu : ∀ y z z', (base_type_assignment c z true ∨ house_norm g D c z) → (base_type_assignment c z' true ∨ house_norm g D c z') →
      pairing_condition_pairing_involution_cardinality g D c μ y z → pairing_condition_pairing_involution_cardinality g D c μ y z' → z = z' := by
    rintro y z z' b b' (⟨hy, rfl⟩ | ⟨hy, hz, e⟩) (⟨hy', rfl⟩ | ⟨hy', hz', e'⟩)
    exacts [rfl, (hy' hy).elim, (hy hy').elim, enumeration_index_injective ((true_boundary_iff z).2 ⟨b.resolve_left hz, hz⟩)
      ((true_boundary_iff z').2 ⟨b'.resolve_left hz', hz'⟩) (e.symm.trans e')]
  have proper_subgroup_existence : Function.Injective f := by
    intro y y' e
    by_cases a : base_type_assignment c y true ∨ house_norm g D c y <;> by_cases a' : base_type_assignment c y' true ∨ house_norm g D c y'
    · obtain ⟨n1, -⟩ := fa y a
      obtain ⟨composite_ceil, -⟩ := fa y' a'
      rw [e] at n1
      rcases n1 with ⟨hy, e1⟩ | ⟨hy, hz, e1⟩ <;> rcases composite_ceil with ⟨hy', e2⟩ | ⟨hy', hz', e2⟩
      · apply canonical_index_injective hy hy'
        rw [← h.renaming_inv (canonical_index_is_false hy), ← e1, e2, h.renaming_inv (canonical_index_is_false hy')]
      · exact (hz' (e1 ▸ tm (canonical_index_is_false hy))).elim
      · exact (hz (e2 ▸ tm (canonical_index_is_false hy'))).elim
      · exact enumeration_index_injective (⟨a.resolve_right hy, hy⟩ : finsupp_char_to_coeff g D c false y)
          (⟨a'.resolve_right hy', hy'⟩ : finsupp_char_to_coeff g D c false y') (e1.trans e2.symm)
    · exact (a' (e.trans (box_projection_property y' a') ▸ (fa y a).2)).elim
    · exact (a (e.symm.trans (box_projection_property y a) ▸ (fa y' a').2)).elim
    · exact (box_projection_property y a).symm.trans (e.trans (box_projection_property y' a'))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 proper_subgroup_existence),
    ⟨fun y k => box_projection_property y (mt (none_index_evaluation e₄ e₅ _ y).2 k), fun y z a b => ?_⟩, fun v => ?_⟩
  · have a' := (none_index_evaluation e₄ e₅ _ y).1 a
    have b' := (none_index_evaluation e₄ e₅ _ z).1 b
    rw [h.fiber_agreement_iff_pairing e₄ e₅ hk a' b']
    exact ⟨fun k => nu y z (f y) b' (fa y a').2 k (fa y a').1, fun e => by rw [e]; exact (fa y
        a').1⟩
  simp only [false_branch_evaluation, true_branch_evaluation, Equiv.ofBijective_apply]
  constructor
  · intro boolean_component_weight y
    by_cases hy : house_norm g D c y
    · rw [if_pos hy, paired_weight_bracket_h_e_op_o hy, if_pos (tm (canonical_index_is_false hy))]; exact boolean_component_weight _ _ (h.swap_pair _ (canonical_index_is_false hy).1)
    · rw [if_neg hy, if_neg]
      by_cases a : base_type_assignment c y true ∨ house_norm g D c y
      · exact ((fa y a).1.resolve_left fun k => hy k.1).2.1
      · rw [box_projection_property y a]; exact fun k => a (.inl k)
  · intro boolean_component_weight
    have key : ∀ x, base_type_assignment c x false → v x = v (μ x) := fun x k => by
      obtain ⟨y, hy, rfl⟩ := false_element_has_preimage_masking_complexity_framework_3 (g := g) (D := D) k
      have := boolean_component_weight y
      rwa [if_pos hy, paired_weight_bracket_h_e_op_o hy, if_pos (tm (canonical_index_is_false hy))] at this
    intro a b m
    rcases h.uniq a m.1 b m with rfl | rfl
    · rfl
    · by_cases r : c (a, .inl false) = 1
      · have t : base_type_assignment c a true := ⟨m.1, iff_of_true r rfl⟩
        rw [key _ (h.relation_mu_y_maps_to_not_b t), h.renaming_inv t]
      · exact key a ⟨m.1, iff_of_false r (by simp)⟩
end involution_pairing_structure

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
