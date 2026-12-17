module

public import Proofs.permutation_coding_involution

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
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
def apply_group_element_at_index : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => apply_group_element_at_index r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ apply_group_element_at_index r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ apply_group_element_at_index r ((g r)⁻¹ j))
lemma monotone_down {r r' j} (h : r ≤ r') : apply_group_element_at_index g ty r' j → apply_group_element_at_index g ty r j := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun k => ih k.1
lemma uniform_pair_ty {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, depends_on_finitely_many_coords 2 (ty · j)) (r j) :
    depends_on_finitely_many_coords (2 * 6 ^ r) fun x => (ty x j, apply_group_element_at_index g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact ((h j).iterate_R_ge_two (depends_on_finitely_many_coords.const (A := 0) True) fun a b => (a, b)).mono (by simp)
  | succ r ih =>
    exact ((ih j).iterate_R_ge_two ((ih (g r j)).iterate_R_ge_two (ih ((g r)⁻¹ j)) Prod.mk) fun a b =>
      (a.1, a.2 ∧ ¬(a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬(a.1 true ∧ b.2.1 false ∧ b.2.2))).mono
      (by rw [pow_succ]; omega)
variable (D : ℕ)
def map_submodule_by_linear (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def dot_product_integral_bound (y : J) (r : Fin (D + 1)) : Prop := ty ((map_submodule_by_linear g D r)⁻¹ y) false ∧ apply_group_element_at_index g ty r ((map_submodule_by_linear g D r)⁻¹ y) ∧
    apply_group_element_at_index g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma good_implies_not_higher {y r r'} (h : dot_product_integral_bound g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ apply_group_element_at_index g ty r' y ∧ ¬ apply_group_element_at_index g ty r' ((map_submodule_by_linear g D r)⁻¹ y) := by
  have hr : r.1 ≠ D := by omega
  have e : map_submodule_by_linear g D r = g r := if_neg hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1 h2 ⊢
  exact ⟨fun k => (monotone_down g ty (r := r.1 + 1) l k).2.2 ⟨h4 hr, h1, h2⟩,
    fun k => (monotone_down g ty (r := r.1 + 1) l k).2.1 ⟨h1, by simpa using h4 hr, by simpa using h3⟩⟩
lemma unique_rank_from_index {y y' r r'} (h : dot_product_integral_bound g ty D y r) (h' : dot_product_integral_bound g ty D y' r')
    (e : y = y' ∨ (map_submodule_by_linear g D r)⁻¹ y = (map_submodule_by_linear g D r')⁻¹ y') : r = r' := by
  rcases lt_trichotomy r.1 r'.1 with l | l | l
  · have k := good_implies_not_higher h l (Nat.le_of_lt_succ r'.2)
    rcases e with rfl | e
    exacts [(k.1 h'.2.2.1).elim, (k.2 (e ▸ h'.2.1)).elim]
  · exact Fin.ext l
  · have k := good_implies_not_higher h' l (Nat.le_of_lt_succ r.2)
    rcases e with rfl | e
    exacts [(k.1 h.2.2.1).elim, (k.2 (e ▸ h.2.1)).elim]
lemma exists_witness_for_nonmembership {j r} (l : r ≤ D) (h : ¬ apply_group_element_at_index g ty r j) :
    ∃ s, ty j false ∧ dot_product_integral_bound g ty D (map_submodule_by_linear g D s j) s ∨ ty j true ∧ dot_product_integral_bound g ty D j s := by
  induction r with
  | zero => exact (h trivial).elim
  | succ r ih =>
    by_cases k : apply_group_element_at_index g ty r j
    · have hs : r < D + 1 := by omega
      have e : map_submodule_by_linear g D ⟨r, hs⟩ = g r := if_neg (show r ≠ D by omega)
      rcases not_and_or.1 (not_and.1 h k) with a | a <;> replace a := not_not.1 a
      · refine ⟨⟨r, hs⟩, .inl ⟨a.1, ?_⟩⟩
        unfold dot_product_integral_bound; rw [e, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact ⟨a.1, k, a.2.2, fun _ => a.2.1⟩
      · refine ⟨⟨r, hs⟩, .inr ⟨a.1, ?_⟩⟩
        unfold dot_product_integral_bound; rw [e]
        exact ⟨a.2.1, a.2.2, k, fun _ => a.1⟩
    · exact ih (by omega) k
end
def ite_choice {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose
    else 0

variable [Fintype J] {hensel_lift_structure : Type} [Fintype hensel_lift_structure] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : hensel_lift_structure ↪
    Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ hensel_lift_structure) → F)

def transfer_relation_c (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def has_transition (y : J) : Prop := ∃ s, dot_product_integral_bound g (transfer_relation_c c) D y s
def inverse_transition_map (y : J) : J := if h : has_transition g D c y then (map_submodule_by_linear g D h.choose)⁻¹ y else y
def F_S_inverse (b : Bool) (y : J) : Prop := cond b (dot_product_integral_bound g (transfer_relation_c c) D y (.last D)) (transfer_relation_c c y true ∧ ¬ ∃ s, dot_product_integral_bound g
    (transfer_relation_c c) D y s)
def perm_from_sum_elim (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def closure_implies_universe_membership (v : J → F) (b : Bool) (y : J) : F :=
  cond b (lift_equiv (transfer_relation_c c y true) * v y) (ite_choice (dot_product_integral_bound g (transfer_relation_c c) D y) fun s => v ((map_submodule_by_linear g D s)⁻¹ y))
def unit_conjugate (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (lift_equiv (transfer_relation_c c y true ∨ F_S_inverse g D c true y)) fun i => Fin.cases (motive := fun _ => F) (lift_equiv (F_S_inverse g
      D c i.1 y))
    (fun j => if F_S_inverse g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else closure_implies_universe_membership g D c (perm_from_sum_elim e₄ c · j)
        i.1 y) i.2
def fin_n_vector (n : ℕ) (b : Bool) (y : J) : Fin n → F := inv_fun_decode n (rank_in_subset (F_S_inverse g D c b) y)

variable {g D c}
lemma false_implies_not_true_masking_complexity_framework_3 {y} (a : transfer_relation_c c y false) : ¬ transfer_relation_c c y true :=
    fun b => Bool.false_ne_true (a.2.1 (b.2.2 rfl))
lemma canonical_index_is_false {y} (h : has_transition g D c y) : transfer_relation_c c (inverse_transition_map g D c y) false := by
  unfold inverse_transition_map; rw [dif_pos h]; exact h.choose_spec.1
private lemma rank_membership_decomposition {y s} (k : dot_product_integral_bound g (transfer_relation_c c) D y s) : has_transition g D c y ∧ inverse_transition_map g D c y = (map_submodule_by_linear g D s)⁻¹ y := by
  have a : has_transition g D c y := ⟨s, k⟩
  refine ⟨a, ?_⟩
  unfold inverse_transition_map; rw [dif_pos a, unique_rank_from_index a.choose_spec k (.inl rfl)]
lemma canonical_index_injective {y z} (h : has_transition g D c y) (h' : has_transition g D c z) (e : inverse_transition_map g D c y = inverse_transition_map g D c z) : y = z := by
  rw [(rank_membership_decomposition h.choose_spec).2, (rank_membership_decomposition h'.choose_spec).2] at e
  have s := unique_rank_from_index h.choose_spec h'.choose_spec (.inr e)
  rw [s] at e
  exact Equiv.injective _ e
lemma false_element_has_preimage_masking_complexity_framework_3 {x} (h : transfer_relation_c c x false) : ∃ y, has_transition g D c y ∧ inverse_transition_map g D c y = x := by
  by_cases k : apply_group_element_at_index g (transfer_relation_c c) D x
  · have hx : dot_product_integral_bound g (transfer_relation_c c) D x (.last D) :=
      ⟨by simpa [map_submodule_by_linear] using h, by simpa [map_submodule_by_linear] using k, k, fun e => (e rfl).elim⟩
    exact ⟨x, (rank_membership_decomposition hx).1, (rank_membership_decomposition hx).2.trans (by simp [map_submodule_by_linear])⟩
  · obtain ⟨s, ⟨-, t⟩ | ⟨t, -⟩⟩ := exists_witness_for_nonmembership le_rfl k
    · exact ⟨_, (rank_membership_decomposition t).1, (rank_membership_decomposition t).2.trans (by simp)⟩
    · exact (false_implies_not_true_masking_complexity_framework_3 h t).elim
lemma false_branch_evaluation (v : J → F) (y) : closure_implies_universe_membership g D c v false y = if has_transition g D c y then v (inverse_transition_map g D c y) else 0 :=
    by
  by_cases k : ∃ s, dot_product_integral_bound g (transfer_relation_c c) D y s <;> simp [closure_implies_universe_membership, ite_choice, inverse_transition_map, has_transition, k]
lemma true_branch_evaluation (v : J → F) (y) : closure_implies_universe_membership g D c v true y = if transfer_relation_c c y true then v y else 0 := by
  by_cases k : transfer_relation_c c y true <;> simp [closure_implies_universe_membership, lift_equiv, k]
lemma true_boundary_iff (y) : F_S_inverse g D c true y ↔ has_transition g D c y ∧ ¬ transfer_relation_c c y true :=
    ⟨fun k => ⟨⟨.last D, k⟩, false_implies_not_true_masking_complexity_framework_3 (by simpa [map_submodule_by_linear] using (k : dot_product_integral_bound g (transfer_relation_c c) D y (.last D)).1)⟩, fun
    ⟨⟨s, k⟩, t⟩ => by
  obtain rfl : s = .last D := Fin.ext (Classical.byContradiction fun e => t (k.2.2.2 e))
  exact k⟩
lemma false_boundary_iff (y) : F_S_inverse g D c false y ↔ transfer_relation_c c y true ∧ ¬ has_transition g D c y := Iff.rfl
lemma none_index_evaluation (ν : Bool → J → Fin n → F) (y) : unit_conjugate g D e₄ e₅ c ν y none = 1 ↔ transfer_relation_c c y true ∨ has_transition g D c
    y := by
  rw [show unit_conjugate g D e₄ e₅ c ν y none = lift_equiv (transfer_relation_c c y true ∨ F_S_inverse g D c true y) from rfl, indicator_prop_eq_one_iff,
    true_boundary_iff]
  tauto

structure involution_pairing_structure (c : J × (Bool ⊕ hensel_lift_structure) → F) (μ : J → J) : Prop where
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
lemma relation_mu_y_maps_to_not_b {y b} (a : transfer_relation_c c y b) : transfer_relation_c c (μ y) !b := by
  have r := h.role y a.1
  refine ⟨(h.swap_pair y a.1).2.1, ?_⟩
  have a2 := a.2
  generalize c (y, .inl false) = u at r a2
  generalize c (μ y, .inl false) = w at r ⊢
  revert u w
  cases b <;> decide
lemma relation_agreement_iff_mu {y b} (z) (a : transfer_relation_c c y b) (a' : transfer_relation_c c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔
    z = μ y := ⟨fun e => (h.uniq y a.1 z ⟨a.1, a'.1, e⟩).resolve_left fun k => by
    subst k; have := a.2.symm.trans a'.2; cases b <;> simp at this,
  fun k => k ▸ (h.swap_pair y a.1).2.2⟩
lemma action_preserves_membership {y b} (a : transfer_relation_c c y b) : μ (μ y) = y :=
    ((h.relation_agreement_iff_mu y (h.relation_mu_y_maps_to_not_b a) (by simpa using a)).1 fun i => ((h.swap_pair y a.1).2.2 i).symm).symm
lemma nat_exp_growth_bound (b) : #{y | transfer_relation_c c y b} ≤ #{y | transfer_relation_c c y !b} :=
    card_le_card_of_injOn μ (fun y k => by simp at k ⊢; exact h.relation_mu_y_maps_to_not_b k)
  fun y k z k' e => by simp at k k'; rw [← h.action_preserves_membership k, e, h.action_preserves_membership k']
lemma card_true_eq_card_false : #{y | F_S_inverse g D c true y} = #{y | F_S_inverse g D c false y} := by
  have e1 : #{y | has_transition g D c y} = #{y | transfer_relation_c c y false} :=
    card_bij (fun y _ => inverse_transition_map g D c y)
      (fun y k => by simp only [mem_filter, mem_univ, true_and] at k ⊢; exact canonical_index_is_false k)
      (fun y k z k' e => canonical_index_injective (by simpa using k) (by simpa using k') e)
      (fun x k => by obtain ⟨y, a, e⟩ := false_element_has_preimage_masking_complexity_framework_3 (by simpa using k); exact ⟨y, by simpa using a,
          e⟩)
  have e2 := h.nat_exp_growth_bound false
  have g_inverse_lipschitz := h.nat_exp_growth_bound true
  have a1 := card_filter_add_card_filter_not (s := ({y | has_transition g D c y} : Finset J)) (transfer_relation_c c · true)
  have a2 := card_filter_add_card_filter_not (s := ({y | transfer_relation_c c y true} : Finset J)) (has_transition g D c)
  have a3 : #{y | transfer_relation_c c y true ∧ has_transition g D c y} = #{y | has_transition g D c y ∧ transfer_relation_c c y true} := by
    simp only [and_comm]
  simp only [filter_filter, Bool.not_false, Bool.not_true] at a1 a2 e2 g_inverse_lipschitz
  simp only [true_boundary_iff, false_boundary_iff]
  omega
lemma few_optimal_unfold {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r
    a ∈ B) :
    Q * #{y | F_S_inverse g D c true y} ≤ card J := by
  by_contra! k
  have k' : card J < Q * #{y | F_S_inverse g D c false y} := by rwa [← h.card_true_eq_card_false]
  obtain ⟨r, hr, a, ha, hb⟩ := hg _ _ k k'
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have ha' : dot_product_integral_bound g (transfer_relation_c c) D a (.last D) := ha
  have fa : apply_group_element_at_index g (transfer_relation_c c) D a := ha'.2.2.1
  have ta : transfer_relation_c c a false := by simpa [map_submodule_by_linear] using ha'.1
  have fb : apply_group_element_at_index g (transfer_relation_c c) r (g r a) := by
    by_contra n
    obtain ⟨s, ⟨t, -⟩ | ⟨-, t⟩⟩ := exists_witness_for_nonmembership hr.le n
    · exact false_implies_not_true_masking_complexity_framework_3 t hb.1
    · exact hb.2 ⟨s, t⟩
  exact (monotone_down g (transfer_relation_c c) (r := r + 1) hr fa).2.1 ⟨ta, hb.1, fb⟩
lemma weight_bound_true_fiber (ν : Bool → J → Fin n → F) :
    2 * wt (unit_conjugate g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | F_S_inverse g D c true y}
        := by
  have u : wt (unit_conjugate g D e₄ e₅ c ν · none) ≤ #{y | transfer_relation_c c y true} + #{y | F_S_inverse g D c true y} := by
    unfold wt; simp only [none_index_evaluation]
    refine (card_le_card fun y k => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union, true_boundary_iff] at k ⊢; tauto
  have d : #{y | transfer_relation_c c y true} + #{y | transfer_relation_c c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => false_implies_not_true_masking_complexity_framework_3 b a)]
    unfold wt
    refine card_le_card fun y k => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at k ⊢
    rcases k with k | k <;> exact k.1
  have := h.nat_exp_growth_bound true
  simp only [Bool.not_true] at this
  omega

def pairing_condition_pairing_involution_cardinality (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ hensel_lift_structure) → F) (μ : J → J) (y z : J) : Prop :=
  has_transition g D c y ∧ z = μ (inverse_transition_map g D c y) ∨ ¬ has_transition g D c y ∧ ¬ transfer_relation_c c z true ∧ rank_in_subset (F_S_inverse g D c false) y = rank_in_subset (F_S_inverse
      g D c true) z
lemma fiber_agreement_iff_pairing (hk : card J < 2 ^ n) {y z} (a : transfer_relation_c c y true ∨ has_transition g D c y) (b : transfer_relation_c c z true ∨ has_transition g D c
    z) :
    (∀ i, unit_conjugate g D e₄ e₅ c (fin_n_vector g D c n) y (some (false, i)) = unit_conjugate g D e₄ e₅ c (fin_n_vector g D c n) z (some
        (true, i))) ↔
      pairing_condition_pairing_involution_cardinality g D c μ y z := by
  have r2 : ∀ b' x, F_S_inverse g D c b' x → rank_in_subset (F_S_inverse g D c b') x < 2 ^ n := fun b' x k =>
    (enumeration_index_lt_card k).trans_le ((card_le_univ _).trans hk.le)
  rw [Fin.forall_fin_succ]
  simp only [unit_conjugate, Option.elim, Fin.cases_zero, Fin.cases_succ, eq_ite_iff_eq_one_iff, indicator_prop_eq_one_iff, false_branch_evaluation,
      true_branch_evaluation, perm_from_sum_elim]
  by_cases hy : has_transition g D c y <;> by_cases hz : transfer_relation_c c z true
  · have n1 : ¬ F_S_inverse g D c false y := fun k => k.2 hy
    have shift_two : ¬ F_S_inverse g D c true z := fun k => ((true_boundary_iff z).1 k).2 hz
    simpa [n1, shift_two, hy, hz, ext_eq_quotient_rule, pairing_condition_pairing_involution_cardinality] using h.relation_agreement_iff_mu z (canonical_index_is_false hy) hz
  · have n1 : ¬ F_S_inverse g D c false y := fun k => k.2 hy
    have hz' : F_S_inverse g D c true z := (true_boundary_iff z).2 ⟨b.resolve_left hz, hz⟩
    refine iff_of_false (fun k => n1 (k.1.2 hz')) ?_
    rintro (⟨-, rfl⟩ | ⟨k, -⟩)
    exacts [hz (h.relation_mu_y_maps_to_not_b (canonical_index_is_false hy)), k hy]
  · have hy1 : F_S_inverse g D c false y := ⟨a.resolve_right hy, hy⟩
    have shift_two : ¬ F_S_inverse g D c true z := fun k => ((true_boundary_iff z).1 k).2 hz
    refine iff_of_false (fun k => shift_two (k.1.1 hy1)) ?_
    rintro (⟨k, -⟩ | ⟨-, k, -⟩)
    exacts [hy k, k hz]
  · have hy1 : F_S_inverse g D c false y := ⟨a.resolve_right hy, hy⟩
    have hz' : F_S_inverse g D c true z := (true_boundary_iff z).2 ⟨b.resolve_left hz, hz⟩
    simp only [hy1, hz', ↓reduceIte, iff_true, true_and, ext_eq_quotient_rule, pairing_condition_pairing_involution_cardinality, hy, hz, false_and, false_or,
      not_false_eq_true]
    constructor
    · intro e
      have e' := congrArg approx_norm (funext e : fin_n_vector g D c n false y = fin_n_vector g D c n true z)
      simpa only [fin_n_vector, binary_inverse_left (r2 _ _ hy1), binary_inverse_left (r2 _ _ hz')] using e'
    · intro e i; simp only [fin_n_vector, e]

theorem perm_2 (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, permutation_encoding_structure (unit_conjugate g D e₄ e₅ c (fin_n_vector g D c n)) π ∧ ∀
    v : J → F,
    (∀ a b, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, closure_implies_universe_membership g D c v false y = closure_implies_universe_membership g D c v true
        (π y) := by
  have tm : ∀ {x}, transfer_relation_c c x false → transfer_relation_c c (μ x) true := fun k => h.relation_mu_y_maps_to_not_b k
  have ex : ∀ y, ∃ z, ((transfer_relation_c c y true ∨ has_transition g D c y) →
      pairing_condition_pairing_involution_cardinality g D c μ y z ∧ (transfer_relation_c c z true ∨ has_transition g D c z)) ∧ (¬(transfer_relation_c c y true ∨ has_transition g D c y) → z = y) := by
    intro y
    by_cases a : transfer_relation_c c y true ∨ has_transition g D c y
    · by_cases hy : has_transition g D c y
      · exact ⟨_, fun _ => ⟨.inl ⟨hy, rfl⟩, .inl (tm (canonical_index_is_false hy))⟩, fun k => (k a).elim⟩
      have k : F_S_inverse g D c false y := ⟨a.resolve_right hy, hy⟩
      obtain ⟨z, hz, e⟩ := index_surjective_below_card ((enumeration_index_lt_card k).trans_eq h.card_true_eq_card_false.symm)
      exact ⟨z, fun _ => ⟨.inr ⟨hy, ((true_boundary_iff z).1 hz).2, e.symm⟩, .inr ((true_boundary_iff z).1 hz).1⟩,
        fun k => (k a).elim⟩
    · exact ⟨y, fun k => (a k).elim, fun _ => rfl⟩
  choose f fa box_projection_property using ex
  have paired_weight_bracket_h_e_op_o : ∀ {y}, has_transition g D c y → f y = μ (inverse_transition_map g D c y) := fun hy =>
    ((fa _ (.inr hy)).1.resolve_right fun k => k.1 hy).2
  have nu : ∀ y z z', (transfer_relation_c c z true ∨ has_transition g D c z) → (transfer_relation_c c z' true ∨ has_transition g D c z') →
      pairing_condition_pairing_involution_cardinality g D c μ y z → pairing_condition_pairing_involution_cardinality g D c μ y z' → z = z' := by
    rintro y z z' b b' (⟨hy, rfl⟩ | ⟨hy, hz, e⟩) (⟨hy', rfl⟩ | ⟨hy', hz', e'⟩)
    exacts [rfl, (hy' hy).elim, (hy hy').elim, enumeration_index_injective ((true_boundary_iff z).2 ⟨b.resolve_left hz, hz⟩)
      ((true_boundary_iff z').2 ⟨b'.resolve_left hz', hz'⟩) (e.symm.trans e')]
  have proper_subgroup_existence : Function.Injective f := by
    intro y y' e
    by_cases a : transfer_relation_c c y true ∨ has_transition g D c y <;> by_cases a' : transfer_relation_c c y' true ∨ has_transition g D c y'
    · obtain ⟨n1, -⟩ := fa y a
      obtain ⟨shift_two, -⟩ := fa y' a'
      rw [e] at n1
      rcases n1 with ⟨hy, e1⟩ | ⟨hy, hz, e1⟩ <;> rcases shift_two with ⟨hy', e2⟩ | ⟨hy', hz', e2⟩
      · apply canonical_index_injective hy hy'
        rw [← h.action_preserves_membership (canonical_index_is_false hy), ← e1, e2, h.action_preserves_membership (canonical_index_is_false hy')]
      · exact (hz' (e1 ▸ tm (canonical_index_is_false hy))).elim
      · exact (hz (e2 ▸ tm (canonical_index_is_false hy'))).elim
      · exact enumeration_index_injective (⟨a.resolve_right hy, hy⟩ : F_S_inverse g D c false y)
          (⟨a'.resolve_right hy', hy'⟩ : F_S_inverse g D c false y') (e1.trans e2.symm)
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
    by_cases hy : has_transition g D c y
    · rw [if_pos hy, paired_weight_bracket_h_e_op_o hy, if_pos (tm (canonical_index_is_false hy))]; exact boolean_component_weight _ _ (h.swap_pair _ (canonical_index_is_false hy).1)
    · rw [if_neg hy, if_neg]
      by_cases a : transfer_relation_c c y true ∨ has_transition g D c y
      · exact ((fa y a).1.resolve_left fun k => hy k.1).2.1
      · rw [box_projection_property y a]; exact fun k => a (.inl k)
  · intro boolean_component_weight
    have key : ∀ x, transfer_relation_c c x false → v x = v (μ x) := fun x k => by
      obtain ⟨y, hy, rfl⟩ := false_element_has_preimage_masking_complexity_framework_3 (g := g) (D := D) k
      have := boolean_component_weight y
      rwa [if_pos hy, paired_weight_bracket_h_e_op_o hy, if_pos (tm (canonical_index_is_false hy))] at this
    intro a b m
    rcases h.uniq a m.1 b m with rfl | rfl
    · rfl
    · by_cases r : c (a, .inl false) = 1
      · have t : transfer_relation_c c a true := ⟨m.1, iff_of_true r rfl⟩
        rw [key _ (h.relation_mu_y_maps_to_not_b t), h.action_preserves_membership t]
      · exact key a ⟨m.1, iff_of_false r (by simp)⟩
end involution_pairing_structure

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
