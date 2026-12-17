module

public import Proofs.compressed_representation_bound
public import Proofs.permutation_multilinear_decomp

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

namespace permutation_matching
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def is_match_at (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def update_A (a : J) : F := A a + lift_equiv (is_match_at E g A B a)
def update_B (s : J) : F := B s + lift_equiv (is_match_at E g A B (g.symm s))
def change_of_basis_in_group : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: log2_color_count, A, B, a =>
    if is_match_at E g A B a then some (g a) else change_of_basis_in_group log2_color_count (update_A E g A B) (update_B E g A B) a

variable {E g A B} {log2_color_count : List (Equiv.Perm J)} {a a' s : J}

lemma update_identity_iff : update_A E g A B a = 1 ↔ A a = 1 ∧ ¬ is_match_at E g A B a := by
  by_cases h : is_match_at E g A B a <;> simp [update_A, h]
  all_goals simp [h.1]

lemma match_result_eq_one_iff : update_B E g A B s = 1 ↔ B s = 1 ∧ ¬ is_match_at E g A B (g.symm s) := by
  by_cases h : is_match_at E g A B (g.symm s) <;> simp [update_B, h]
  all_goals simp [(by simpa using h.2.1 : B s = 1)]

lemma find_match_head_matches (h : is_match_at E g A B a) : change_of_basis_in_group E (g :: log2_color_count) A B a = some (g a) := by simp [change_of_basis_in_group, h]
lemma match_cons_decomposition (h : ¬ is_match_at E g A B a) :
    change_of_basis_in_group E (g :: log2_color_count) A B a = change_of_basis_in_group E log2_color_count (update_A E g A B) (update_B E g A B) a := by simp [change_of_basis_in_group, h]

lemma match_some_implies_constraints (h : change_of_basis_in_group E log2_color_count A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction log2_color_count generalizing A B with
  | nil => simp [change_of_basis_in_group] at h
  | cons g log2_color_count ih =>
    by_cases hh : is_match_at E g A B a
    · rw [find_match_head_matches hh] at h; cases h; exact hh
    · rw [match_cons_decomposition hh] at h
      obtain ⟨h1, h2, h3⟩ := ih (A := _) (B := _) h
      exact ⟨(update_identity_iff.1 h1).1, (match_result_eq_one_iff.1 h2).1, h3⟩

lemma match_none_when_predicate_holds (h : is_match_at E g A B a) : change_of_basis_in_group E log2_color_count (update_A E g A B) (update_B E g A B) a = none := by
  rcases e : change_of_basis_in_group E log2_color_count (update_A E g A B) (update_B E g A B) a with _ | s
  · rfl
  · exact ((update_identity_iff.1 (match_some_implies_constraints e).1).2 h).elim

lemma match_injective_in_a (h : change_of_basis_in_group E log2_color_count A B a = some s) (h' : change_of_basis_in_group E log2_color_count A B a' = some s) : a = a' := by
  induction log2_color_count generalizing A B with
  | nil => simp [change_of_basis_in_group] at h
  | cons g log2_color_count ih =>
    by_cases ha : is_match_at E g A B a <;> by_cases ha' : is_match_at E g A B a'
    · rw [find_match_head_matches ha] at h; rw [find_match_head_matches ha'] at h'
      exact g.injective (Option.some_injective _ (h.trans h'.symm))
    · rw [find_match_head_matches ha] at h; cases h; rw [match_cons_decomposition ha'] at h'
      exact ((match_result_eq_one_iff.1 (match_some_implies_constraints h').2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [find_match_head_matches ha'] at h'; cases h'; rw [match_cons_decomposition ha] at h
      exact ((match_result_eq_one_iff.1 (match_some_implies_constraints h).2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [match_cons_decomposition ha] at h; rw [match_cons_decomposition ha'] at h'
      exact ih (A := _) (B := _) h h'

lemma no_match_implies_no_edge_in_list (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : change_of_basis_in_group E log2_color_count A B a = none)
    (h' : ∀ a', change_of_basis_in_group E log2_color_count A B a' ≠ some s) : ∀ g ∈ log2_color_count, g a ≠ s := by
  induction log2_color_count generalizing A B with
  | nil => simp
  | cons g log2_color_count ih =>
    have hn : ¬ is_match_at E g A B a := fun hh => by rw [find_match_head_matches hh] at h; cases h
    rw [match_cons_decomposition hn] at h
    have hs' : ¬ is_match_at E g A B (g.symm s) := fun hh =>
      h' (g.symm s) (by rw [find_match_head_matches hh, Equiv.apply_symm_apply])
    rintro g' (_ | ⟨_, hg'⟩)
    · intro q; subst q; exact hn (by unfold is_match_at; exact ⟨ha, hs, e⟩)
    · refine ih (A := update_A E g A B) (B := update_B E g A B) (update_identity_iff.2 ⟨ha, hn⟩)
        (match_result_eq_one_iff.2 ⟨hs, hs'⟩) h (fun a' q => ?_) g' hg'
      by_cases ha' : is_match_at E g A B a'
      · rw [match_none_when_predicate_holds ha'] at q; cases q
      · exact h' a' (by rw [match_cons_decomposition ha']; exact q)

lemma match_indicator_additive_decomposition : (lift_equiv (change_of_basis_in_group E (g :: log2_color_count) A B a ≠ none) : F) =
    lift_equiv (is_match_at E g A B a) + lift_equiv (change_of_basis_in_group E log2_color_count (update_A E g A B) (update_B E g A B) a ≠ none) := by
  by_cases hh : is_match_at E g A B a <;> simp [find_match_head_matches, match_cons_decomposition, match_none_when_predicate_holds, hh]

lemma sum_over_match_cons_decomposition [Fintype J] (u : J → F) : exists_structure_with_range_property (fun _ => 1) (change_of_basis_in_group E (g :: log2_color_count) A B) u (some s) =
    lift_equiv (is_match_at E g A B (g.symm s)) * u (g.symm s) +
      exists_structure_with_range_property (fun _ => 1) (change_of_basis_in_group E log2_color_count (update_A E g A B) (update_B E g A B)) u (some s) := by
  simp only [exists_structure_with_range_property]
  rw [← indicator_delta_right (g.symm s) fun j => (lift_equiv (is_match_at E g A B j) : F) * u j, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hh : is_match_at E g A B j <;> simp [find_match_head_matches, match_cons_decomposition, match_none_when_predicate_holds, hh, Equiv.eq_symm_apply]
end

lemma degree_bound_composition_permutation_matching {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → p_adic_condition}
    (h : ∀ k, expressible_by_small_circuit s fun x : ι ⊕ κ → F => lift_equiv (x (.inr k) = G (fun i => x (.inl i)) k))
    (h' : expressible_by_small_circuit s' Φ) : expressible_by_small_circuit (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) := by
  exact bracket_structure.use (g := G) (measurable_congr_circuit_complexity_encoding (universal_quantifier_measure_bound h) fun _ => prop_to_field_indicator_iff funext_iff) h'

lemma polynomial_equality_degree_bound {kappa_abs_sum : Type} (L : Finset kappa_abs_sum) : ∀ {ι : Type} {o a b : (ι → F) → F}
    {f f' : (ι → F) → kappa_abs_sum → F}, depends_on_single_coord o → depends_on_single_coord a → depends_on_single_coord b → (∀ t, depends_on_single_coord (f · t)) → (∀ t, depends_on_single_coord (f' · t)) →
    expressible_by_small_circuit (129 * #L + 1) fun x => lift_equiv (o x = lift_equiv (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι o a b f f' ho ha hb _ _
    exact (measurable_ternary_op ho ha hb fun o a b => o = lift_equiv (a = 1 ∧ b = 1)).mono (by simp)
      fun x => prop_to_field_indicator_iff (by simp)
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    refine (degree_bound_composition_permutation_matching (κ := Unit) (G := fun x _ => lift_equiv (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t))
      (fun _ => ih (depends_on_single_coord.projection_2 _) (ha.project_all Sum.inl) (hb.project_all Sum.inl) (fun t => (hf t).project_all Sum.inl)
        fun t => (hf' t).project_all Sum.inl)
      (four_argument_predicate_bound (ho.project_all Sum.inl) (depends_on_single_coord.projection_2 (.inr ())) ((hf t).project_all Sum.inl) ((hf' t).project_all Sum.inl)
        fun o w c c' => o = w * lift_equiv (c = c'))).mono
      (by simp [card_insert_of_notMem ht] <;> omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, prop_to_field_indicator_mul]
    congr 2
    exact prop_to_field_indicator_iff (by rw [forall_mem_insert]; tauto)

variable {J kappa_abs_sum Kv : Type} [Fintype J] [Fintype kappa_abs_sum] [Fintype Kv]

lemma matching_polynomial_degree_bound (log2_color_count : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F}
    {f f' : (ι → F) → J → kappa_abs_sum → F} {u o : (ι → F) → J → Kv → F}, (∀ a, depends_on_single_coord (A · a)) →
    (∀ s, depends_on_single_coord (B · s)) → (∀ a, depends_on_single_coord (m · a)) → (∀ a t, depends_on_single_coord (f · a t)) → (∀ s t, depends_on_single_coord (f' · s t)) →
    (∀ a v, depends_on_single_coord (u · a v)) → (∀ s v, depends_on_single_coord (o · s v)) →
    expressible_by_small_circuit ((400 * log2_color_count.length + 1) * (card J * (card kappa_abs_sum + card Kv + 1))) fun x =>
      lift_equiv ((∀ a, m x a = lift_equiv (change_of_basis_in_group (fun a s => ∀ t, f x a t = f' x s t) log2_color_count (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v =
          exists_structure_with_range_property (fun _ => 1) (change_of_basis_in_group (fun a s => ∀ t, f x a t = f' x s t) log2_color_count (A x) (B x)) (u x · v)
            (some s)) := by
  induction log2_color_count with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    exact (conjunction_measure_additive (universal_quantifier_measure_bound fun a => measurable_ternary_op (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (universal_quantifier_measure_bound fun s => universal_quantifier_measure_bound fun v => measurable_ternary_op (ho s v) (ho s v) (ho s v) fun c _ _ => c = 0)).mono
      (by simp only [List.length_nil]; nlinarith [Nat.zero_le (card J * card kappa_abs_sum)])
      fun x => by simp [change_of_basis_in_group, exists_structure_with_range_property]
  | cons g log2_color_count ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have key : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    refine (degree_bound_composition_permutation_matching (κ := J)
      (G := fun x a => lift_equiv (is_match_at (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => measurable_congr_circuit_complexity_encoding (polynomial_equality_degree_bound univ (depends_on_single_coord.projection_2 (Sum.inr a))
        ((hA a).project_all Sum.inl) ((hB (g a)).project_all Sum.inl) (fun t => (hf a t).project_all Sum.inl)
        fun t => (hf' (g a) t).project_all Sum.inl) fun x => by simp [is_match_at])
      (degree_bound_composition_permutation_matching (s := 128) (G := fun (y : ι ⊕ J → F) => let x := fun i => y (.inl i)
          Sum.elim (Sum.elim (fun a => A x a + y (.inr a)) fun s => B x s + y (.inr (g.symm s)))
            (Sum.elim (fun a => m x a + y (.inr a)) fun p : J × Kv =>
              o x p.1 p.2 + y (.inr (g.symm p.1)) * u x (g.symm p.1) p.2))
        (fun k => ?_) (ih (fun a => depends_on_single_coord.projection_2 (.inr (.inl (.inl a))))
          (fun s => depends_on_single_coord.projection_2 (.inr (.inl (.inr s))))
          (fun a => depends_on_single_coord.projection_2 (.inr (.inr (.inl a)))) (fun a t => ((hf a t).project_all Sum.inl).project_all Sum.inl)
          (fun s t => ((hf' s t).project_all Sum.inl).project_all Sum.inl)
          (fun a v => ((hu a v).project_all Sum.inl).project_all Sum.inl)
          fun s v => depends_on_single_coord.projection_2 (.inr (.inr (.inr (s, v))))))).mono ?_ fun x => ?_
    · rcases k with (a | s) | a | ⟨s, v⟩
      · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (depends_on_single_coord.projection_2 _) (((hA a).project_all Sum.inl).project_all Sum.inl) (depends_on_single_coord.projection_2 _)
          fun c a h => c = a + h) (by norm_num)
      · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (depends_on_single_coord.projection_2 _) (((hB s).project_all Sum.inl).project_all Sum.inl) (depends_on_single_coord.projection_2 _)
          fun c b h => c = b + h) (by norm_num)
      · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (depends_on_single_coord.projection_2 _) (((hm a).project_all Sum.inl).project_all Sum.inl) (depends_on_single_coord.projection_2 _)
          fun c a h => c = a + h) (by norm_num)
      · exact four_argument_predicate_bound (depends_on_single_coord.projection_2 _) (((ho s v).project_all Sum.inl).project_all Sum.inl) (depends_on_single_coord.projection_2 _)
          (((hu (g.symm s) v).project_all Sum.inl).project_all Sum.inl) fun c o h w => c = o + h * w
    · simp only [List.length_cons, Fintype.card_sum, Fintype.card_prod, card_univ]
      nlinarith [Nat.zero_le (card J * card kappa_abs_sum), Nat.zero_le (card J * card Kv)]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      refine prop_to_field_indicator_iff (and_congr (forall_congr' fun a => ?_)
        (forall_congr' fun s => forall_congr' fun v => ?_))
      · rw [match_indicator_additive_decomposition]; exact key _ _ _
      · rw [sum_over_match_cons_decomposition]; exact key _ _ _

end permutation_matching

open permutation_matching in
theorem main_existence_theorem_circuit_complexity_encoding_8 : ∃ c, ∀ (J kappa_abs_sum Kv : Type) [Fintype J] [Fintype kappa_abs_sum] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option kappa_abs_sum → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : kappa_abs_sum → F),
        q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤
          card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤
          card J) ∧
      expressible_by_small_circuit (c * q ^ 2 * card J * (card kappa_abs_sum + card Kv + 1))
        fun x : Bool × J × Option kappa_abs_sum ⊕ J ⊕ Bool × J × Kv → F =>
        lift_equiv ((∀ a, x (.inr (.inl a)) = lift_equiv (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = exists_structure_with_range_property (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J kappa_abs_sum Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := existence_of_intersecting_permutation (J := J) q
  refine ⟨fun k => change_of_basis_in_group (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) (fun s => k (true, s, none)), fun k a b s h h' => match_injective_in_a h h',
    fun k a s h => match_some_implies_constraints h, fun k γ => ?_, ?_⟩
  · by_contra! hc
    obtain ⟨r, a, ha, hs⟩ := hg _ _ hc.1 hc.2
    simp only [mem_filter, mem_univ, true_and] at ha hs
    exact no_match_implies_no_edge_in_list (a := a) (s := g r a) ha.1
      hs.1 (fun t => (ha.2.1 t).trans (hs.2.1 t).symm) ha.2.2 hs.2.2 (g r) (by simp) rfl
  · have h2 := Nat.le_mul_of_pos_left (card J * (card kappa_abs_sum + card Kv + 1)) (Nat.one_le_pow 2 q hq)
    refine (matching_polynomial_degree_bound (ι := Bool × J × Option kappa_abs_sum ⊕ J ⊕ Bool × J × Kv) (List.ofFn g)
      (fun a => depends_on_single_coord.projection_2 (.inl (false, a, none))) (fun s => depends_on_single_coord.projection_2 (.inl (true, s, none)))
      (fun a => depends_on_single_coord.projection_2 (.inr (.inl a))) (fun a t => depends_on_single_coord.projection_2 (.inl (false, a, some t)))
      (fun s t => depends_on_single_coord.projection_2 (.inl (true, s, some t))) (fun a v => depends_on_single_coord.projection_2 (.inr (.inr (false, a, v))))
      fun s v => depends_on_single_coord.projection_2 (.inr (.inr (true, s, v)))).mono ?_ fun _ => rfl
    rw [List.length_ofFn]; nlinarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding
