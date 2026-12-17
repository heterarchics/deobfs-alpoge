module

public import Proofs.power_two_div_bound
public import Proofs.permutation_collision

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.valuation_trivial

namespace permutation_matching
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def is_match_at (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def update_A (a : J) : F := A a + is_unit_of_is_unit_submodule (is_match_at E g A B a)
def update_B (s : J) : F := B s + is_unit_of_is_unit_submodule (is_match_at E g A B (g.symm s))
def find_match_recursive : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: log2_color_count, A, B, a => if is_match_at E g A B a then some (g a) else find_match_recursive log2_color_count (update_A E g A B) (update_B E g A B) a

variable {E g A B} {log2_color_count : List (Equiv.Perm J)} {a a' s : J}

lemma update_A_eq_one_iff : update_A E g A B a = 1 ↔ A a = 1 ∧ ¬ is_match_at E g A B a := by
  by_cases h : is_match_at E g A B a
  · simp [update_A, h, h.1]
  · simp [update_A, h]

lemma update_B_eq_one_iff : update_B E g A B s = 1 ↔ B s = 1 ∧ ¬ is_match_at E g A B (g.symm s) := by
  by_cases h : is_match_at E g A B (g.symm s)
  · have : B s = 1 := by simpa using h.2.1
    simp [update_B, h, this]
  · simp [update_B, h]

lemma find_match_head_matches (h : is_match_at E g A B a) : find_match_recursive E (g :: log2_color_count) A B a = some (g a) := by simp [find_match_recursive, h]
lemma find_match_head_no_match (h : ¬ is_match_at E g A B a) : find_match_recursive E (g :: log2_color_count) A B a = find_match_recursive E log2_color_count (update_A E g A B) (update_B E g A B) a := by
  simp [find_match_recursive, h]

lemma find_match_result_properties (h : find_match_recursive E log2_color_count A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction log2_color_count generalizing A B with
  | nil => exact absurd h nofun
  | cons g log2_color_count ih =>
    by_cases c : is_match_at E g A B a
    · obtain rfl := Option.some.inj ((find_match_head_matches c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((find_match_head_no_match c).symm.trans h)
      exact ⟨(update_A_eq_one_iff.1 h1).1, (update_B_eq_one_iff.1 h2).1, h3⟩

lemma find_match_none_when_head_matches (h : is_match_at E g A B a) : find_match_recursive E log2_color_count (update_A E g A B) (update_B E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (update_A_eq_one_iff.1 (find_match_result_properties e).1).2 h

lemma find_match_injective (h : find_match_recursive E log2_color_count A B a = some s) (h' : find_match_recursive E log2_color_count A B a' = some s) : a = a' := by
  induction log2_color_count generalizing A B with
  | nil => exact absurd h nofun
  | cons g log2_color_count ih =>
    have weighted_sum_over_extensions : ∀ {a a'}, is_match_at E g A B a → ¬ is_match_at E g A B a' → find_match_recursive E (g :: log2_color_count) A B a = some s →
        find_match_recursive E (g :: log2_color_count) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((find_match_head_matches c).symm.trans h)
      exact (update_B_eq_one_iff.1 (find_match_result_properties ((find_match_head_no_match c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c : is_match_at E g A B a <;> by_cases c' : is_match_at E g A B a'
    · rw [find_match_head_matches c] at h
      rw [find_match_head_matches c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (weighted_sum_over_extensions c c' h)
    · exact absurd h (weighted_sum_over_extensions c' c h')
    · exact ih ((find_match_head_no_match c).symm.trans h) ((find_match_head_no_match c').symm.trans h')

lemma no_match_implies_no_permutation_maps (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : find_match_recursive E log2_color_count A B a = none)
    (h' : ∀ a', find_match_recursive E log2_color_count A B a' ≠ some s) : ∀ g ∈ log2_color_count, g a ≠ s := by
  induction log2_color_count generalizing A B with
  | nil => exact nofun
  | cons g log2_color_count ih =>
    have c : ¬ is_match_at E g A B a := fun c => absurd ((find_match_head_matches c).symm.trans h) nofun
    have c' : ¬ is_match_at E g A B (g.symm s) := fun c => h' _ ((find_match_head_matches c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (update_A_eq_one_iff.2 ⟨ha, c⟩)
      (update_B_eq_one_iff.2 ⟨hs, c'⟩) ((find_match_head_no_match c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (find_match_head_no_match (update_A_eq_one_iff.1 (find_match_result_properties n).1).2).trans n

lemma find_match_indicator_decomposition : (is_unit_of_is_unit_submodule (find_match_recursive E (g :: log2_color_count) A B a ≠ none) : F) =
    is_unit_of_is_unit_submodule (is_match_at E g A B a) + is_unit_of_is_unit_submodule (find_match_recursive E log2_color_count (update_A E g A B) (update_B E g A B) a ≠ none) := by
  by_cases c : is_match_at E g A B a
  · simp [find_match_head_matches c, find_match_none_when_head_matches c, c]
  · simp [find_match_head_no_match c, c]

lemma recursive_decomposition_step [Fintype J] (u : J → F) : indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (find_match_recursive E (g :: log2_color_count) A B) u (some s) =
    is_unit_of_is_unit_submodule (is_match_at E g A B (g.symm s)) * u (g.symm s) +
      indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (find_match_recursive E log2_color_count (update_A E g A B) (update_B E g A B)) u (some s) := by
  rw [← sum_ite_eq_right (g.symm s) fun a => is_unit_of_is_unit_submodule (is_match_at E g A B a) * u a, indicator_weighted_sum_circuit_complexity_encoding, indicator_weighted_sum_circuit_complexity_encoding, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : is_match_at E g A B a
  · simp [find_match_head_matches c, find_match_none_when_head_matches c, c, Equiv.eq_symm_apply]
  · simp [find_match_head_no_match c, c]
end

lemma degree_bound_sum_type {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → nnreal_weighted_index}
    (h : ∀ k, expressible_by_small_circuit s fun x : ι ⊕ κ → F => is_unit_of_is_unit_submodule (x (.inr k) = G (fun i => x (.inl i)) k)) (h' : expressible_by_small_circuit s' Φ) :
    expressible_by_small_circuit (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) :=
  transcendental_extension_class_valuation_derivation_degree.use (measurable_congr_circuit_complexity_encoding (measurable_forall h) fun _ => prop_to_field_indicator_iff funext_iff) h'

lemma finite_set_agreement_degree_bound {kappa_abs_sum : Type} (L : Finset kappa_abs_sum) : ∀ {ι : Type} {o a b : (ι → F) → F} {f f' : (ι → F) → kappa_abs_sum → F},
    depends_on_single_coord o → depends_on_single_coord a → depends_on_single_coord b → (∀ t, depends_on_single_coord (f · t)) → (∀ t, depends_on_single_coord (f' · t)) →
    expressible_by_small_circuit (129 * #L + 1) fun x => is_unit_of_is_unit_submodule (o x = is_unit_of_is_unit_submodule (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => measurable_congr_circuit_complexity_encoding (measurable_ternary_op ho ha hb fun o a b => o = is_unit_of_is_unit_submodule (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.block_to_move (.inr ())) (ha.multi_poly_index_map .inl) (hb.multi_poly_index_map .inl) (fun t => (hf t).multi_poly_index_map .inl)
      fun t => (hf' t).multi_poly_index_map .inl
    have step := encode_quadruple_predicate (ι := ι ⊕ Unit) (ho.multi_poly_index_map .inl) (.block_to_move (.inr ())) ((hf t).multi_poly_index_map .inl) ((hf' t).multi_poly_index_map .inl)
      fun o w c c' => o = w * is_unit_of_is_unit_submodule (c = c')
    refine (degree_bound_sum_type (G := fun x _ => is_unit_of_is_unit_submodule (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, prop_to_field_indicator_mul, forall_mem_insert]
    exact congrArg (fun p => is_unit_of_is_unit_submodule (o x = is_unit_of_is_unit_submodule p)) (propext (by tauto))

variable {J kappa_abs_sum Kv : Type} [Fintype J] [Fintype kappa_abs_sum] [Fintype Kv]

lemma permutation_matching_degree_bound (log2_color_count : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F} {f f' : (ι → F) → J → kappa_abs_sum → F}
    {u o : (ι → F) → J → Kv → F}, (∀ a, depends_on_single_coord (A · a)) → (∀ s, depends_on_single_coord (B · s)) → (∀ a, depends_on_single_coord (m · a)) →
    (∀ a t, depends_on_single_coord (f · a t)) → (∀ s t, depends_on_single_coord (f' · s t)) → (∀ a v, depends_on_single_coord (u · a v)) → (∀ s v, depends_on_single_coord (o · s v)) →
    expressible_by_small_circuit ((400 * log2_color_count.length + 1) * (card J * (card kappa_abs_sum + card Kv + 1))) fun x =>
      is_unit_of_is_unit_submodule ((∀ a, m x a = is_unit_of_is_unit_submodule (find_match_recursive (fun a s => ∀ t, f x a t = f' x s t) log2_color_count (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (find_match_recursive (fun a s => ∀ t, f x a t = f' x s t) log2_color_count (A x) (B x))
          (u x · v) (some s)) := by
  induction log2_color_count with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (measurable_and (measurable_forall fun a => measurable_ternary_op (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (measurable_forall fun p : J × Kv => measurable_ternary_op (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J * card kappa_abs_sum)]
    · simp [find_match_recursive, indicator_weighted_sum_circuit_complexity_encoding]
  | cons g log2_color_count ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have sum_map_inl_x : ∀ {φ : (ι → F) → F}, depends_on_single_coord φ →
        depends_on_single_coord fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.multi_poly_index_map fun i => Sum.inl (Sum.inl i)
    have hh : ∀ a, depends_on_single_coord fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .block_to_move _
    have support_coefficient := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .block_to_move _) (fun _ => .block_to_move _) (fun _ => .block_to_move _)
      (fun a t => sum_map_inl_x (hf a t)) (fun s t => sum_map_inl_x (hf' s t)) (fun a v => sum_map_inl_x (hu a v)) fun _ _ => .block_to_move _
    have update := degree_bound_sum_type (s := 128) (G := fun x : ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a + x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s + x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a + x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2 + x (.inr (g.symm p.1)) * u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (.block_to_move _) (sum_map_inl_x (hA a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (.block_to_move _) (sum_map_inl_x (hB s)) (hh (g.symm s)) fun w c h => w = c + h) (by omega)
        · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (.block_to_move _) (sum_map_inl_x (hm a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact encode_quadruple_predicate (.block_to_move _) (sum_map_inl_x (ho s v)) (hh (g.symm s)) (sum_map_inl_x (hu (g.symm s) v)) fun w c h y => w = c + h * y) support_coefficient
    have round := degree_bound_sum_type (G := fun x a => is_unit_of_is_unit_submodule (is_match_at (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => measurable_congr_circuit_complexity_encoding (finite_set_agreement_degree_bound univ (.block_to_move (.inr a)) ((hA a).multi_poly_index_map .inl) ((hB (g a)).multi_poly_index_map .inl)
        (fun t => (hf a t).multi_poly_index_map .inl) fun t => (hf' (g a) t).multi_poly_index_map .inl) fun x => by simp [is_match_at]) update
    refine round.mono ?_ fun x => prop_to_field_indicator_iff ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J * card kappa_abs_sum), Nat.zero_le (card J * card Kv)]
    have flip : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, find_match_indicator_decomposition, recursive_decomposition_step, flip]
    rfl

end permutation_matching

open permutation_matching in
theorem main_existence_theorem_circuit_complexity_encoding_4 : ∃ c, ∀ (J kappa_abs_sum Kv : Type) [Fintype J] [Fintype kappa_abs_sum] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option kappa_abs_sum → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : kappa_abs_sum → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      expressible_by_small_circuit (c * q ^ 2 * card J * (card kappa_abs_sum + card Kv + 1)) fun x : Bool × J × Option kappa_abs_sum ⊕ J ⊕ Bool × J × Kv → F =>
        is_unit_of_is_unit_submodule ((∀ a, x (.inr (.inl a)) = is_unit_of_is_unit_submodule (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J kappa_abs_sum Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := existence_of_collision_permutations (J := J) q
  refine ⟨fun k => find_match_recursive (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => find_match_injective, fun k a s => find_match_result_properties,
    fun k γ => ?_, ?_⟩
  · by_contra sigma_tendsto_at_top
    rw [not_or, not_le, not_le] at sigma_tendsto_at_top
    obtain ⟨r, a, ha, hs⟩ := hg _ _ sigma_tendsto_at_top.1 sigma_tendsto_at_top.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := mem_filter.1 hs
    refine no_match_implies_no_permutation_maps ?_ ?_ ?_ a3 main_theorem_chain_2_main_implication_chains (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine degree_monotone_circuit_complexity_encoding (permutation_matching_degree_bound (List.ofFn g) (fun _ => .block_to_move _) (fun _ => .block_to_move _) (fun _ => .block_to_move _) (fun _ _ => .block_to_move _)
      (fun _ _ => .block_to_move _) (fun _ _ => .block_to_move _) fun _ _ => .block_to_move _) ?_
    rw [List.length_ofFn, mul_assoc (801 * q ^ 2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end entropy_decomposition_determinant.circuit_complexity_encoding
