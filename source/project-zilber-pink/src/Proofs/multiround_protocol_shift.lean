module
public import Proofs.pairing_involution

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def exists_structure_with_range_property {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, lift_equiv (S j = 1 ∧ ν j = p) * v j

namespace multiround_protocol_coloring
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma vanishing_under_support_condition {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : exists_structure_with_range_property S ν v p = 0 := by
  exact Finset.sum_eq_zero fun j _ => by rw [negative_eq_zero fun h' => h j h'.1 h'.2, zero_mul]

lemma eval_at_index_of_support (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : exists_structure_with_range_property S ν v (ν j) = v j := by
  unfold exists_structure_with_range_property
  rw [Fintype.sum_eq_single j fun i hi => by
    rw [negative_eq_zero fun h' => hi (h h'.1 hj h'.2), zero_mul], positive_eq_one ⟨hj, rfl⟩, one_mul]

lemma eval_eq_one_iff (h : Set.InjOn ν {j | S j = 1}) {p : P} : exists_structure_with_range_property S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  constructor
  · intro h1
    by_contra hn
    simp only [not_exists, not_and] at hn
    rw [vanishing_under_support_condition hn] at h1
    exact zero_ne_one h1
  · rintro ⟨j, hj, rfl⟩
    exact (eval_at_index_of_support h hj).trans hj

lemma shift_composition_law_multiround_protocol_coloring (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    exists_structure_with_range_property (exists_structure_with_range_property S ν S) ν' (exists_structure_with_range_property S ν v) p = exists_structure_with_range_property S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, lift_equiv (exists_structure_with_range_property S ν S q = 1 ∧ ν' q = p) * (lift_equiv (S j = 1 ∧ ν j = q) * v j) =
      lift_equiv (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [negative_eq_zero (p := S j = 1 ∧ ν j = q) fun h' => hq h'.2.symm, zero_mul, mul_zero]]
    by_cases hj : S j = 1
    · rw [eval_at_index_of_support h hj]; simp [hj]
    · simp [hj]
  calc exists_structure_with_range_property (exists_structure_with_range_property S ν S) ν' (exists_structure_with_range_property S ν v) p
      = ∑ q, lift_equiv (exists_structure_with_range_property S ν S q = 1 ∧ ν' q = p) * ∑ j, lift_equiv (S j = 1 ∧ ν j = q) * v j := rfl
    _ = ∑ j, ∑ q, lift_equiv (exists_structure_with_range_property S ν S q = 1 ∧ ν' q = p) * (lift_equiv (S j = 1 ∧ ν j = q) * v j) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => key j

end

variable [Val]

def multiround_protocol (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (good_function_structure_probabilistic_independence_bounds : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, good_function_structure_probabilistic_independence_bounds S → Set.InjOn (ν S) {j | S j = 1}) ∧
  expressible_by_small_circuit s fun x : J ⊕ (J ⊕ P) × Kv → F => lift_equiv (good_function_structure_probabilistic_independence_bounds (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    exists_structure_with_range_property (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)

def multiround_protocol_group {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (good_function_structure_probabilistic_independence_bounds : (bool_vec T × Q → F) → Prop)
    (ν : (bool_vec T × Q → F) → bool_vec T × Q → bool_vec T × Q') : Prop :=
  (∀ S, good_function_structure_probabilistic_independence_bounds S → Set.InjOn (ν S) {p | S p = 1}) ∧
  expressible_by_small_shifted_circuit s fun x : bool_vec T → Q ⊕ (Q ⊕ Q') × Kv → F => lift_equiv (good_function_structure_probabilistic_independence_bounds (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = exists_structure_with_range_property (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → bool_vec T) (S : bool_vec T × Q → F) (p : bool_vec T × Q) : bool_vec T × Q₁ :=
  (p.1 + sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)

omit [Val] in
lemma shift_slice_decomposition (ν : (Q → F) → Q → Q₁) (sh : Q₁ → bool_vec T) (S v : bool_vec T × Q → F) (g : bool_vec T) (p : Q₁) :
    exists_structure_with_range_property S (shift ν sh S) v (g + sh p, p) =
      exists_structure_with_range_property (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  simp only [exists_structure_with_range_property]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => Finset.sum_eq_zero fun q _ => by
    rw [negative_eq_zero, zero_mul]
    rintro ⟨-, he⟩
    simp only [shift, Prod.mk.injEq] at he
    rw [he.2] at he
    exact hg (add_right_cancel he.1)]
  refine Finset.sum_congr rfl fun q _ => congrArg (· * _) (prop_to_field_indicator_iff ?_)
  simp only [shift, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.2], h.2⟩⟩

lemma multiround_protocol.shift {good_function_structure_probabilistic_independence_bounds : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : multiround_protocol s Kv good_function_structure_probabilistic_independence_bounds ν) (sh : Q₁ → bool_vec T) :
    multiround_protocol_group s Kv (fun S => ∀ g, good_function_structure_probabilistic_independence_bounds fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS => ?_, ?_⟩
  · rintro ⟨g₁, q₁⟩ h₁ ⟨g₂, q₂⟩ h₂ he
    simp only [multiround_protocol_coloring.shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g₁ = g₂ := add_right_cancel e₁
    rw [h.1 _ (hS g₁) h₁ h₂ e₂]
  · have H := approx_product_shift (T := T) (reindex_preserves_measure h.2 fun i : Q ⊕ (Q ⊕ Q₁) × Kv =>
      (Sum.elim (fun q => ((0 : bool_vec T), Sum.inl q))
        (fun c => (c.1.elim (fun _ => 0) sh, Sum.inr c)) i : bool_vec T × (Q ⊕ (Q ⊕ Q₁) × Kv)))
    refine approx_monotone_increasing H le_rfl fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, indicator_prod_eq_forall]
    refine prop_to_field_indicator_iff ⟨fun ⟨hG, hO⟩ g => ⟨hG g, fun p k => ?_⟩, fun H => ⟨fun g => (H g).1, fun g q k => ?_⟩⟩
    · rw [hO, shift_slice_decomposition]
    · have e := (H (g - sh q)).2 q k
      rw [sub_add_cancel] at e
      rw [e]
      conv_rhs => rw [← sub_add_cancel g (sh q)]
      exact (shift_slice_decomposition ν sh (fun p => x p.1 (Sum.inl p.2)) (fun p => x p.1 (Sum.inr (Sum.inl p.2, k))) _ _).symm

lemma multiround_protocol_group.comp {G : (bool_vec T × Q → F) → Prop} {ν : (bool_vec T × Q → F) → bool_vec T × Q → bool_vec T × Q₁}
    {G' : (bool_vec T × Q₁ → F) → Prop} {ν' : (bool_vec T × Q₁ → F) → bool_vec T × Q₁ → bool_vec T × Q₂}
    (h : multiround_protocol_group s (Option Kv) G ν) (h' : multiround_protocol_group s' Kv G' ν') :
    multiround_protocol_group (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (exists_structure_with_range_property S (ν S) S))
      fun S p => ν' (exists_structure_with_range_property S (ν S) S) (ν S p) := by
  refine ⟨fun S ⟨hG, hG'⟩ => ?_, ?_⟩
  · intro p₁ h₁ p₂ h₂ he
    have a₁ : exists_structure_with_range_property S (ν S) S (ν S p₁) = 1 := (eval_at_index_of_support (h.1 S hG) h₁).trans h₁
    have a₂ : exists_structure_with_range_property S (ν S) S (ν S p₂) = 1 := (eval_at_index_of_support (h.1 S hG) h₂).trans h₂
    exact h.1 S hG h₁ h₂ (h'.1 _ hG' a₁ a₂ he)
  · let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q => .inl (.inl q)) fun c =>
        c.1.elim (fun q => c.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun q₁ => .inr (q₁, c.2)
    let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q₁ => .inr (q₁, none)) fun c =>
        c.1.elim (fun q₁ => .inr (q₁, some c.2)) fun q₂ => .inl (.inr (.inr q₂, c.2))
    have H := approx_sum_type_extend (B := Q₁ × Option Kv)
      (complexify_preserves_matrix_mul (approx_compose h.2 (f := fun z i => z (r₁ i)) fun i => ⟨r₁ i, id, fun _ => rfl⟩)
        (approx_compose h'.2 (f := fun z i => z (r₂ i)) fun i => ⟨r₂ i, id, fun _ => rfl⟩))
    refine approx_monotone_increasing H (le_of_eq (by rw [Fintype.card_prod, Fintype.card_option])) fun x => ?_
    simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, ← truth_value_conjunction_multiplicative]
    refine (h_sum_indicator_eq.indicator_delta_left (fun g (c : Q₁ × Option Kv) => exists_structure_with_range_property (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) fun b => ?_).symm
    constructor
    · rintro ⟨⟨hG, hb⟩, hG', hO⟩
      have hb' : b = (fun g (c : Q₁ × Option Kv) => exists_structure_with_range_property (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) := funext fun g => funext fun c => by
        rw [hb]; rcases c with ⟨q, _ | k⟩ <;> rfl
      subst hb'
      simp only [Option.elim, Prod.mk.eta] at hG' hO
      refine ⟨rfl, ⟨hG, hG'⟩, fun g q k => ?_⟩
      rw [hO, shift_composition_law_multiround_protocol_coloring (h.1 _ hG)]
    · rintro ⟨rfl, ⟨hG, hG'⟩, hO⟩
      refine ⟨⟨hG, fun g q o => by cases o <;> rfl⟩, ?_, fun g q k => ?_⟩
      · simpa only [Option.elim, Prod.mk.eta] using hG'
      · simp only [Option.elim, Prod.mk.eta]
        rw [hO, shift_composition_law_multiround_protocol_coloring (h.1 _ hG)]

lemma multiround_protocol_group.mono {G : (bool_vec T × Q → F) → Prop} {ν : (bool_vec T × Q → F) → bool_vec T × Q → bool_vec T × Q₂}
    (h : multiround_protocol_group s Kv G ν) (hs : s ≤ s') : multiround_protocol_group s' Kv G ν := by
  exact ⟨h.1, approx_monotone_increasing h.2 hs fun _ => rfl⟩

omit [Val] in
lemma shift_weight_bound {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → bool_vec T) {S : bool_vec T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : bool_vec T) :
    wt (fun p => exists_structure_with_range_property S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  have hsub : ({p | exists_structure_with_range_property S (shift ν (fun p => ι (col p)) S) S (g, p) = 1} : Finset Q₁) ⊆
      Finset.univ.biUnion fun d => ({q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} : Finset Q).image
        (ν fun q => S (g - ι d, q)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_eq_one_iff h] at hp
    obtain ⟨⟨g', q⟩, hq, he⟩ := hp
    simp only [shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq e₁
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    exact ⟨col p, q, ⟨hq, by rw [e₂]⟩, e₂⟩
  unfold wt
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun d _ => Finset.card_image_le

end multiround_protocol_coloring
end
end entropy_decomposition_determinant.circuit_complexity_encoding
