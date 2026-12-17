module

public import Proofs.circuit_complexity_encoding_10

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def indicator_weighted_sum_circuit_complexity_encoding {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, is_unit_of_is_unit_submodule (S j = 1 ∧ ν j = p) * v j

namespace multiround_protocol_coloring
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma empty_filter_gives_zero {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : indicator_weighted_sum_circuit_complexity_encoding S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [indicator_of_false fun e => h j e.1 e.2, zero_mul]

lemma apply_at_support (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : indicator_weighted_sum_circuit_complexity_encoding S ν v (ν j) = v j := by
  rw [indicator_weighted_sum_circuit_complexity_encoding, Fintype.sum_eq_single j fun i hi => by rw [indicator_of_false fun e => hi (h e.1 hj e.2), zero_mul]]
  simp [hj]

lemma apply_eq_one_iff_x (h : Set.InjOn ν {j | S j = 1}) {p : P} : indicator_weighted_sum_circuit_complexity_encoding S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  refine ⟨fun e => by_contra fun n => ?_, ?_⟩
  · rw [empty_filter_gives_zero fun j a b => n ⟨j, a, b⟩] at e
    exact zero_ne_one e
  · rintro ⟨j, hj, rfl⟩
    rw [apply_at_support h hj, hj]

lemma apply_composition (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    indicator_weighted_sum_circuit_complexity_encoding (indicator_weighted_sum_circuit_complexity_encoding S ν S) ν' (indicator_weighted_sum_circuit_complexity_encoding S ν v) p = indicator_weighted_sum_circuit_complexity_encoding S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, is_unit_of_is_unit_submodule (indicator_weighted_sum_circuit_complexity_encoding S ν S q = 1 ∧ ν' q = p) * (is_unit_of_is_unit_submodule (S j = 1 ∧ ν j = q) * v j) =
      is_unit_of_is_unit_submodule (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [indicator_of_false (p := _ ∧ ν j = q) fun e => hq e.2.symm]; simp]
    by_cases hj : S j = 1
    · simp [apply_at_support h hj, hj]
    · simp [hj]
  conv_rhs => rw [indicator_weighted_sum_circuit_complexity_encoding, ← sum_congr rfl fun j _ => key j, sum_comm]
  exact sum_congr rfl fun q _ => by rw [indicator_weighted_sum_circuit_complexity_encoding.eq_1 S ν v, mul_sum]

lemma apply_injOn_compose (h : Set.InjOn ν {j | S j = 1}) {ν' : P → P'} (h' : Set.InjOn ν' {p | indicator_weighted_sum_circuit_complexity_encoding S ν S p = 1}) :
    Set.InjOn (fun j => ν' (ν j)) {j | S j = 1} := fun i hi j hj e =>
  h hi hj (h' ((apply_eq_one_iff_x h).2 ⟨i, hi, rfl⟩) ((apply_eq_one_iff_x h).2 ⟨j, hj, rfl⟩) e)
end

variable [Val]

def multiround_protocol (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (good_function_structure_probabilistic_independence_bounds : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, good_function_structure_probabilistic_independence_bounds S → Set.InjOn (ν S) {j | S j = 1}) ∧
  expressible_by_small_circuit s fun x : J ⊕ (J ⊕ P) × Kv → F => is_unit_of_is_unit_submodule (good_function_structure_probabilistic_independence_bounds (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    indicator_weighted_sum_circuit_complexity_encoding (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)

def multiround_protocol_group {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (good_function_structure_probabilistic_independence_bounds : (bool_vec T × Q → F) → Prop)
    (ν : (bool_vec T × Q → F) → bool_vec T × Q → bool_vec T × Q') : Prop :=
  (∀ S, good_function_structure_probabilistic_independence_bounds S → Set.InjOn (ν S) {p | S p = 1}) ∧
  expressible_by_small_shifted_circuit s fun x : bool_vec T → Q ⊕ (Q ⊕ Q') × Kv → F => is_unit_of_is_unit_submodule (good_function_structure_probabilistic_independence_bounds (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = indicator_weighted_sum_circuit_complexity_encoding (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → bool_vec T) (S : bool_vec T × Q → F) (p : bool_vec T × Q) : bool_vec T × Q₁ :=
  (p.1 + sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)

omit [Val] in
lemma shift_apply_decompose (ν : (Q → F) → Q → Q₁) (sh : Q₁ → bool_vec T) (S v : bool_vec T × Q → F) (g : bool_vec T) (p : Q₁) :
    indicator_weighted_sum_circuit_complexity_encoding S (shift ν sh S) v (g + sh p, p) =
      indicator_weighted_sum_circuit_complexity_encoding (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  rw [indicator_weighted_sum_circuit_complexity_encoding, Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => sum_eq_zero fun q _ => ?_]
  · refine sum_congr rfl fun q _ => congrArg (· * _) (prop_to_field_indicator_iff (and_congr_right fun _ => ?_))
    simp only [shift, Prod.mk.injEq]
    exact ⟨fun e => e.2, fun e => ⟨by rw [e], e⟩⟩
  · rw [indicator_of_false, zero_mul]
    simp only [shift, Prod.mk.injEq]
    rintro ⟨-, e, rfl⟩
    exact hg (add_right_cancel e)

lemma multiround_protocol.shift {good_function_structure_probabilistic_independence_bounds : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : multiround_protocol s Kv good_function_structure_probabilistic_independence_bounds ν) (sh : Q₁ → bool_vec T) :
    multiround_protocol_group s Kv (fun S => ∀ g, good_function_structure_probabilistic_independence_bounds fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS p hp p' hp' e => ?_, ?_⟩
  · obtain ⟨g, q⟩ := p
    obtain ⟨g', q'⟩ := p'
    simp only [multiround_protocol_coloring.shift, Prod.mk.injEq] at e
    obtain rfl : g = g' := add_right_cancel (e.2 ▸ e.1)
    exact congrArg _ (h.1 _ (hS g) hp hp' e.2)
  refine complexity_monotone_extension (product_shift_low_complexity (measurable_precompose h.2 fun i => (i.elim (fun _ => 0) fun r => r.1.elim (fun _ => 0) sh, i))) le_rfl
    fun x => ?_
  simp only [prod_ite_eq_ite_all, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  refine prop_to_field_indicator_iff (and_congr_right fun _ => ⟨fun H g p k => ?_, fun H g p k => ?_⟩)
  · rw [H, shift_apply_decompose]
  · rw [← sub_add_cancel g (sh p), H, shift_apply_decompose]

lemma multiround_protocol_group.comp {G : (bool_vec T × Q → F) → Prop} {ν : (bool_vec T × Q → F) → bool_vec T × Q → bool_vec T × Q₁}
    {G' : (bool_vec T × Q₁ → F) → Prop} {ν' : (bool_vec T × Q₁ → F) → bool_vec T × Q₁ → bool_vec T × Q₂}
    (h : multiround_protocol_group s (Option Kv) G ν) (h' : multiround_protocol_group s' Kv G' ν') :
    multiround_protocol_group (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (indicator_weighted_sum_circuit_complexity_encoding S (ν S) S))
      fun S p => ν' (indicator_weighted_sum_circuit_complexity_encoding S (ν S) S) (ν S p) := by
  refine ⟨fun S hS => apply_injOn_compose (h.1 S hS.1) (h'.1 _ hS.2), ?_⟩
  let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun q => .inl (.inl q)) fun r => r.1.elim
      (fun q => r.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun p => .inr (p, r.2)
  let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun p => .inr (p, none)) fun r => r.1.elim
      (fun p => .inr (p, some r.2)) fun p => .inl (.inr (.inr p, r.2))
  refine complexity_monotone_extension (sum_over_auxiliary_low_complexity (product_complexity_additive (compose_lift_function (f := fun y i => y (r₁ i)) h.2 fun _ => .block_to_move _)
    (compose_lift_function (f := fun y i => y (r₂ i)) h'.2 fun _ => .block_to_move _))) (by simp) fun x => ?_
  simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, prop_to_field_indicator_mul, Option.forall, Option.elim_none, Option.elim_some]
  generalize (fun p : bool_vec T × Q => x p.1 (.inl p.2)) = S
  refine (h_sum_indicator_eq.sum_ite_eq_left (fun g b => indicator_weighted_sum_circuit_complexity_encoding S (ν S) (b.2.elim S fun k p => x p.1 (.inr (.inl p.2, k))) (g, b.1))
    fun u => ⟨?_, ?_⟩).symm
  · rintro ⟨⟨g₁, m₁⟩, g₂, m₂⟩
    have e : (fun p : bool_vec T × Q₁ => u p.1 (p.2, none)) = indicator_weighted_sum_circuit_complexity_encoding S (ν S) S := funext fun p => (m₁ _ _).1
    refine ⟨funext₂ fun g b => ?_, ⟨g₁, e ▸ g₂⟩, fun g q k => ?_⟩
    · rcases b with ⟨p, _ | k⟩
      exacts [(m₁ g p).1, (m₁ g p).2 k]
    · rw [m₂, e, ← apply_composition (h.1 S g₁)]
      exact congrArg (indicator_weighted_sum_circuit_complexity_encoding _ _ · _) (funext fun p => (m₁ _ _).2 k)
  · rintro ⟨rfl, ⟨g₁, g₂⟩, m⟩
    exact ⟨⟨g₁, fun g p => ⟨rfl, fun _ => rfl⟩⟩, g₂, fun g q k => (m g q k).trans (apply_composition (h.1 S g₁) _ _).symm⟩

lemma multiround_protocol_group.mono {G : (bool_vec T × Q → F) → Prop} {ν : (bool_vec T × Q → F) → bool_vec T × Q → bool_vec T × Q₂}
    (h : multiround_protocol_group s Kv G ν) (hs : s ≤ s') : multiround_protocol_group s' Kv G ν := ⟨h.1, frobenius_power_apply.mono h.2 hs⟩

omit [Val] in
lemma weight_bound_via_coloring {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → bool_vec T) {S : bool_vec T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : bool_vec T) :
    wt (fun p => indicator_weighted_sum_circuit_complexity_encoding S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  refine (card_le_card (t := univ.biUnion fun d => image (ν fun q => S (g - ι d, q))
    {q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d}) fun p hp => ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))
  obtain ⟨⟨g', q⟩, a, e⟩ := (apply_eq_one_iff_x h).1 (mem_filter.1 hp).2
  simp only [shift, Prod.mk.injEq] at e
  obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq (e.2 ▸ e.1)
  exact mem_biUnion.2 ⟨col p, mem_univ _, mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, a, congrArg col e.2⟩, e.2⟩⟩

end multiround_protocol_coloring
end
end entropy_decomposition_determinant.circuit_complexity_encoding
