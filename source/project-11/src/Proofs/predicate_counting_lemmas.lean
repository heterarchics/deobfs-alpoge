module

public import Proofs.decision_tree_computability

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def count_in_set {α : Type} [Fintype α] (p : α → Prop) : ℕ := #{x | p x}
lemma eq_card {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : count_in_set p = #{x | p x} := by
  unfold count_in_set; congr
lemma counting_of_eq_sum_indicator {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : count_in_set p = ∑ x, if p x then 1 else 0 := by
  rw [eq_card, card_filter]
lemma counting_of_eq_subtype_card {α : Type} [Fintype α] (p : α → Prop) [Fintype {x // p x}] : count_in_set p = card {x // p x} :=
  (Fintype.card_of_subtype _ (by simp)).symm
lemma counting_of_surjective_bound {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop} (f : β → α)
    (h : ∀ a, p a → ∃ b, q b ∧ f b = a) : count_in_set p ≤ count_in_set q :=
  card_le_card_of_surjOn f fun a ha => by simpa using h a (by simpa using ha)
@[simp] lemma counting_of_true_eq_card {α : Type} [Fintype α] : count_in_set (fun _ : α => True) = card α := by simp [count_in_set]
@[simp] lemma counting_of_false_eq_zero {α : Type} [Fintype α] : count_in_set (fun _ : α => False) = 0 := by simp [count_in_set]
lemma sum_elim_cases_bounded_approximation_arrays_2 {α β : Type} (x : α ⊕ β) : (∃ a, x = .inl a) ∨ ∃ b, x = .inr b := by cases x <;> simp

structure gate_structure where
  W : Type
  [choice_I2_lower_bound : Fintype W] [choice_alpha_exponential_bound : Zero W]
  good_point_structure_auxiliary_data_good_points : ∀ Λ : Type, ((Λ → W) → nnreal_weighted_index) → Prop
  multi_poly_index_map : ∀ {Λ Λ' f}, good_point_structure_auxiliary_data_good_points Λ f → ∀ r : Λ → Option Λ', good_point_structure_auxiliary_data_good_points Λ' fun a => f fun i => (r i).elim 0 a
  eq : ∀ {Λ} (i j : Λ), good_point_structure_auxiliary_data_good_points Λ fun a => ite_one_zero (a i = a j)
  card_le_pow_self : ∀ {Λ} (c : nnreal_weighted_index), c = 0 ∨ c = 1 → good_point_structure_auxiliary_data_good_points Λ fun _ => c
attribute [instance] gate_structure.choice_I2_lower_bound gate_structure.choice_alpha_exponential_bound
variable {𝓦 : gate_structure} {Λ Λ' ι V P J : Type} [Fintype V] {N N' : ℕ} {en : P → Bool → V} {n n' : P → ℕ}
  {g g' : (V → Λ → 𝓦.W) → nnreal_weighted_index}
lemma gate_structure.comp {f} (h : 𝓦.good_point_structure_auxiliary_data_good_points Λ f) (r : Λ → Λ') : 𝓦.good_point_structure_auxiliary_data_good_points Λ' fun a => f fun i => a (r i) :=
  𝓦.multi_poly_index_map h fun i => some (r i)

def map_2 (en : P → Bool → V) (k : P ⊕ V) (v : V) : Prop := k.elim (fun p => ∃ b, en p b = v) (· = v)
def circuit_decomposition_def (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (g : (V → Λ → 𝓦.W) → nnreal_weighted_index) : Prop :=
  ∃ (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C) (k : Θ → P ⊕ V) (h : C → V) (A : C → (Λ ⊕ Θ → 𝓦.W) → nnreal_weighted_index),
    card Θ + card C ≤ N ∧ (∀ p, count_in_set (k · = .inl p) ≤ n p) ∧ (∀ c, 𝓦.good_point_structure_auxiliary_data_good_points _ (A c)) ∧
    (∀ c x θ θ', (∀ t, map_2 en (k t) (h c) → θ t = θ' t) → A c (Sum.elim x θ) = A c (Sum.elim x θ')) ∧
    ∀ x, g x = ∑ θ : Θ → 𝓦.W, ∏ c, A c (Sum.elim (x (h c)) θ)

lemma circuit_decomposition_def.mono (h : circuit_decomposition_def N en n g) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : circuit_decomposition_def N' en n' g := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3⟩ := h
  exact ⟨Θ, C, _, _, k, h, A, h1.trans hc, fun p => (h2 p).trans (hn p), h3⟩
lemma circuit_decomposition_def.congr (h : circuit_decomposition_def N en n g) (e : ∀ x, g' x = g x) : circuit_decomposition_def N en n g' := by rwa [funext e]
lemma circuit_decomposition_def.finset_prod_x [Fintype ι] {g : ι → (V → Λ → 𝓦.W) → nnreal_weighted_index} {n : ι → P → ℕ} {N : ι → ℕ}
    (h : ∀ i, circuit_decomposition_def (N i) en (n i) (g i)) : circuit_decomposition_def (∑ i, N i) en (fun p => ∑ i, n i p) fun x => ∏ i, g i x := by
  choose Θ C choice_I2_lower_bound choice_alpha_exponential_bound k h A h1 h2 h3 h4 h5 using h
  have e : ∀ i (x : Λ → 𝓦.W) (θ : (Σ i, Θ i) → 𝓦.W), (fun j => Sum.elim x θ (Sum.map id (Sigma.mk i) j))
      = Sum.elim x fun t => θ ⟨i, t⟩ := fun i x θ => by ext (j | j) <;> rfl
  refine ⟨Σ i, Θ i, Σ i, C i, inferInstance, inferInstance, fun t => k t.1 t.2, fun t => h t.1 t.2,
    fun c y => A c.1 c.2 fun j => y (j.map id (Sigma.mk c.1)), ?_, fun p => ?_,
    fun c => gate_structure.comp (h3 _ _) _, fun v x θ θ' H => ?_, fun x => ?_⟩
  · simp only [Fintype.card_sigma, ← sum_add_distrib]; exact sum_le_sum fun i _ => h1 i
  · rw [counting_of_eq_sum_indicator, Fintype.sum_sigma]
    exact sum_le_sum fun i _ => counting_of_eq_sum_indicator (fun t => k i t = .inl p) ▸ h2 i p
  · simp only [e]; exact h4 _ _ _ _ _ fun t b => H ⟨_, t⟩ b
  · simp only [h5, ← sum_prod_distrib_sigma, e, Fintype.prod_sigma]
lemma circuit_decomposition_def.mul (h : circuit_decomposition_def N en n g) (h' : circuit_decomposition_def N' en n' g') :
    circuit_decomposition_def (N + N') en (fun p => n p + n' p) fun x => g x * g' x := by
  simpa using circuit_decomposition_def.finset_prod_x (ι := Bool) (g := fun b => cond b g g') (n := fun b => cond b n n')
    (N := fun b => cond b N N') (by rintro (_ | _); exacts [h', h])
lemma circuit_decomposition_def.implies_loc (v : V) {f : (Λ → 𝓦.W) → nnreal_weighted_index} (h : 𝓦.good_point_structure_auxiliary_data_good_points _ f) : circuit_decomposition_def 1 en n fun x => f (x v) :=
  ⟨Empty, Unit, inferInstance, inferInstance, Empty.elim, fun _ => v, fun _ w => f fun i => w (.inl i),
    by simp, by simp [count_in_set], fun _ => gate_structure.comp h _, fun _ _ _ _ _ => rfl, fun x => by simp⟩
lemma circuit_decomposition_def.sum_elim_bounded_approximation_arrays [Fintype Λ'] {g : (V → Λ ⊕ Λ' → 𝓦.W) → nnreal_weighted_index} (h : circuit_decomposition_def N en n g) (hm : Λ' → V) :
    circuit_decomposition_def (card Λ' + N) en n fun x => ∑ y : Λ' → 𝓦.W, g fun v => Sum.elim (x v) fun l => if hm l = v then y l else 0 := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Λ' ⊕ Θ, C, inferInstance, _, Sum.elim (fun l => .inr (hm l)) k, h, fun c w => A c (Sum.elim (Sum.elim
    (fun i => w (.inl i)) fun l => if hm l = h c then w (.inr (.inl l)) else 0) fun t => w (.inr (.inr t))),
    by simp; omega, fun p => le_trans (counting_of_surjective_bound Sum.inr (by simp)) (h2 p), fun c => ?_, fun c x θ θ' H => ?_, fun x => ?_⟩
  · convert 𝓦.multi_poly_index_map (Λ' := Λ ⊕ Λ' ⊕ Θ) (h3 c) (Sum.elim (Sum.elim (fun i => some (.inl i)) fun l => if hm l = h c then
      some (.inr (.inl l)) else none) fun t => some (.inr (.inr t))) using 3 with w
    ext ((i | l) | t) <;> simp; split_ifs <;> rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h4 c _ _ _ fun t => H (.inr t)]
    congr 3; ext l; split_ifs with e; exacts [H (.inl l) e, rfl]
  · simp only [h5, sum_split_sum_type_circuit_complexity_encoding_2]; rfl
lemma circuit_decomposition_def.split {P' : Type} [Fintype P'] {m : ℕ} {e : Bool → V} {n' : P' → ℕ}
    (h : circuit_decomposition_def N (fun _ : Unit => e) (fun _ => m) g) (hm : m ≤ ∑ p, n' p) : circuit_decomposition_def N (fun _ : P' => e) n' g := by
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ : Nonempty ({t // k t = .inl ()} ↪ Σ p, Fin (n' p)) := Function.Embedding.nonempty_of_card_le
    (by simpa [← counting_of_eq_subtype_card] using (h2 ()).trans hm)
  obtain ⟨k', a, b⟩ : ∃ k' : Θ → P' ⊕ V, (∀ t v, k t = .inr v → k' t = .inr v) ∧
      ∀ t e, k' t = .inl (f ⟨t, e⟩).1 := by
    choose k' hk using fun t => show ∃ u : P' ⊕ V, (∀ v, k t = .inr v → u = .inr v) ∧ ∀ e, u = .inl (f ⟨t, e⟩).1 by
      rcases sum_elim_cases_bounded_approximation_arrays_2 (k t) with ⟨_, e⟩ | ⟨v, e⟩
      exacts [⟨.inl (f ⟨t, e⟩).1, by simp [e], fun _ => rfl⟩, ⟨.inr v, by simp [e], by simp [e]⟩]
    exact ⟨k', fun t => (hk t).1, fun t => (hk t).2⟩
  refine ⟨Θ, C, _, _, k', h, A, h1, fun p => ?_, h3, fun c x θ θ' H => h4 _ _ _ _ fun t ht => H t ?_, h5⟩
  · refine le_trans (counting_of_surjective_bound (q := fun t => (f t).1 = p) Subtype.val fun t ht => ?_)
      (le_trans (card_le_card_of_injOn (t := univ.image (Sigma.mk p)) f (fun t ht => ?_)
      f.injective.injOn) (card_image_le.trans (by simp)))
    · rcases e : k t with _ | v
      · exact ⟨⟨t, e⟩, by simpa [b t e] using ht, rfl⟩
      · simp [a t v e] at ht
    · obtain rfl : (f t).1 = p := by simpa using ht
      simp
  · rcases e : k t with _ | v <;> rw [e] at ht
    exacts [b t e ▸ ht, a t v e ▸ ht]

def def_bounded_approximation_arrays_2 (𝓦 : gate_structure) (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (a b : J → V) : Prop :=
  ∀ (Λ : Type) (cl h_in_closure : J → Λ), circuit_decomposition_def N en n fun x : V → Λ → 𝓦.W => ite_one_zero (∀ j, x (a j) (cl j) = x (b j) (h_in_closure j))
variable {a b c : J → V} [Fintype J]
lemma def_bounded_approximation_arrays_2.mono (h : def_bounded_approximation_arrays_2 𝓦 N en n a b) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : def_bounded_approximation_arrays_2 𝓦 N' en n' a b :=
  fun _ _ _ => (h _ _ _).mono hc hn
lemma def_bounded_approximation_arrays_2.trans (h : def_bounded_approximation_arrays_2 𝓦 N en n a b) (h' : def_bounded_approximation_arrays_2 𝓦 N' en n' b c) :
    def_bounded_approximation_arrays_2 𝓦 (card J + (N + N')) en (fun p => n p + n' p) a c := fun Λ cl h_in_closure =>
  (((h _ (fun j => .inl (cl j)) .inr).mul (h' _ .inr fun j => .inl (h_in_closure j))).sum_elim_bounded_approximation_arrays b).congr fun x => by
    simp only [Sum.elim_inl, Sum.elim_inr, if_true, prop_to_field_indicator_mul]
    exact (sum_indicator_unique_exists (fun y h j => (h.1 j).trans (h.2 j)) fun h =>
      ⟨_, ⟨h, fun _ => rfl⟩, fun y h => funext h.2⟩).symm
lemma def_bounded_approximation_arrays_2.of_option (k : J → Option P) (hk : ∀ j, (k j).elim (a j = b j) fun p => ∃ o o', en p o = a j ∧ en p o' = b j) :
    def_bounded_approximation_arrays_2 𝓦 (3 * card J) en (fun p => count_in_set (k · = some p)) a b := fun Λ cl h_in_closure => by
  refine ⟨J, J × Bool, _, inferInstance, fun j => (k j).elim (.inr (a j)) .inl, fun c => cond c.2 a b c.1,
    fun c w => ite_one_zero (w (.inl (cond c.2 cl h_in_closure c.1)) = w (.inr c.1)), by simp; omega, fun p => le_of_eq ?_,
    fun c => 𝓦.eq .., fun c x θ θ' H => ?_, fun x => ?_⟩
  · congr! 2 with j; dsimp only; cases k j <;> simp
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [H]
    have := hk c.1
    rcases c with ⟨j, _ | _⟩ <;> dsimp only at * <;> generalize k j = o at * <;> cases o <;>
      simp only [map_2, Option.elim, Sum.elim_inl, Sum.elim_inr, cond] at * <;> grind
  · simp only [prod_ite_eq_ite_all, Prod.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond]
    exact (sum_indicator_unique_exists (fun y h j => (h j).2.trans (h j).1.symm) fun h =>
      ⟨_, fun j => ⟨rfl, h j⟩, fun y h => funext fun j => (h j).1.symm⟩).symm

def def_bounded_approximation_arrays_3 {U C : Type} [Fintype U] [Fintype C] {z : ℕ} (N : ℕ) (en : P → Bool → V) (n : P → ℕ)
    (g : (V → Λ → 𝓦.W) → nnreal_weighted_index) (cl : P × Fin z → U) (lv : V → U → Prop) (op : V → C → (Λ ⊕ U → 𝓦.W) → nnreal_weighted_index) : Prop :=
  (∀ v c, 𝓦.good_point_structure_auxiliary_data_good_points _ (op v c)) ∧ ∑ v, (count_in_set (lv v) + count_in_set (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : V → U → 𝓦.W, (∏ v, ite_one_zero (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * ite_one_zero (grothendieck_group en n fun v s => y v (cl s))

lemma circuit_decomposition_def.preimage_2 [Fintype P] {z Z : ℕ} (h : circuit_decomposition_def N en n g) (hn : ∀ p, n p ≤ z) (morphism_evaluation_at_points : N ≤ Z) :
    ∃ lv, ∃ op : V → Fin Z → _, def_bounded_approximation_arrays_3 (U := P × Fin z ⊕ Fin Z) (card V * N) en n g Sum.inl lv op := by
  haveI := Val.valuation_trivial
  obtain ⟨Θ, C, _, _, k, h, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ : Nonempty (Θ ↪ Fin Z) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f'⟩ : Nonempty (C ↪ Fin Z) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hr : ∀ t p, k t = .inl p → rank_in_subset (k · = .inl p) t < n p := fun t p e =>
    (rank_lt_card (S := (k · = .inl p)) e).trans_le (h2 p)
  choose e a1 a2 using fun t => show ∃ u : P × Fin z ⊕ Fin Z, (∀ v, k t = .inr v → u = .inr (f t)) ∧
      ∀ p (e : k t = .inl p), u = .inl (p, ⟨_, (hr t p e).trans_le (hn p)⟩) by
    rcases sum_elim_cases_bounded_approximation_arrays_2 (k t) with ⟨p, e⟩ | ⟨v, e⟩
    exacts [⟨.inl (p, ⟨_, (hr t p e).trans_le (hn p)⟩), by simp [e], fun _ h => by
      cases e.symm.trans h; rfl⟩, ⟨.inr (f t), by simp, by simp [e]⟩]
  have he : e.Injective := fun t t' H => by
    rcases b : k t with p | v <;> rcases b' : k t' with p' | v'
    · rw [a2 _ _ b, a2 _ _ b'] at H
      obtain ⟨rfl, H⟩ := Prod.ext_iff.1 (Sum.inl.inj H)
      exact rank_injective_circuit_complexity_encoding b b' (congrArg Fin.val H)
    · simp [a2 _ _ b, a1 _ _ b'] at H
    · simp [a1 _ _ b, a2 _ _ b'] at H
    · simpa [a1 _ _ b, a1 _ _ b'] using H
  let Q : V → _ → Prop := fun v s => ∃ t, e t = s ∧ map_2 en (k t) v
  refine ⟨Q, fun v => Function.extend f' (fun c w => if h c = v then A c fun j => w (j.map id e) else 1) 1,
    fun v c => ?_, sum_le_card_nsmul _ _ _ fun v _ => le_trans (add_le_add ?_ ?_) h1, fun x => ?_⟩
  · simp only [Function.extend_def]; split_ifs
    exacts [gate_structure.comp (h3 _) _, 𝓦.card_le_pow_self 1 (.inr rfl), 𝓦.card_le_pow_self 1 (.inr rfl)]
  · exact (counting_of_surjective_bound e fun u ⟨t, a, _⟩ => ⟨t, trivial, a⟩).trans_eq counting_of_true_eq_card
  · exact (counting_of_surjective_bound f' fun u hu => by_contra fun hh =>
      hu (Function.extend_apply' _ _ _ (by simpa using hh))).trans_eq counting_of_true_eq_card
  let Y : (Θ → 𝓦.W) → V → _ → 𝓦.W := fun θ v s => if Q v s then Function.extend e θ 0 s else 0
  have hY : ∀ θ t v, map_2 en (k t) v → Y θ v (e t) = θ t := fun θ t v b => by
    simp only [Y]; rw [if_pos ⟨t, rfl, b⟩, he.extend_apply]
  let boolean_component_weight : Θ → V := fun t => (k t).elim (en · true) id
  have zmod_to_int_lift : ∀ t, map_2 en (k t) (boolean_component_weight t) := fun t => by
    simp only [boolean_component_weight]; cases k t; exacts [⟨true, rfl⟩, rfl]
  rw [h5]
  refine Fintype.sum_of_injective Y (fun θ θ' h => funext fun t => by
    rw [← hY θ t _ (zmod_to_int_lift t), h, hY _ _ _ (zmod_to_int_lift t)]) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra kernel_nonzero
    have exponential_size_bound := prop_to_field_indicator_nonzero_implies_true (right_ne_zero_of_mul kernel_nonzero)
    have product_le_exponential := fun v => prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul kernel_nonzero) v (mem_univ v)))
    refine hy ⟨fun t => y (boolean_component_weight t) (e t), funext₂ fun v s => ?_⟩
    by_cases hQ : Q v s
    · obtain ⟨t, rfl, b⟩ := hQ
      rw [hY _ _ _ b]
      rcases q : k t with p | u <;> simp only [boolean_component_weight, q] at b ⊢
      · obtain ⟨_ | _, rfl⟩ := b
        exacts [a2 _ _ q ▸ (exponential_size_bound p _ (hr t p q)).symm, rfl]
      · cases b; rfl
    · simp only [Y, if_neg hQ]; exact (product_le_exponential v s hQ).symm
  · have exponential_size_bound : grothendieck_group en n fun v s => Y θ v (.inl s) := fun p j _ => by
      by_cases ht : ∃ t, e t = .inl (p, j)
      · obtain ⟨t, ht⟩ := ht
        rcases q : k t with p' | u
        · obtain rfl : p' = p := by simp [a2 _ _ q] at ht; exact ht.1
          simp only [← ht]; rw [hY, hY] <;> exact q ▸ ⟨_, rfl⟩
        · simp [a1 _ _ q] at ht
      · simp only [Y]; rw [if_neg, if_neg] <;> exact fun ⟨t, h, _⟩ => ht ⟨t, h⟩
    simp only [exponential_size_bound, prop_to_field_indicator_true, mul_one]
    rw [prod_congr rfl fun (v : V) _ => by
      rw [prop_to_field_indicator_iff (iff_true_intro fun s hs => by simp [Y, hs]), prop_to_field_indicator_true, one_mul], prod_comm]
    refine Fintype.prod_of_injective f' f'.injective _ _ (fun c hc => by
      simp [Function.extend_apply' _ _ _ hc]) fun c => ?_
    simp only [f'.injective.extend_apply, prod_ite_eq, mem_univ, if_true]
    rw [h4 c _ θ (fun t => Y θ (h c) (e t)) fun t b => (hY _ _ _ b).symm]
    congr 1; ext (j | j) <;> rfl
end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
