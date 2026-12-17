module

public import Proofs.bounded_approximation_arrays

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def counting_of_predicate {α : Type} [Fintype α] (p : α → Prop) : ℕ := #{x | p x}
lemma counting_of_eq_finset_card {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : counting_of_predicate p = #{x | p x} := by
  unfold counting_of_predicate; congr
lemma card_eq_sum_indicator {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    counting_of_predicate p = ∑ x, if p x then 1 else 0 := by
  rw [counting_of_eq_finset_card, card_filter]
lemma card_eq_subtype_card {α : Type} [Fintype α] (p : α → Prop) [Fintype {x // p x}] :
    counting_of_predicate p = card {x // p x} := by
  rw [counting_of_predicate, Fintype.card_of_subtype] <;> simp
lemma counting_of_surjective_bound {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop} (f : β → α)
    (h : ∀ a, p a → ∃ b, q b ∧ f b = a) : counting_of_predicate p ≤ counting_of_predicate q :=
  card_le_card_of_surjOn f fun a ha => by simpa using h a (by simpa using ha)
@[simp] lemma card_of_true {α : Type} [Fintype α] : counting_of_predicate (fun _ : α => True) = card α := by
  simp [counting_of_predicate]
@[simp] lemma card_of_false {α : Type} [Fintype α] : counting_of_predicate (fun _ : α => False) = 0 := by
  simp [counting_of_predicate]
lemma sum_elim_cases_bounded_approximation_arrays_3 {α β : Type} (x : α ⊕ β) : (∃ a, x = .inl a) ∨ ∃ b, x = .inr b := by
  cases x <;> simp

structure gate_structure where
  W : Type
  [i_two_ge_one : Fintype W] [alpha_plus_three_le_two_pow_i_two : Zero W]
  augmented_predicate : ∀ Λ : Type, ((Λ → W) → valuation_and_derivative_properties) → Prop
  reindex_2 : ∀ {Λ Λ' f}, augmented_predicate Λ f → ∀ r : Λ → Option Λ', augmented_predicate Λ' fun a => f fun i => (r i).elim 0 a
  eq : ∀ {Λ} (i j : Λ), augmented_predicate Λ fun a => of_submodule (a i = a j)
  c_of_sub_eval : ∀ {Λ} (c : valuation_and_derivative_properties), c = 0 ∨ c = 1 → augmented_predicate Λ fun _ => c
attribute [instance] gate_structure.i_two_ge_one gate_structure.alpha_plus_three_le_two_pow_i_two
variable {𝓦 : gate_structure} {Λ Λ' ι V P J : Type} [Fintype V] {N N' : ℕ} {en : P → Bool → V}
  {n n' : P → ℕ} {g g' : (V → Λ → 𝓦.W) → valuation_and_derivative_properties}
lemma gate_structure.comp {f} (h : 𝓦.augmented_predicate Λ f) (r : Λ → Λ') : 𝓦.augmented_predicate Λ' fun a => f fun i => a (r i) :=
  𝓦.reindex_2 h (some ∘ r)

def core_morphism_map (en : P → Bool → V) (k : P ⊕ V) (v : V) : Prop :=
  k.elim (fun p => ∃ b, en p b = v) (· = v)
def sum_product_decomposition_property (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (g : (V → Λ → 𝓦.W) → valuation_and_derivative_properties) : Prop :=
  ∃ (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C) (k : Θ → P ⊕ V) (h : C → V)
    (A : C → (Λ ⊕ Θ → 𝓦.W) → valuation_and_derivative_properties),
    card Θ + card C ≤ N ∧ (∀ p, counting_of_predicate (k · = .inl p) ≤ n p) ∧ (∀ c, 𝓦.augmented_predicate _ (A c)) ∧
    (∀ c x θ θ', (∀ t, core_morphism_map en (k t) (h c) → θ t = θ' t) →
      A c (Sum.elim x θ) = A c (Sum.elim x θ')) ∧
    ∀ x, g x = ∑ θ : Θ → 𝓦.W, ∏ c, A c (Sum.elim (x (h c)) θ)

lemma sum_product_decomposition_property.mono (h : sum_product_decomposition_property N en n g) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) : sum_product_decomposition_property N' en n' g :=
  let ⟨Θ, C, i, i', k, hh, A, h1, h2, h3⟩ := h
  ⟨Θ, C, i, i', k, hh, A, h1.trans hc, fun p => (h2 p).trans (hn p), h3⟩
lemma sum_product_decomposition_property.congr (h : sum_product_decomposition_property N en n g) (e : ∀ x, g' x = g x) : sum_product_decomposition_property N en n g' :=
  let ⟨Θ, C, i, i', k, hh, A, h1, h2, h3, h4, h5⟩ := h
  ⟨Θ, C, i, i', k, hh, A, h1, h2, h3, h4, fun x => (e x).trans (h5 x)⟩
lemma sum_product_decomposition_property.prod_finite [Fintype ι] {g : ι → (V → Λ → 𝓦.W) → valuation_and_derivative_properties} {n : ι → P → ℕ} {N : ι → ℕ}
    (h : ∀ i, sum_product_decomposition_property (N i) en (n i) (g i)) :
    sum_product_decomposition_property (∑ i, N i) en (fun p => ∑ i, n i p) fun x => ∏ i, g i x := by
  unfold sum_product_decomposition_property at h
  choose Θ C _ _ k hh A h1 h2 h3 h4 h5 using h
  refine ⟨Σ i, Θ i, Σ i, C i, inferInstance, inferInstance, fun t => k t.1 t.2,
    fun c => hh c.1 c.2, fun c a => A c.1 c.2 (a ∘ Sum.map id (Sigma.mk c.1)), ?_, fun p => ?_,
    fun c => gate_structure.comp (h3 c.1 c.2) _, fun c x θ θ' e => ?_, fun x => ?_⟩
  · simpa [← sum_add_distrib] using sum_le_sum fun i _ => h1 i
  · simp only [card_eq_sum_indicator, Fintype.sum_sigma] at h2 ⊢; exact sum_le_sum fun i _ => h2 i p
  · simp only [Sum.elim_comp_map, Function.comp_id]; exact h4 _ _ x _ _ fun t ht => e ⟨_, t⟩ ht
  · simp only [h5, Fintype.prod_sigma, ← sum_prod_distrib_sigma, Sum.elim_comp_map, Function.comp_id]; rfl
lemma sum_product_decomposition_property.mul (h : sum_product_decomposition_property N en n g) (h' : sum_product_decomposition_property N' en n' g') :
    sum_product_decomposition_property (N + N') en (fun p => n p + n' p) fun x => g x * g' x := by
  refine ((sum_product_decomposition_property.prod_finite (ι := Bool) (N := fun b => cond b N N') (n := fun b => cond b n n')
    (g := fun b => cond b g g') fun b => ?_).mono (by simp)
    fun p => by simp).congr fun x => by simp
  cases b; exacts [h', h]
lemma sum_product_decomposition_property.depends_on (v : V) {f : (Λ → 𝓦.W) → valuation_and_derivative_properties} (h : 𝓦.augmented_predicate _ f) : sum_product_decomposition_property 1 en n fun x => f (x v) := by
  exact ⟨Empty, Unit, inferInstance, inferInstance, nofun, fun _ => v, fun _ a => f (a ∘ .inl),
    by simp, fun p => by simp [counting_of_predicate], fun _ => gate_structure.comp h _, fun _ _ _ _ _ => rfl, fun x => by simp⟩
lemma sum_product_decomposition_property.sum_elim_extension [Fintype Λ'] {g : (V → Λ ⊕ Λ' → 𝓦.W) → valuation_and_derivative_properties} (h : sum_product_decomposition_property N en n g) (hm : Λ' → V) :
    sum_product_decomposition_property (card Λ' + N) en n fun x => ∑ y : Λ' → 𝓦.W,
      g fun v => Sum.elim (x v) fun l => if hm l = v then y l else 0 := by
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  let R (c : C) : (Λ ⊕ Λ') ⊕ Θ → Option (Λ ⊕ (Λ' ⊕ Θ)) := Sum.elim (Sum.elim (some ∘ .inl)
    fun l => if hm l = hh c then some (.inr (.inl l)) else none) (some ∘ .inr ∘ .inr)
  have hR (c x θ) : A c (fun i => (R c i).elim 0 (Sum.elim x θ)) =
      A c (Sum.elim (Sum.elim x fun l => if hm l = hh c then θ (.inl l) else 0) (θ ∘ .inr)) :=
    congrArg (A c) (funext fun i => by
      rcases i with (l | l) | t <;> simp [R] <;> split_ifs <;> rfl)
  refine ⟨Λ' ⊕ Θ, C, inferInstance, inferInstance, Sum.elim (fun l => .inr (hm l)) k, hh,
    fun c a => A c fun i => (R c i).elim 0 a, by simp; omega, fun p => ?_,
    fun c => 𝓦.reindex_2 (h3 c) (R c), fun c x θ θ' hθ => ?_, fun x => ?_⟩
  · exact (counting_of_surjective_bound Sum.inr fun t ht => by cases t <;> simp_all).trans (h2 p)
  · beta_reduce; rw [hR, hR, show (fun l => if hm l = hh c then θ (.inl l) else 0) =
      fun l => if hm l = hh c then θ' (.inl l) else 0 from funext fun l => by
        split_ifs with hl; exacts [hθ (.inl l) hl, rfl]]
    exact h4 c _ _ _ fun s hs => hθ (.inr s) hs
  · rw [sum_split_sum_type_circuit_complexity_encoding_2]; simp only [h5, hR, Sum.elim_inl, Sum.elim_comp_inr]
lemma sum_product_decomposition_property.split {P' : Type} [Fintype P'] {m : ℕ} {e : Bool → V} {n' : P' → ℕ}
    (h : sum_product_decomposition_property N (fun _ : Unit => e) (fun _ => m) g) (hm : m ≤ ∑ p, n' p) :
    sum_product_decomposition_property N (fun _ : P' => e) n' g := by
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := {t // k t = .inl ()})
    (β := Σ p, Fin (n' p)) (by simpa [← card_eq_subtype_card] using (h2 ()).trans hm)
  refine ⟨Θ, C, _, _, fun t => if ht : k t = .inl () then .inl (f ⟨t, ht⟩).1
    else .inr ((k t).elim (fun _ => e false) id), hh, A, h1, fun p => ?_, h3,
    fun c x θ θ' hθ => h4 c x θ θ' fun t ht => hθ t ?_, h5⟩
  on_goal 2 => cases h : k t <;> simpa [core_morphism_map, h] using ht
  refine (counting_of_surjective_bound (q := fun s : {t // k t = .inl ()} => (f s).1 = p) Subtype.val
    fun t ht => ?_).trans ?_
  · by_cases h : k t = .inl () <;> simp [h] at ht
    exact ⟨⟨t, h⟩, ht, rfl⟩
  · unfold counting_of_predicate
    refine (card_le_card_of_injOn f (t := univ.map ⟨Sigma.mk p, sigma_mk_injective⟩)
      (fun s hs => ?_) f.injective.injOn).trans (by simp)
    obtain rfl : (f s).1 = p := by simpa using hs
    exact mem_map.2 ⟨(f s).2, mem_univ _, rfl⟩

def indistinguishability (𝓦 : gate_structure) (N : ℕ) (en : P → Bool → V) (n : P → ℕ) (a b : J → V) : Prop :=
  ∀ (Λ : Type) (cl h_in_closure : J → Λ),
    sum_product_decomposition_property N en n fun x : V → Λ → 𝓦.W => of_submodule (∀ j, x (a j) (cl j) = x (b j) (h_in_closure j))
variable {a b c : J → V} [Fintype J]
lemma indistinguishability.mono (h : indistinguishability 𝓦 N en n a b) (hc : N ≤ N') (hn : ∀ p, n p ≤ n' p) :
    indistinguishability 𝓦 N' en n' a b :=
  fun Λ cl h_in_closure => (h Λ cl h_in_closure).mono hc hn
lemma indistinguishability.trans (h : indistinguishability 𝓦 N en n a b) (h' : indistinguishability 𝓦 N' en n' b c) :
    indistinguishability 𝓦 (card J + (N + N')) en (fun p => n p + n' p) a c := by
  intro Λ cl h_in_closure
  refine (((h (Λ ⊕ J) (.inl ∘ cl) .inr).mul (h' (Λ ⊕ J) .inr (.inl ∘ h_in_closure))).sum_elim_extension b).congr
    fun x => ?_
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, prop_to_field_indicator_mul]
  exact (sum_indicator_unique_exists (fun y hy j => (hy.1 j).trans (hy.2 j)) fun hp =>
    ⟨fun j => x (a j) (cl j), ⟨fun j => rfl, hp⟩, fun y hy => funext fun j => (hy.1 j).symm⟩).symm
lemma indistinguishability.twist_action (k : J → Option P)
    (hk : ∀ j, (k j).elim (a j = b j) fun p => ∃ o o', en p o = a j ∧ en p o' = b j) :
    indistinguishability 𝓦 (3 * card J) en (fun p => counting_of_predicate (k · = some p)) a b := by
  intro Λ cl h_in_closure
  refine ⟨J, J × Bool, inferInstance, inferInstance, fun j => (k j).elim (.inr (a j)) .inl,
    fun c => if c.2 then a c.1 else b c.1,
    fun c y => of_submodule (y (.inl (if c.2 then cl c.1 else h_in_closure c.1)) = y (.inr c.1)),
    by simp; omega,
    fun p => counting_of_surjective_bound id fun j hj => ⟨j, by cases h : k j <;> simp_all, rfl⟩, fun c => 𝓦.eq _ _,
    fun c x θ θ' hθ => ?_, fun x => ?_⟩
  · obtain ⟨j, o⟩ := c
    refine congrArg (fun w => of_submodule (x (if o then cl j else h_in_closure j) = w)) (hθ j ?_)
    beta_reduce
    cases h : k j <;> have := hk j <;>
      simp only [h, Option.elim_none, Option.elim_some] at this ⊢
    · cases o <;> simp [core_morphism_map, this]
    · obtain ⟨u, u', hu, hu'⟩ := this
      cases o; exacts [⟨u', hu'⟩, ⟨u, hu⟩]
  · simp only [Sum.elim_inl, Sum.elim_inr, indicator_prod_eq_forall]
    exact (sum_indicator_unique_exists (fun θ hθ j => (hθ (j, true)).trans (hθ (j, false)).symm) fun hp =>
      ⟨fun j => x (a j) (cl j), fun ⟨j, o⟩ => by cases o; exacts [(hp j).symm, rfl],
        fun θ hθ => funext fun j => (hθ (j, true)).symm⟩).symm

def decomposition_bounded_approximation_arrays {U C : Type} [Fintype U] [Fintype C] {z : ℕ} (N : ℕ) (en : P → Bool → V) (n : P → ℕ)
    (g : (V → Λ → 𝓦.W) → valuation_and_derivative_properties) (cl : P × Fin z → U) (lv : V → U → Prop)
    (op : V → C → (Λ ⊕ U → 𝓦.W) → valuation_and_derivative_properties) : Prop :=
  (∀ v c, 𝓦.augmented_predicate _ (op v c)) ∧ ∑ v, (counting_of_predicate (lv v) + counting_of_predicate (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : V → U → 𝓦.W, (∏ v, of_submodule (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * of_submodule (has_exp_sq2_growth en n fun v s => y v (cl s))

lemma sum_product_decomposition_property.combine_cases_map [Fintype P] {z Z : ℕ} (h : sum_product_decomposition_property N en n g) (hn : ∀ p, n p ≤ z) (one_point_weighted_sum_probabilistic_independence_bounds : N ≤ Z) :
    ∃ lv, ∃ op : V → Fin Z → _,
      decomposition_bounded_approximation_arrays (U := P × Fin z ⊕ Fin Z) (card V * N) en n g Sum.inl lv op := by
  haveI : Val := Val.sub_base_case
  obtain ⟨Θ, C, _, _, k, hh, A, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Θ) (β := Fin Z) (by simp; omega)
  obtain ⟨f'⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Fin Z) (by simp; omega)
  have hr (t p) (ht : k t = .inl p) : rank_in_subset (k · = .inl p) t < n p :=
    (enumeration_index_lt_card (S := (k · = .inl p)) ht).trans_le (h2 p)
  let e (t : Θ) : P × Fin z ⊕ Fin Z := (k t).elim (fun p =>
    if h : rank_in_subset (k · = .inl p) t < n p then .inl (p, ⟨_, h.trans_le (hn p)⟩) else .inr (f t))
    fun _ => .inr (f t)
  have he : e.Injective := fun t t' h => by
    rcases ht : k t with p | p <;> rcases ht' : k t' with q | q <;>
      simp [e, ht, ht', hr] at h
    · obtain ⟨rfl, h⟩ := h; exact enumeration_index_injective (S := (k · = .inl p)) ht ht' h
    · exact h
  let ho t := (k t).elim (en · true) id
  have h_tau_eq (t) : core_morphism_map en (k t) (ho t) := by
    cases h : k t <;> simp [core_morphism_map, ho, h]
  let lv v s := ∃ t, e t = s ∧ core_morphism_map en (k t) v
  let Y (θ : Θ → 𝓦.W) v s := if lv v s then Function.extend e θ 0 s else 0
  have h_r_bound_le_qy (θ t v) (hi : core_morphism_map en (k t) v) : Y θ v (e t) = θ t :=
    (if_pos (show lv v (e t) from ⟨t, rfl, hi⟩)).trans (he.extend_apply ..)
  let op (v : V) := Function.extend f' (fun c => if hh c = v then fun a => A c (a ∘ Sum.map id e)
    else fun _ => 1) fun _ _ => (1 : valuation_and_derivative_properties)
  refine ⟨lv, op, fun v c' => ?_, (sum_le_card_nsmul univ _ N fun v _ => ?_).trans (by simp),
    fun x => ?_⟩
  · simp only [op, Function.extend_def]
    split_ifs <;> first | exact 𝓦.c_of_sub_eval 1 (.inr rfl) | exact gate_structure.comp (h3 _) (Sum.map id e)
  · refine (add_le_add (counting_of_surjective_bound e (q := fun _ => True) fun s ⟨t, hs, _⟩ => ⟨t, trivial, hs⟩)
      (counting_of_surjective_bound f' (q := fun _ => True) fun c' hc => ?_)).trans (by simpa using h1)
    simp only [op, Function.extend_def] at hc
    split_ifs at hc with h <;> first | exact ⟨_, trivial, h.choose_spec⟩ | exact (hc rfl).elim
  rw [h5]
  refine Fintype.sum_of_injective Y (fun θ θ' h => funext fun t => by
    simpa only [h_r_bound_le_qy _ _ _ (h_tau_eq t)] using congrFun (congrFun h (ho t)) (e t)) _ _
    (fun y hy => ?_) fun θ => ?_
  · by_contra kernel_nonzero_2
    have hG : has_exp_sq2_growth en n fun v s => y v (Sum.inl s) :=
      prop_to_field_indicator_nonzero_implies_true (K := valuation_and_derivative_properties) fun h0 => kernel_nonzero_2 (mul_eq_zero_of_right _ h0)
    refine hy ⟨fun t => y (ho t) (e t), funext fun v => funext fun s => ?_⟩
    by_cases hs : lv v s
    · obtain ⟨t, rfl, hi⟩ := hs
      rw [h_r_bound_le_qy _ _ _ hi]
      rcases h : k t with p | p <;> simp only [core_morphism_map, ho, h, Sum.elim_inl,
        Sum.elim_inr, id] at hi ⊢
      · obtain ⟨_ | _, rfl⟩ := hi <;> simp only [e, h, Sum.elim_inl, dif_pos (hr _ _ h)]
        exact (hG p _ (hr _ _ h)).symm
      · rw [hi]
    · exact (if_neg hs).trans (prop_to_field_indicator_nonzero_implies_true (p := ∀ u, ¬ lv v u → y v u = 0) (K := valuation_and_derivative_properties) (fun h0 =>
        kernel_nonzero_2 (mul_eq_zero_of_left (prod_eq_zero (mem_univ v) (by rw [h0, zero_mul])) _)) s hs).symm
  · have hG : has_exp_sq2_growth en n fun v s => Y θ v (Sum.inl s) := fun p j _ => by
      refine if_congr ⟨fun ⟨t, h, _⟩ => ⟨t, h, ?_⟩, fun ⟨t, h, _⟩ => ⟨t, h, ?_⟩⟩ rfl rfl <;>
        cases ht : k t <;> simp [e, ht, hr] at h <;> simp [core_morphism_map, ht, h]
    have hD (v) : (of_submodule (∀ u, ¬ lv v u → Y θ v u = 0) : valuation_and_derivative_properties) = 1 := positive_eq_one fun u hu => if_neg hu
    simp only [positive_eq_one hG, hD, mul_one, one_mul, op]; rw [prod_comm]
    refine Fintype.prod_of_injective f' f'.injective _ _
      (fun c' hc => prod_eq_one fun v _ => by simp only [Function.extend_apply' _ _ _ hc])
      fun c => ?_
    simp only [f'.injective.extend_apply, ite_apply, Fintype.prod_ite_eq,
      Sum.elim_comp_map, Function.comp_id]
    exact h4 c _ θ _ fun t ht => (h_r_bound_le_qy θ t _ ht).symm
end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
