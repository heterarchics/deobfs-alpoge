module

public import Proofs.counting_decomposition_witness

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
variable [Val]
variable {ι κ : Type} {s s' : ℕ}

lemma low_degree_composition_bound {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, depends_on_single_coord (g · k)) (Φ : (K → F) → nnreal_weighted_index)
    (hΦ : ∀ x, is_sign_type_value (Φ x) := by tactic_2) : expressible_by_small_circuit (8 * 2 ^ card K) fun x => Φ (g x) := (finite_function_low_complexity K Φ hΦ).comp hg
lemma agreement_indicator_degree_bound {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, depends_on_single_coord (f · k)) (hg : ∀ k, depends_on_single_coord (g · k)) :
    expressible_by_small_circuit (card K) fun x => is_unit_of_is_unit_submodule (f x = g x) :=
  (measurable_forall fun k => measurable_ternary_op (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp) fun x => by
    simp only [funext_iff]
lemma encode_fin_succ_decompose {n} (c : Fin (n + 1) → F) : fin_function_fin_equiv_combinatorics c = (c 0).val + 2 * fin_function_fin_equiv_combinatorics fun i => c i.succ := by
  simp only [encode_eq_sum, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
  congr 1; exact sum_congr rfl fun i _ => by ring
lemma encode_injective_circuit_complexity_encoding_2 {n k} {a : Fin n → F} (h : fin_function_fin_equiv_combinatorics a = k) : a = inv_fun_decode n k :=
  encode_injective_combinatorics (by rw [encode_decode_roundtrip_combinatorics (h ▸ encode_lt_two_pow a), h])

lemma encode_add_constraint (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, depends_on_single_coord (a · i)) → (∀ i, depends_on_single_coord (b · i)) → (∀ i, depends_on_single_coord (c · i)) → depends_on_single_coord ci →
    expressible_by_small_circuit (257 * n + 1) fun x => is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (c x) = fin_function_fin_equiv_combinatorics (a x) + fin_function_fin_equiv_combinatorics (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => measurable_congr_circuit_complexity_encoding (measurable_ternary_op hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [encode_eq_sum]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : depends_on_single_coord fun x : ι ⊕ Unit → F => x (.inr ()) := depends_on_single_coord.block_to_move _
    refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (low_degree_composition_bound (K := Fin 5) (g := fun x => ![a (fun j => x (.inl j)) 0,
      b (fun j => x (.inl j)) 0, c (fun j => x (.inl j)) 0, ci fun j => x (.inl j), x (.inr ())]) (fun k => by
        fin_cases k
        exacts [(ha 0).multi_poly_index_map Sum.inl, (hb 0).multi_poly_index_map Sum.inl, (hc 0).multi_poly_index_map Sum.inl, hi.multi_poly_index_map Sum.inl, v])
      fun w => is_unit_of_is_unit_submodule ((w 2).val + 2 * (w 4).val = (w 0).val + (w 1).val + (w 3).val))
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (c := fun x i => c (fun j => x (.inl j)) i.succ) (fun i => (ha _).multi_poly_index_map Sum.inl)
        (fun i => (hb _).multi_poly_index_map Sum.inl) (fun i => (hc _).multi_poly_index_map Sum.inl) v))
      (fun x _ => a x 0 * b x 0 + a x 0 * ci x + b x 0 * ci x) fun x u => ?_) (by simp; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, encode_fin_succ_decompose (a x), encode_fin_succ_decompose (b x), encode_fin_succ_decompose (c x), funext_iff,
      Unique.forall_iff]
    simp
    generalize (fin_function_fin_equiv_combinatorics fun i => a x i.succ) = A, (fin_function_fin_equiv_combinatorics fun i => b x i.succ) = B, (fin_function_fin_equiv_combinatorics fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, ci x = i, u () = y, c x 0 = z
    have k : ∀ p q i y : F, y = p * q + p * i + q * i ↔ y.val = (p.val + q.val + i.val) / 2 := by decide
    have := ZMod.val_lt z
    rw [k]; omega

lemma encode_sum_constraint [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, depends_on_single_coord (a · j i)) (ho : ∀ i, depends_on_single_coord (o · i)) :
    expressible_by_small_circuit (300 * (card J + 1) * (w + 1)) fun x => is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (o x) = ∑ j, fin_function_fin_equiv_combinatorics (a x j)) := by
  have key : ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin w → F) (o : (ι → F) → Fin w → F),
      (∀ j i, depends_on_single_coord (a · j i)) → (∀ i, depends_on_single_coord (o · i)) →
      expressible_by_small_circuit (300 * (#S + 1) * (w + 1)) fun x => is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (o x) = ∑ j ∈ S, fin_function_fin_equiv_combinatorics (a x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun ι _ a o ha ho => (encode_add_constraint w ho ho ho (depends_on_single_coord.const 0)).mono (by simp; omega) fun x =>
        prop_to_field_indicator_iff (by simp)
    | insert j S hj ih =>
      intro ι _ a o ha ho
      refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (ih (ι ⊕ Fin w) (fun x => a fun i => x (.inl i)) (fun x i => x (.inr i))
        (fun j i => (ha j i).multi_poly_index_map Sum.inl) fun i => depends_on_single_coord.block_to_move _) (encode_add_constraint w (fun i => (ha j i).multi_poly_index_map Sum.inl)
        (fun i => depends_on_single_coord.block_to_move (.inr i)) (fun i => (ho i).multi_poly_index_map Sum.inl) (depends_on_single_coord.const 0)))
        (fun x => inv_fun_decode w (∑ j ∈ S, fin_function_fin_equiv_combinatorics (a x j))) fun x u => ?_) (by simp [hj]; nlinarith)
      simp only [Sum.elim_inl, Sum.elim_inr, sum_insert hj, ZMod.val_zero, add_zero]
      refine ⟨fun h => ⟨encode_injective_circuit_complexity_encoding_2 h.1, by rw [h.2, h.1]⟩, fun h => ?_⟩
      have := encode_lt_two_pow (o x)
      have e : fin_function_fin_equiv_combinatorics u = _ := h.1 ▸ encode_decode_roundtrip_combinatorics (by omega)
      exact ⟨e, by rw [h.2, ← e]⟩
  exact key univ ι a o ha ho

def pad_to_width {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma pad_preserves_encoding {n w} (h : n ≤ w) (a : Fin n → F) : fin_function_fin_equiv_combinatorics (pad_to_width w a) = fin_function_fin_equiv_combinatorics a := by
  rw [encode_eq_sum, encode_eq_sum, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← sum_subset (range_mono h) fun i _ hi => by simp at hi; simp [pad_to_width, hi.not_gt]]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [pad_to_width, this, this.trans_le h]
lemma pad_preserves_polynomial_bound [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, depends_on_single_coord (a · i)) (i) :
    depends_on_single_coord fun x => pad_to_width w (a x) i := depends_on_single_coord.depends_on_single_coord_if (fun _ => h _) fun _ => depends_on_single_coord.const _

lemma encode_group_function_constraint {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (boolean_component_weight : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : expressible_by_small_circuit s fun x : ι ⊕ G × Fin w → F => is_unit_of_is_unit_submodule (∀ g, fin_function_fin_equiv_combinatorics (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : expressible_by_small_circuit s' fun x : ι ⊕ G × Fin w → F => is_unit_of_is_unit_submodule (p (fun i => x (.inl i)) fun g => fin_function_fin_equiv_combinatorics fun i => x (.inr (g, i)))) :
    expressible_by_small_circuit (card G * w + (s + s')) fun x => is_unit_of_is_unit_submodule (p x (v x)) := by
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and h h') (fun x k => inv_fun_decode w (v x k.1) k.2) fun x u => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨funext fun k => congrFun (encode_injective_circuit_complexity_encoding_2 (h.1 k.1)) k.2, by simpa only [h.1] using h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simpa only [encode_decode_roundtrip_combinatorics (boolean_component_weight ..), implies_true, true_and] using h

lemma encode_function_composition_constraint [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, depends_on_single_coord (a · j k)) (ho : ∀ j k, depends_on_single_coord (o · j k))
    (hg : ∀ j k, depends_on_single_coord (g · j k)) : expressible_by_small_circuit (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => is_unit_of_is_unit_submodule (∀ j, o x j = g x (a x j)) := by
  refine (tag_value_consistency_decidable_in_bounded_steps ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id) (fun x => Sum.elim (o x) (g x))
    (by simpa) (by rintro (j | j) k; exacts [ha _ _, depends_on_single_coord.const _])
    (by rintro (j | j) k; exacts [ho _ _, hg _ _])).mono (by simp) fun x => prop_to_field_indicator_iff
    ⟨fun H j => H (.inl j) (.inr _) rfl, fun H => ?_⟩
  rintro (j | j) (j' | j') e <;> simp at e ⊢ <;> simp [H, e]

lemma encode_counting_constraint {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F} (ha : ∀ j, depends_on_single_coord (act · j))
    (left_kernel_of_one_minus_eps : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    expressible_by_small_circuit (20 * (card J + 1) * (w + 1)) fun x => is_unit_of_is_unit_submodule (norm_ratio_bound_special (act x · = 1) (card J) ≤ n) := by
  have v : ∀ t, depends_on_single_coord fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
  have hc : ∀ (p : J → Prop) t, fin_function_fin_equiv_combinatorics (inv_fun_decode (w + 1) (norm_ratio_bound_special p t)) = norm_ratio_bound_special p t := fun p t =>
    encode_decode_roundtrip_combinatorics ((card_le_univ _).trans_lt left_kernel_of_one_minus_eps)
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (indexed_counting_witness (fun j => (ha j).multi_poly_index_map Sum.inl) fun t k => v (t, k))
    (circuit_complexity_encoding.h_sum_indicator_eq.lexicographic_order_comparison (w + 1) (fun k => v (.last _, k)) (fun k => depends_on_single_coord.const (inv_fun_decode (w + 1) n k))
      (depends_on_single_coord.const 1) (depends_on_single_coord.const 1))) (fun x p => inv_fun_decode (w + 1) (norm_ratio_bound_special (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, true_iff, encode_decode_roundtrip_combinatorics hn, ← le_iff_lt_or_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (encode_injective_combinatorics ((h.1 p.1).trans (hc _ _).symm)) p.2,
    (h.1 (.last _)).ge.trans h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc (act x · = 1) t, (hc (act x · = 1) _).le.trans h⟩

lemma encode_quadruple_predicate {ι : Type} {a b c e : (ι → F) → F} (ha : depends_on_single_coord a) (hb : depends_on_single_coord b) (hc : depends_on_single_coord c) (he : depends_on_single_coord e)
    (p : F → F → F → F → Prop) : expressible_by_small_circuit 128 fun x => is_unit_of_is_unit_submodule (p (a x) (b x) (c x) (e x)) :=
  low_degree_composition_bound (K := Bool × Bool) (g := fun x k => cond k.1 (cond k.2 (a x) (b x)) (cond k.2 (c x) (e x)))
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun u => is_unit_of_is_unit_submodule (p (u (true, true)) (u (true, false)) (u (false, true))
      (u (false, false)))
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma sectional_congruence (h : ∀ j, S j → v j = v' j) : nth_element S v = nth_element S v' := funext fun i => by
  unfold nth_element; split_ifs with q
  exacts [h _ q.choose_spec.1, rfl]
lemma sectional_currying {K : Type} (v : J → K → F) (i k) : nth_element S v i k = nth_element S (v · k) i := by
  unfold nth_element; split_ifs <;> rfl
lemma bool_to_field_eq_one_iff_circuit_complexity_encoding_3 {p : Prop} : (is_unit_of_is_unit_submodule p : F) = 1 ↔ p := by by_cases p <;> simp [*]
end
lemma extend_injective_iff_circuit_complexity_encoding_2 {α β : Type} (s : α ↪ β) (f g : α → F) : (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔
    ∀ a, f a = g a := by rw [← funext_iff, (Function.extend_injective s.injective 0).eq_iff, funext_iff]
lemma extend_preserves_finite_rank {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    depends_on_single_coord fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := depends_on_single_coord.depends_on_single_coord_if (fun _ => .block_to_move _) fun _ => .const _

lemma complexity_add_two_via_sum_elim {D : Type} {Φ : (D ⊕ ι → F) → nnreal_weighted_index} (h : expressible_by_small_circuit s Φ) (d : D → F) :
    expressible_by_small_circuit (s + 2) fun x => Φ (Sum.elim d x) := by
  have z : depends_on_single_coord fun x : ι ⊕ Unit → F => x (.inr ()) := depends_on_single_coord.block_to_move _
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim ((measurable_ternary_op z z z fun a _ _ => a = 0).mul (h.comp
    (g := fun x => Sum.elim d fun i => x (.inl i)) ?_))) (by simp; omega)) fun x => ?_
  · rintro (i | i); exacts [depends_on_single_coord.const _, depends_on_single_coord.block_to_move _]
  · simpa [funext_iff, Unique.forall_iff] using (sum_ite_eq_right (0 : Unit → F) fun _ => Φ (Sum.elim d x)).symm

lemma polynomial_le_exponential_eventually (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt (2 * a) (r := 2) one_lt_two).eventually_lt_const one_pos
  obtain ⟨b₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨b₀ + κ + 2, fun b hb => ?_⟩
  have := (div_lt_one (by positivity)).1 (h b (by omega))
  refine le_trans ?_ (by exact_mod_cast this.le : b ^ (2 * a) ≤ 2 ^ b)
  rw [pow_mul]; gcongr; nlinarith [(by omega : κ + 2 ≤ b)]

lemma complexity_if_then_else_circuit_complexity_encoding {Φ Ψ : (ι → F) → nnreal_weighted_index} {b : (ι → F) → F} (hb : depends_on_single_coord b) (h : expressible_by_small_circuit s Φ) (h' : expressible_by_small_circuit s' Ψ) :
    expressible_by_small_circuit (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x :=
  measurable_congr_circuit_complexity_encoding ((support_restriction_preserves_condition _ _ _ _ hb h).mul (support_restriction_preserves_condition _ _ _ _ (hb.map fun a => is_unit_of_is_unit_submodule (a ≠ 1)) h')) fun x => by
    by_cases q : b x = 1 <;> simp [q]

lemma ite_eq_conditional_conjunction (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then is_unit_of_is_unit_submodule p else is_unit_of_is_unit_submodule q : nnreal_weighted_index) = is_unit_of_is_unit_submodule ((c → p) ∧ (¬ c → q)) := by by_cases c <;> simp [*]
lemma complexity_from_bounded_degree {A : ℕ} {Φ : (ι → F) → nnreal_weighted_index} (h : depends_on_finitely_many_coords A Φ) (hΦ : ∀ x, is_sign_type_value (Φ x) := by tactic_2) :
    expressible_by_small_circuit (8 * 2 ^ A) Φ := by
  obtain ⟨s, a, b⟩ := h
  exact degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (low_degree_composition_bound (K := s) (fun k => .block_to_move k.1)
    (fun u => Φ fun i => if h : i ∈ s then u ⟨i, h⟩ else 0) fun _ => hΦ _)
    fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)
lemma sum_reindex_via_embedding {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → nnreal_weighted_index) :
    ∑ y, is_unit_of_is_unit_submodule (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) :=
  (Fintype.sum_of_injective _ (Function.extend_injective e.injective 0) _ _ (fun y h => by
    rw [indicator_of_false fun z => h ⟨y ∘ e, funext fun p => ?_⟩, zero_mul]
    by_cases q : ∃ a, e a = p
    exacts [by obtain ⟨a, rfl⟩ := q; exact e.injective.extend_apply .., (Function.extend_apply' _ _ _ q).trans (z p q).symm])
    fun y => by rw [prop_to_field_indicator_unfold, if_pos, one_mul]; exact fun p q => Function.extend_apply' _ _ _ q).symm

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def log_cubed_bound (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_decompose_sum_type_circuit_complexity_encoding_2 {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → nnreal_weighted_index) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := sum_split_sum_type_circuit_complexity_encoding_2 f
lemma field_element_is_zero_or_one (a : F) : a = 0 ∨ a = 1 := by revert a; decide

end
end entropy_decomposition_determinant.circuit_complexity_encoding
