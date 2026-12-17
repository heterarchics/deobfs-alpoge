module

public import Proofs.lex_ordering_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

lemma field_element_equality_decoding (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, depends_on_single_coord (a · i)) → (∀ i, depends_on_single_coord (b · i)) → (∀ i, depends_on_single_coord (c · i)) → depends_on_single_coord ci →
    expressible_by_small_circuit (6 * n + 1) fun x => of_submodule (fin_function_fin_equiv_combinatorics (c x) = fin_function_fin_equiv_combinatorics (a x) + fin_function_fin_equiv_combinatorics (b x) + (ci x).val) := by
  induction n with
  | zero =>
    exact fun _ _ _ hi => (measurable_ternary_op hi hi hi fun i _ _ => 0 = i.val).mono le_rfl fun x => by
      simp [encode_eq_sum]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, depends_on_single_coord fun x : ι ⊕ Bool → F => x (Sum.inr t) := fun t => depends_on_single_coord.block_to_move _
    refine (((((measurable_ternary_op (v false) ((ha 0).reindex_2 Sum.inl) ((hb 0).reindex_2 Sum.inl)
      fun y p q => y = p + q).and_complexity
      (measurable_ternary_op (v false) (v true) ((ha 0).reindex_2 Sum.inl) fun y z p => y = 0 → z = p)).and_complexity
      ((measurable_ternary_op (v false) (v true) (hi.reindex_2 Sum.inl) fun y z i => y = 1 → z = i).and_complexity
      (measurable_ternary_op ((hc 0).reindex_2 Sum.inl) (v false) (hi.reindex_2 Sum.inl) fun r y i => r = y + i))).and_complexity
      (ih (fun i => (ha i.succ).reindex_2 Sum.inl) (fun i => (hb i.succ).reindex_2 Sum.inl)
        (fun i => (hc i.succ).reindex_2 Sum.inl) (v true))).elim
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0))
      fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ d : Fin (n + 1) → F, fin_function_fin_equiv_combinatorics d = (d 0).val + 2 * fin_function_fin_equiv_combinatorics fun i => d i.succ := fun d => by
      rw [encode_eq_sum, encode_eq_sum, Fin.sum_univ_succ, mul_sum]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool,
      cond]
    generalize (fin_function_fin_equiv_combinatorics fun i => a x i.succ) = A, (fin_function_fin_equiv_combinatorics fun i => b x i.succ) = B,
      (fin_function_fin_equiv_combinatorics fun i => c x i.succ) = C, a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y,
      u true = z
    have k : ∀ p q i y z r : F, ((y = p + q ∧ (y = 0 → z = p)) ∧ (y = 1 → z = i) ∧ r = y + i) ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r = p + q + i := by decide
    have degree_formula_local_embedding_approximation : ∀ p q i : F,
        (if p = q then p else i).val * 2 + (p + q + i).val = p.val + q.val + i.val := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    rw [h.2, ← (ZMod.val_injective _).eq_iff]
    have := degree_formula_local_embedding_approximation p q i; have := ZMod.val_lt r; have := ZMod.val_lt (p + q + i)
    omega

def product_bound_theta_110 {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ :=
  #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma count_predicate_full_range {J : Type} [Fintype J] (S : J → Prop) : product_bound_theta_110 S (card J) = #{j | S j} := by
  simp [product_bound_theta_110]

private lemma count_predicate_succ_step {J : Type} [Fintype J] (S : J → Prop) (t : Fin (card J)) :
    product_bound_theta_110 S (t + 1) = product_bound_theta_110 S t + if S ((Fintype.equivFin J).symm t) then 1 else 0 := by
  simp only [product_bound_theta_110, card_filter]
  rw [← Fintype.sum_ite_eq' ((Fintype.equivFin J).symm t) fun j => if S j then 1 else 0,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.eq_symm_apply, Fin.ext_iff]
  by_cases hS : S j <;> simp only [hS, true_and, false_and, ite_false] <;> split_ifs <;> omega

lemma field_element_count_encoding {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, depends_on_single_coord (act · j))
    (hr : ∀ t k, depends_on_single_coord (r · t k)) :
    expressible_by_small_circuit ((card J + 1) * (6 * w + 1)) fun x =>
      of_submodule (∀ t, fin_function_fin_equiv_combinatorics (r x t) = product_bound_theta_110 (act x · = 1) t) := by
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (conjunction_measure_additive (field_element_equality_decoding w (fun _ => depends_on_single_coord.const 0) (fun _ => depends_on_single_coord.const 0) (hr 0)
    (depends_on_single_coord.const 0)) (universal_quantifier_measure_bound fun t : Fin (card J) => field_element_equality_decoding w (hr t.castSucc) (fun _ => depends_on_single_coord.const 0)
      (hr t.succ) (ha ((Fintype.equivFin J).symm t)))) fun x => prop_to_field_indicator_iff ?_)
    (by simp only [Fintype.card_fin]; nlinarith)
  have n0 : ∀ m, fin_function_fin_equiv_combinatorics (fun _ : Fin m => (0 : F)) = 0 := fun m => by simp [encode_eq_sum]
  have boolean_component_weight : ∀ a : F, a.val = if a = 1 then 1 else 0 := by decide
  simp only [n0, ZMod.val_zero, add_zero]
  have c0 : product_bound_theta_110 (act x · = 1) 0 = 0 := by simp [product_bound_theta_110]
  constructor
  · exact fun h => ⟨(h 0).trans c0, fun t => by
      rw [h, h, Fin.val_succ, count_predicate_succ_step, Fin.val_castSucc, boolean_component_weight]; split_ifs <;> rfl⟩
  · rintro ⟨h0, h⟩ t
    induction t using Fin.induction with
    | zero => rw [h0]; exact c0.symm
    | succ t ih => rw [h t, ih, Fin.val_succ, count_predicate_succ_step, boolean_component_weight, Fin.val_castSucc]; split_ifs <;> rfl

lemma sum_over_consistent_maps_decomposition {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → valuation_and_derivative_properties) :
    ∑ u : J → V, of_submodule ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) *
      G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose n hn using h
  symm
  refine Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j))
    (fun a b e => funext fun a' => ?_)
    _ _ (fun u hu => ?_) fun a => ?_
  · simpa [hn] using congrFun e (n a')
  · rw [negative_eq_zero, zero_mul]
    rintro ⟨h1, h2⟩
    refine hu ⟨fun a => u (n a), funext fun j => ?_⟩
    rcases hj : nm j with i | a
    · simp [hj, h2 j i hj]
    · simp [hj, h1 _ _ ((hn a).trans hj.symm)]
  · rw [positive_eq_one, one_mul]
    exact ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩

private lemma low_complexity_function_decomposition {ι : Type} {s : ℕ} {Φ : (ι → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit_val s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A)
      (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : valuation_and_derivative_properties) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (Sum.inl t),
    fun c => (rel c).elim id fun p => Empty.elim p.1,
    h1, h2, fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | ⟨t, _⟩
  · rfl
  · exact Empty.elim t

private lemma low_complexity_decomposition_with_index_set {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit_val s Φ)
    (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A)
      (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : valuation_and_derivative_properties) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := low_complexity_function_decomposition h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hf : ∀ o, Function.invFun f (f o) = o := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun p => p.2.elim (Sum.inr (Function.invFun e p.1)) fun t =>
      (Function.invFun f p.1).elim (Sum.inr (Sum.inr ())) fun c => (arg c t).map id Sum.inl,
    fun c => if c ∈ Set.range f then
      (Function.invFun f c).elim (fun v => if v 0 = 0 then 1 else 0) rel
      else fun _ => 1, by simp; omega,
    fun a => ⟨(e a, none), by simp [Function.leftInverse_invFun e.injective a]⟩, fun x => ?_⟩
  rw [h3, sum_split_sum_type_circuit_complexity_encoding_2]
  refine sum_congr rfl fun a _ =>
    Eq.trans ?_ (Fintype.sum_eq_single (fun _ => 0) fun b hb => ?_).symm
  · rw [← prod_subset (subset_univ (univ.map f)) fun c _ hc => ?_, prod_map, Fintype.prod_option]
    · simp [hf, Sum.elim_map]
    · have : c ∉ Set.range f := by simpa using hc
      simp [this]
  · have : b () ≠ 0 := fun h => hb (funext fun _ => h)
    exact prod_eq_zero (mem_univ (f none)) (by simp [hf, this])

private lemma code_injectivity_iff_consistency {G Q P A K : Type} (code : (G × P) ⊕ A ↪ (K → F)) (nm : G × Q → (G × P) ⊕ A)
    (u : G × Q → F) (x : G × P → F) :
    (∀ g j g' j', code (Sum.elim (fun q => nm (g, q)) (fun p => .inl (g, p)) j) =
        code (Sum.elim (fun q => nm (g', q)) (fun p => .inl (g', p)) j') →
      (fun _ : Unit => Sum.elim (fun q => u (g, q)) (fun p => x (g, p)) j) =
        fun _ => Sum.elim (fun q => u (g', q)) (fun p => x (g', p)) j') ↔
    (∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i := by
  simp only [code.injective.eq_iff, funext_iff, forall_const]
  refine ⟨fun h => ⟨fun j j' e => h j.1 (Sum.inl j.2) j'.1 (Sum.inl j'.2) e,
    fun j i e => h j.1 (Sum.inl j.2) i.1 (Sum.inr i.2) e⟩, ?_⟩
  rintro ⟨h1, h2⟩ g (q | p) g' (q' | p') e
  · exact h1 _ _ e
  · exact h2 _ _ e
  · exact (h2 _ _ e.symm).symm
  · exact congrArg x (Sum.inl_injective e)

private lemma sign_type_product_evaluation (ρ : (Fin 3 → F) → SignType) (y : Fin 3 → F) :
    ∏ perm_action_def : (Fin 3 → F) × SignType, (if (of_submodule (ρ perm_action_def.1 = perm_action_def.2) : F) = 1 then
      ((if y = perm_action_def.1 then perm_action_def.2 else 1 : SignType) : valuation_and_derivative_properties) else 1) = (ρ y : valuation_and_derivative_properties) := by
  rw [Fintype.prod_prod_type, Fintype.prod_eq_single y fun v boolean_component_weight =>
      prod_eq_one fun sg _ => by simp [Ne.symm boolean_component_weight],
    Fintype.prod_eq_single (ρ y) fun sg hsg => by simp [of_submodule, Ne.symm hsg]]
  simp [of_submodule]

theorem support_restriction_preserves_condition : support_restriction_prop := main_complexity_result_circuit_complexity_encoding
theorem tag_value_consistency_decidable_in_bounded_steps : tag_value_consistency_prop := tag_value_consistency_main
theorem main_result_action_value_checker : action_value_output_checking_prop := fun ι J Kv _ _ σ n act val out left_kernel_of_one_minus_eps ha boolean_component_weight ho => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact measurable_congr_circuit_complexity_encoding constant_one_complexity fun x => by simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set e := Fintype.equivFin J
  have pointwise_eq_of_set_family : ∀ {α β γ : Type} {f f' : α → γ} {g g' : β → γ},
      Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' :=
    ⟨fun h => ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have h2 := Nat.one_le_two_pow (n := σ)
  have hN : card J < 2 ^ (σ + 1) := by rw [pow_succ]; omega
  have opaque_X_property_from_group_data : ∀ i : Fin n, (i : ℕ) < 2 ^ (σ + 1) := fun i => by have := i.isLt; rw [pow_succ]; omega
  have hl : ∀ j, (e j : ℕ) + 1 < 2 ^ (σ + 1) := fun j => by have := (e j).isLt; omega
  have decode_inv_roundtrip : ∀ {m}, m < 2 ^ (σ + 1) → fin_function_fin_equiv_combinatorics (inv_fun_decode (σ + 1) m) = m := binary_inverse_left
  have comp_injective_on_functions : ∀ {m m'}, m < 2 ^ (σ + 1) → m' < 2 ^ (σ + 1) → inv_fun_decode (σ + 1) m = inv_fun_decode (σ + 1) m' →
      m = m' := fun h h' e => (decode_inv_roundtrip h).symm.trans ((congrArg fin_function_fin_equiv_combinatorics e).trans (decode_inv_roundtrip h'))
  have valuation_of_nonzero_ne_zero : ∀ j, inv_fun_decode (σ + 1) (e j + 1) ≠ 0 := fun j h => by
    have := congrArg fin_function_fin_equiv_combinatorics h; rw [decode_inv_roundtrip (hl j)] at this; simp [encode_eq_sum] at this
  have valuation_subring_matrix_transfer := field_element_count_encoding (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (w := σ + 1)
    (fun j => (ha j).reindex_2 Sum.inl) fun t k => depends_on_single_coord.block_to_move (Sum.inr (Sum.inl (t, k)))
  have lie_adjoint_and_bilinear_forms := universal_quantifier_measure_bound fun i : Fin n => h_sum_indicator_eq.vector_comparison_complexity (σ + 1)
    (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (fun k => depends_on_single_coord.const (inv_fun_decode (σ + 1) i k))
    (fun k => depends_on_single_coord.block_to_move (Sum.inr (Sum.inl (Fin.last _, k)))) (depends_on_single_coord.const 0)
    (depends_on_single_coord.block_to_move (Sum.inr (Sum.inr i)))
  have gaussian_sum_period_domain := universal_quantifier_measure_bound fun p : Fin n × Kv =>
    measurable_ternary_op (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n))
    (depends_on_single_coord.block_to_move (Sum.inr (Sum.inr p.1))) ((ho p.1 p.2).reindex_2 Sum.inl) (depends_on_single_coord.block_to_move (Sum.inr (Sum.inr p.1)))
    fun f o _ => f ≠ 1 → o = 0
  refine degree_monotone_circuit_complexity_encoding ((((valuation_subring_matrix_transfer.and_complexity lie_adjoint_and_bilinear_forms).and_complexity gaussian_sum_period_domain).and_complexity
    (tag_value_consistency_main _ (J ⊕ Fin n) (Fin (σ + 1) ⊕ Fin (σ + 1)) Kv σ
      (fun y => Sum.elim (fun j => Sum.elim (fun k => y (Sum.inr (Sum.inl ((e j).castSucc, k))))
        (if act (fun i => y (Sum.inl i)) j = 1 then 0 else inv_fun_decode (σ + 1) (e j + 1)))
        fun i : Fin n => Sum.elim (inv_fun_decode (σ + 1) i) 0)
      (fun y => Sum.elim (val fun i => y (Sum.inl i)) (out fun i => y (Sum.inl i)))
      (by simpa using left_kernel_of_one_minus_eps) (by
        rintro (j | i) (k | k)
        exacts [depends_on_single_coord.block_to_move _, ((ha j).reindex_2 Sum.inl).map fun a =>
          (if a = 1 then 0 else inv_fun_decode (σ + 1) (e j + 1)) k, depends_on_single_coord.const _, depends_on_single_coord.const _])
      (by rintro (j | i) k; exacts [(boolean_component_weight j k).reindex_2 _, (ho i k).reindex_2 _]))).elim
    (fun x => Sum.elim (fun p => inv_fun_decode (σ + 1) (product_bound_theta_110 (act x · = 1) p.1) p.2) fun i : Fin n =>
      of_submodule ((i : ℕ) < product_bound_theta_110 (act x · = 1) (card J))) fun x b => ?_) ?_
  · obtain ⟨r, fl, rfl⟩ : ∃ r fl, b = Sum.elim r fl := ⟨_, _, (Sum.elim_comp_inl_inr b).symm⟩
    simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, Prod.forall, pointwise_eq_of_set_family]
    have cl : ∀ t, product_bound_theta_110 (act x · = 1) t < 2 ^ (σ + 1) := fun t => (card_le_univ _).trans_lt hN
    have rank_subset_eq_ratio : ∀ j, rank_in_subset (act x · = 1) j = product_bound_theta_110 (act x · = 1) (e j) := fun j => rfl
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hr : r = fun p => inv_fun_decode (σ + 1) (product_bound_theta_110 (act x · = 1) p.1) p.2 := funext fun p =>
        congrFun (encoding_injective_combinatorics ((h1 p.1).trans (decode_inv_roundtrip (cl _)).symm)) p.2
      have hfl : fl = fun i : Fin n => of_submodule ((i : ℕ) < product_bound_theta_110 (act x · = 1) (card J)) :=
        funext fun i => by rw [eq_ite_iff_eq_one_iff, h2, h1, decode_inv_roundtrip (opaque_X_property_from_group_data i), Fin.val_last]
      refine ⟨⟨hr, hfl⟩, fun i => ?_⟩
      by_cases hi : (i : ℕ) < product_bound_theta_110 (act x · = 1) (card J)
      · obtain ⟨j, hS, hj⟩ := index_surjective_below_card (by rwa [count_predicate_full_range] at hi)
        have := h4 (Sum.inl j) (Sum.inr i) (by simp [hS, hr, ← hj, rank_subset_eq_ratio])
        rw [← hj, enumeration_lookup_at_index (S := (act x · = 1)) hS]; exact this.symm
      · rw [enumeration_out_of_range_zero (by rw [← count_predicate_full_range]; exact not_lt.1 hi)]
        exact funext fun k => h3 i k (by simp [hfl, hi])
    · rintro ⟨⟨rfl, rfl⟩, ho⟩
      dsimp only
      refine ⟨⟨⟨fun t => decode_inv_roundtrip (cl _), fun i => ?_⟩, fun i k h => ?_⟩, ?_⟩
      · rw [decode_inv_roundtrip (opaque_X_property_from_group_data i), decode_inv_roundtrip (cl _), Fin.val_last]; exact eq_ite_iff_eq_one_iff.1 rfl
      · rw [ho i, enumeration_out_of_range_zero (by rw [← count_predicate_full_range]; exact not_lt.1 fun hi => h (by simp [hi]))]; rfl
      rintro (j | i) (j' | i') he <;> simp only [Sum.elim_inl, Sum.elim_inr, pointwise_eq_of_set_family] at he ⊢
      · by_cases hS : act x j = 1 <;> by_cases hS' : act x j' = 1 <;>
          simp only [hS, hS', ite_true, ite_false] at he
        · obtain rfl := enumeration_index_injective (S := (act x · = 1)) hS hS' (comp_injective_on_functions (cl _) (cl _) he.1); rfl
        · exact absurd he.2.symm (valuation_of_nonzero_ne_zero j')
        · exact absurd he.2 (valuation_of_nonzero_ne_zero j)
        · obtain rfl := e.injective (Fin.ext (by simpa using comp_injective_on_functions (hl j) (hl j') he.2)); rfl
      · have hS : act x j = 1 := by by_contra hS; simp [hS] at he; exact valuation_of_nonzero_ne_zero j he.2
        rw [ho, ← comp_injective_on_functions (cl _) (opaque_X_property_from_group_data i') (by simpa [hS] using he.1), ← rank_subset_eq_ratio,
          enumeration_lookup_at_index (S := (act x · = 1)) hS]
      · have hS : act x j' = 1 := by by_contra hS; simp [hS] at he; exact valuation_of_nonzero_ne_zero j' he.2.symm
        rw [ho, comp_injective_on_functions (opaque_X_property_from_group_data i) (cl _) (by simpa [hS] using he.1), ← rank_subset_eq_ratio,
          enumeration_lookup_at_index (S := (act x · = 1)) hS]
      · rw [Fin.ext (comp_injective_on_functions (opaque_X_property_from_group_data i) (opaque_X_property_from_group_data i') he.1)]
  · have hQ : 1 ≤ (σ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hs : (card J + 1) * (σ + 1) + n + (card J + 1) * (6 * (σ + 1) + 1) +
        n * (5 * (σ + 1) + 1) + n * card Kv ≤ 20 * ((card J + n) * (card Kv + σ + 1)) := by
      nlinarith [Nat.mul_le_mul_right σ hn, Nat.mul_le_mul_right (card Kv) hn]
    have hb : 1000 * (card J + n) * (2 * (σ + 1) + card Kv + 1) * (σ + 1) ^ 2 ≤
        1000 * (card J + n) * (3 * (card Kv + σ + 1)) * (σ + 1) ^ 2 := by gcongr; omega
    have hP : (card J + n) * (card Kv + σ + 1) ≤ (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ hQ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2)]
theorem secondary_result_domain_expansion : hahn_series_coefficient_bounds := fun P _ T s σ hσ hT => by
  have hsg : Fintype.card SignType = 3 := rfl
  obtain ⟨dual_map_x, hc1, norm_inv_two_complex_le_one⟩ := tag_value_interpolation_main (((Fin T ⊕ ((Fin (s + 1) × (Fin 3 → F) × SignType) ⊕
      (((Fin (s + 1) × Option (Fin 3)) ⊕ P) × Fin (σ + T)))) ⊕ P) ⊕ (Fin (s + 1) × Option (Fin 3)))
    _ (Fin (σ + T)) Unit (σ + 2) T (fun i => Sum.inl (Sum.inl (Sum.inl i)))
    (fun w j k => w (Sum.inl (Sum.inl (Sum.inr (Sum.inr (j, k))))))
    (fun w j _ => Sum.elim (fun q => w (Sum.inr q)) (fun p => w (Sum.inl (Sum.inr p))) j)
    (by simp [pow_add]; omega) (fun _ _ => depends_on_single_coord.block_to_move _) fun j _ => by cases j <;> exact depends_on_single_coord.block_to_move _
  refine ⟨_, inferInstance, _, ?_, complexity_class_axioms_instance.mono (complexity_class_axioms_instance.sum (complexity_class_axioms_instance.mul hc1 (complexity_class_axioms_instance.loc (product_measure_bound fun i =>
    product_measure_bound fun perm_action_def : (Fin 3 → F) × SignType => conditional_evaluation_complexity (depends_on_single_coord.block_to_move (Sum.inl (Sum.inl (Sum.inr
      (Sum.inl (i, perm_action_def)))))) (Sum.elim (fun t => Sum.inr (i, some t)) fun _ => Sum.inr (i, none))
      (Sum.inl fun y => if y = perm_action_def.1 then perm_action_def.2 else 1))))) ?_, fun Φ hΦ => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, hsg]
    nlinarith [Nat.mul_le_mul_left (σ + T) (show 1 ≤ s + card P + 1 by omega)]
  · have hX : 1 ≤ (σ + T + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have product_term_definition : 1000 * ((s + 1) * 4 + card P) * (σ + T + 2) * (σ + T + 3) ^ 2 ≤
        72000 * ((s + card P + 1) * (σ + T + 1) ^ 3) :=
      calc _ ≤ 1000 * (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by
            gcongr <;> omega
        _ = _ := by ring
    have zmod_two : s + 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ hX)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, Fintype.card_unit, hsg]
    nlinarith [Nat.zero_le ((s + card P + 1) * (σ + T + 1) ^ 3)]
  obtain ⟨A, _, nm, rel, hA, hnm, h_phi_prop⟩ := low_complexity_decomposition_with_index_set (S := bool_vec T × Fin (s + 1)) hΦ (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    nlinarith [Nat.one_le_two_pow (n := T)])
  obtain ⟨code⟩ : Nonempty ((bool_vec T × P) ⊕ A ↪ bool_vec (σ + T)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        pow_add]
      nlinarith [Nat.one_le_two_pow (n := T),
        Nat.mul_le_mul_left (2 ^ T) (show card P + s + 1 ≤ 2 ^ σ by omega)])
  refine ⟨fun g => Sum.elim (fun i => g i) (Sum.elim
    (fun q => (of_submodule (rel (g, q.1) q.2.1 = q.2.2) : F)) fun q =>
      code (Sum.elim (fun o => nm ((g, o.1), o.2)) (fun p => Sum.inl (g, p)) q.1) q.2),
    fun x => ?_⟩
  rw [h_phi_prop]
  refine Eq.trans ?_ (sum_over_consistent_maps_decomposition
    (fun p : bool_vec T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2))
    (fun a => let ⟨j, hj⟩ := hnm a; ⟨(j.1.1, j.1.2, j.2), hj⟩) (fun p => x p.1 p.2) fun u =>
      ∏ c : bool_vec T × Fin (s + 1), ((rel c fun t => u (c.1, c.2, t) : SignType) : valuation_and_derivative_properties))
  rw [← sum_curry_pair_type]
  refine sum_congr rfl fun u _ => ?_
  rw [norm_inv_two_complex_le_one _ ?_, show ∀ f : bool_vec T × Fin (s + 1) → valuation_and_derivative_properties, ∏ c, f c = ∏ g, ∏ i, f (g, i) from
    fun f => Fintype.prod_prod_type f]
  · exact congrArg₂ (· * ·) (prop_to_field_indicator_iff (code_injectivity_iff_consistency code
      (fun p : bool_vec T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2)) u
      fun p => x p.1 p.2)) (prod_congr rfl fun g _ => prod_congr rfl fun i _ => sign_type_product_evaluation _ _)
  · exact fun g i => rfl
theorem frobenius_power_apply : complexity_class_axioms_circuit_complexity_encoding_3 := complexity_class_axioms_instance

end
end entropy_decomposition_determinant.circuit_complexity_encoding
