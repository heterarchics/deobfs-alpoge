module
public import Auxiliary.indicator_negation_zero
public import Mathlib.Data.Nat.Choose.Sum
public import Auxiliary.cone_transfer_extension
public import Auxiliary.nat_pow_cast_real
public import Auxiliary.molin_kernel_orthogonality
public import Auxiliary.molin_kernel_matrix
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Auxiliary.pseudo_random_cut_rank_bound
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace cone_color_count
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : indexed_function K V → ℝ}
  {Q : Finset V} {a b c : V}

noncomputable def pair_well_formed (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  lift_equiv (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
noncomputable def log2_color_count (φ : indexed_function K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (mk_indexed_function (pair_well_formed K Bool Q))) / Real.log 2

lemma multiplicative_submultiplicative.property_monotone_finset (h : multiplicative_submultiplicative φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (mk_indexed_function (pair_well_formed K X Q)) ≤ φ (mk_indexed_function (pair_well_formed K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.sub_2 (fun _ => e) fun x => by simp [pair_well_formed, e.injective.eq_iff]

lemma multiplicative_submultiplicative.entropy_product_formula (h : multiplicative_submultiplicative φ) (n Q) :
    φ (mk_indexed_function (pair_well_formed K (Fin n → X) Q)) = φ (mk_indexed_function (pair_well_formed K X Q)) ^ n := by
  rw [← h.pow]
  congr 2
  funext z
  simp only [nat_poly_bound_growth_bound_predicates, pair_well_formed, indicator_prod_eq_forall, funext_iff]
  congr 1
  exact propext ⟨fun H i u hu v boolean_component_weight => H u hu v boolean_component_weight i, fun H u hu v boolean_component_weight i => H i u hu v boolean_component_weight⟩

lemma multiplicative_submultiplicative.entropy_nonneg_one (h : multiplicative_submultiplicative φ) [Nonempty X] (Q) : 1 ≤ φ (mk_indexed_function (pair_well_formed K X Q)) :=
  h.lam_ge_1 _ (fun _ => Classical.arbitrary X) (by simp [pair_well_formed, lift_equiv])

lemma multiplicative_submultiplicative.mutual_info_nonneg (h : multiplicative_submultiplicative φ) (Q) : 0 ≤ log2_color_count φ Q :=
  div_nonneg (Real.log_nonneg (h.entropy_nonneg_one (X := Bool) Q)) (Real.log_nonneg one_le_two)

lemma multiplicative_submultiplicative.norm_bool_indicator_eq_two_pow (h : multiplicative_submultiplicative φ) (Q) : φ (mk_indexed_function (pair_well_formed K Bool Q)) = 2 ^ log2_color_count φ Q := by
  rw [log2_color_count, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (by linarith [h.entropy_nonneg_one (X := Bool) Q])]

lemma multiplicative_submultiplicative.norm_fintype_indicator_eq_card_pow (h : multiplicative_submultiplicative φ) [Nonempty X] (Q) :
    φ (mk_indexed_function (pair_well_formed K X Q)) = (Fintype.card X : ℝ) ^ log2_color_count φ Q := by
  have s0 := h.mutual_info_nonneg Q
  have hp : ∀ (t : ℝ) (k : ℕ), 0 ≤ t → (t ^ log2_color_count φ Q) ^ k = (t ^ k) ^ log2_color_count φ Q := fun t k ht => by
    rw [← Real.rpow_mul_natCast ht, mul_comm, Real.rpow_natCast_mul ht]
  have key : ∀ n : ℕ, ∃ k : ℕ, (2 : ℝ) ^ k ≤ (Fintype.card X : ℝ) ^ n ∧
      (Fintype.card X : ℝ) ^ n ≤ 2 ^ (k + 1) ∧ (2 ^ log2_color_count φ Q) ^ k ≤ φ (mk_indexed_function (pair_well_formed K X Q)) ^ n ∧
      φ (mk_indexed_function (pair_well_formed K X Q)) ^ n ≤ 2 ^ log2_color_count φ Q * (2 ^ log2_color_count φ Q) ^ k := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_ne_zero n (Fintype.card_ne_zero (α := X)))
    have h2 := Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)
    refine ⟨_, by exact_mod_cast h1, by exact_mod_cast h2.le, ?_, ?_⟩
    · rw [← h.norm_bool_indicator_eq_two_pow, ← h.entropy_product_formula, ← h.entropy_product_formula]
      exact h.property_monotone_finset (by simpa using h1) Q
    · rw [← h.norm_bool_indicator_eq_two_pow, ← pow_succ', ← h.entropy_product_formula, ← h.entropy_product_formula]
      exact h.property_monotone_finset (by simpa using h2.le) Q
  apply le_antisymm
  · refine growth_bound_implies_base_inequality (C := 2 ^ log2_color_count φ Q) 0 (by positivity) fun n => ?_
    obtain ⟨k, h1, -, -, h4⟩ := key n
    rw [pow_zero, mul_one, hp _ _ (by positivity)]
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hp _ _ zero_le_two]
    exact Real.rpow_le_rpow (by positivity) h1 s0
  · refine growth_bound_implies_base_inequality (C := 2 ^ log2_color_count φ Q) 0 (by linarith [h.entropy_nonneg_one (X := X) Q]) fun n => ?_
    obtain ⟨k, -, h2, h3, -⟩ := key n
    rw [pow_zero, mul_one, hp _ _ (by positivity)]
    calc _ ≤ ((2 : ℝ) ^ (k + 1)) ^ log2_color_count φ Q := Real.rpow_le_rpow (by positivity) h2 s0
      _ = 2 ^ log2_color_count φ Q * (2 ^ log2_color_count φ Q) ^ k := by rw [← hp _ _ zero_le_two, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma weight_triple_eq_g (u v w : V) : log2_color_count φ {u, v, w} = g φ u v w := by
  have : pair_well_formed K Bool {u, v, w} = teichm_ller_lift K Bool u v w := by
    funext x
    simp only [pair_well_formed, teichm_ller_lift]
    congr 1
    apply propext
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    grind
  simp only [log2_color_count, g, this]
lemma weight_pair_eq_d (u v : V) : log2_color_count φ {u, v} = d φ u v := by
  rw [d, ← weight_triple_eq_g, insert_eq_of_mem (mem_singleton_self v)]
lemma indicator_insert_decompose_cone_color_count (ha : a ∈ Q) (x : V → X) :
    pair_well_formed K X (insert c Q) x = lift_equiv (x a = x c) * pair_well_formed K X Q x := by
  rw [pair_well_formed, pair_well_formed, prop_to_field_indicator_mul]
  congr 1
  simp only [mem_insert, eq_iff_iff]
  grind
lemma multiplicative_submultiplicative.weight_insert_bound (h : multiplicative_submultiplicative φ) (ha : a ∈ Q) (c) : log2_color_count φ (insert c Q) ≤ d φ a c + log2_color_count φ Q := by
  apply le_of_pairwise_le_left
  rw [← h.norm_bool_indicator_eq_two_pow (insert c Q), show pair_well_formed K Bool (insert c Q) = fun x => lift_equiv (x a = x c) *
    pair_well_formed K Bool Q x from funext (indicator_insert_decompose_cone_color_count ha)]
  have := h.pseudo_random_multiplicative_bound _ _ (h.pseudo_random_equality_bound (r := 1) (by simp) a c id id) (h.norm_bool_indicator_eq_two_pow Q).le
  rw [one_mul] at this
  exact this

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.sum_product_cone_color_count {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, approximation_data_structure_inner_product_convergence (S t) T) :
    approximation_data_structure_inner_product_convergence (∑ t, S t) (proj_second_component (pair_well_formed K ι univ) T) :=
  approximation_data_structure_inner_product_convergence.name (Z := fun _ => Y) (fun _ p => (p.1, p.2))
    (fun t => (h t).trans (approximation_data_structure_inner_product_convergence.sub' (fun _ y => y) fun y => by simp [proj_second_component, pair_well_formed, lift_equiv]))
    fun z hz v => by
      by_contra boolean_component_weight
      apply hz
      simp only [proj_second_component, pair_well_formed, lift_equiv]
      rw [if_neg (by simp only [mem_univ, true_implies, not_forall]; exact ⟨v, default, boolean_component_weight⟩),
        zero_mul]

lemma multiplicative_submultiplicative.pull (h : multiplicative_submultiplicative φ) (σ : W → V) :
    ∃ ψ : indexed_function K W → ℝ, multiplicative_submultiplicative ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ : multiplicative_submultiplicative fun S : indexed_function K W => φ (mk_indexed_function (push σ S.f)) :=
    { mono := fun S T H => h.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.push σ H)
      add := fun X _ F G => h.add _ (push σ F) (push σ G)
      zero := fun X _ => h.zero _
      one := by
        show φ (mk_indexed_function (push σ fun _ : W → Unit => (1 : K))) = 1
        rw [← h.one]
        exact le_antisymm (h.sub_2 (fun _ _ => ()) fun _ => rfl)
          (h.sub_2 (fun _ _ _ => ()) fun _ => rfl)
      mul := fun S T => by
        show φ (mk_indexed_function (push σ (proj_second_component S.f T.f))) = φ (mk_indexed_function (push σ S.f)) * φ (mk_indexed_function (push σ T.f))
        rw [← h.mul']
        exact le_antisymm (h.sub_2 (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
          (h.sub_2 (fun _ y w => (y.1 w, y.2 w)) fun _ => rfl) }
  refine ⟨_, hψ, fun a b => le_antisymm (le_of_pairwise_le_left ?_) (le_of_pairwise_le_left ?_)⟩ <;> unfold d
  · rw [← hψ.phi_on_bool_equals_two_pow_g]
    show φ (mk_indexed_function (push σ (teichm_ller_lift K Bool a b b))) ≤ _
    have e : push σ (teichm_ller_lift K Bool a b b) = fun z : V → W → Bool => lift_equiv (z (σ a) a = z (σ b) b) := by
      funext z
      simp only [push, teichm_ller_lift, and_self]
    rw [e]
    have := h.pseudo_random_equality_bound (r := 1) (by simp) (σ a) (σ b) (fun f : W → Bool => f a) fun f => f b
    rw [one_mul] at this
    exact this
  · rw [← h.phi_on_bool_equals_two_pow_g, ← hψ.phi_on_bool_equals_two_pow_g]
    exact h.sub_2 (fun _ x _ => x) fun _ => rfl

abbrev Sub (k j : ℕ) := {B : Finset (Fin k) // #B = j}
lemma sub_equiv_sum_equiv {k i j : ℕ} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  classical
  have eA : ∀ B : Sub k i, Fin i ≃ {a // a ∈ B.1} := fun B =>
    (Fintype.equivFinOfCardEq (by simp [B.2])).symm
  have eB : ∀ B : Sub k i, Fin j ≃ {a // a ∉ B.1} := fun B => (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, B.2, Fintype.card_fin]; omega)).symm
  refine ⟨fun B => ((eA B).sumCongr (eB B)).trans (Equiv.sumCompl _), fun B t => ?_⟩
  rcases t with t | t
  · simpa using (eA B t).2
  · simpa using (eB B t).2
lemma product_expand_subsets (k : ℕ) (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  classical
  rw [Fintype.prod_add, ← Fintype.sum_fiberwise fun B : Finset (Fin k) =>
    (⟨#B, Nat.lt_succ_of_le ((card_le_univ B).trans_eq (Fintype.card_fin k))⟩ : Fin (k + 1))]
  refine Fintype.sum_congr _ _ fun j => Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun B => by simp [Fin.ext_iff]) _ _ fun B => ?_
  rw [prod_ite]
  congr 2 <;> ext <;> simp
lemma subset_product_split {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k}
    (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft) (F G : Fin k → K) :
    (∏ t, if t ∈ B.1 then F t else G t) = (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp, Fintype.prod_sum_type]
  congr 1 <;> refine Fintype.prod_congr _ _ fun t => ?_ <;> simp [hE]
lemma sub_nonempty_of_le_cone_color_count_3 {k j : ℕ} (h : j ≤ k) : Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by rw [Fintype.card_finset_len, Fintype.card_fin]; exact Nat.choose_pos h)

lemma multiplicative_submultiplicative.norm_add_bound_cone_color_count (h : multiplicative_submultiplicative φ) (F G : (V → X) → K) {A : ℝ} (hF : φ (mk_indexed_function F) ≤ 2 ^ A)
    (hG : φ (mk_indexed_function G) ≤ 2 ^ A) : φ (mk_indexed_function (F + G)) ≤ 2 ^ (log2_color_count φ univ + A) := by
  refine growth_bound_implies_base_inequality (C := 1) 1 (by positivity) fun n => ?_
  rw [← h.pow, one_mul, pow_one]
  refine (h.sum_beta_bound (b := (2 ^ (log2_color_count φ univ + A)) ^ n) (fun j : Fin (n + 1) =>
      ∑ B : Sub n j, fun z : V → Fin n → X =>
        ∏ i, if i ∈ B.1 then F (fun v => z v i) else G fun v => z v i)
    (fun z => by simp only [Finset.sum_apply]; exact product_expand_subsets n _ _) fun j => ?_).trans_eq
    (by simp)
  have hj := j.isLt
  obtain ⟨E, hE⟩ := sub_equiv_sum_equiv (show n = j + (n - j) by omega)
  have := sub_nonempty_of_le_cone_color_count_3 (show (j : ℕ) ≤ n by omega)
  refine (h.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sum_product_cone_color_count (T := proj_second_component (nat_poly_bound_growth_bound_predicates j F) (nat_poly_bound_growth_bound_predicates (n - j) G)) fun B =>
    approximation_data_structure_inner_product_convergence.sub' (fun _ (x : Fin n → X) => (fun t => x (E B (.inl t)), fun t => x (E B (.inr t))))
    fun z : V → Fin n → X =>
      subset_product_split (hE B) (fun i => F fun v => z v i) fun i => G fun v => z v i)).trans ?_
  have e : ((2 : ℝ) ^ (log2_color_count φ univ + A)) ^ n =
      (2 ^ log2_color_count φ univ) ^ n * ((2 ^ A) ^ (j : ℕ) * (2 ^ A) ^ (n - j)) := by
    rw [Real.rpow_add two_pos, mul_pow, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [h.mul', h.mul', h.pow, h.pow, h.norm_fintype_indicator_eq_card_pow, e]
  refine mul_le_mul ?_ (mul_le_mul (pow_le_pow_left₀ (h.s_nonneg _) hF _)
    (pow_le_pow_left₀ (h.s_nonneg _) hG _) (pow_nonneg (h.s_nonneg _) _) (by positivity))
    (mul_nonneg (pow_nonneg (h.s_nonneg _) _) (pow_nonneg (h.s_nonneg _) _)) (by positivity)
  rw [← Real.rpow_mul_natCast two_pos.le, mul_comm, Real.rpow_natCast_mul two_pos.le]
  refine Real.rpow_le_rpow (by positivity) ?_ (h.mutual_info_nonneg _)
  exact_mod_cast (show Fintype.card (Sub n j) ≤ 2 ^ n by
    rw [Fintype.card_finset_len, Fintype.card_fin]; exact Nat.choose_le_two_pow _ _)

def four_arg_typed_product {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) : K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma multiplicative_submultiplicative.norm_tensored_4swap_bound {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : multiplicative_submultiplicative φ)
    {r : ℝ} (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) (a b c e p : V) (F : A → B → C → D → K) :
    φ (mk_indexed_function (four_arg_typed_product a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (mk_indexed_function (four_arg_typed_product b c e p fun y z w x => F x y z w)) :=
  (h.move hr a p fun t (y : V → B × C × D) => F t (y b).1 (y c).2.1 (y e).2.2).trans
    (mul_le_mul_of_nonneg_left (h.sub_2 (fun _ z => (z.2.1, z.2.2.1, z.2.2.2, z.1)) fun _ => rfl)
      (by positivity))
lemma multiplicative_submultiplicative.norm_inner_product_bound (h : multiplicative_submultiplicative φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l)
    (hm : (Fintype.card Y : ℝ) ≤ 2 ^ m) (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (mk_indexed_function (four_arg_typed_product a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) := by
  refine ((h.norm_tensored_4swap_bound hl a b c e b _).trans (mul_le_mul_of_nonneg_left
    ((h.norm_tensored_4swap_bound hm b c e b b _).trans
    (mul_le_mul_of_nonneg_left ((h.norm_tensored_4swap_bound hl c e b b q _).trans (mul_le_mul_of_nonneg_left
    ((h.norm_tensored_4swap_bound hm e b b q q _).trans (mul_le_mul_of_nonneg_left (h.matrix_full_rank hr b q
    (fun (z : X × Y × X × Y) i => α (z.1, z.2.1) i) fun z i => β (z.2.2.1, z.2.2.2) i)
    (by positivity))) (by positivity))) (by positivity))) (by positivity))).trans_eq ?_
  simp only [← Real.rpow_add two_pos, add_assoc]

theorem weyl_element (m v : ℕ) (boolean_component_weight : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    [Inhabited V] (φ : indexed_function K V → ℝ), multiplicative_submultiplicative φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ (m - v) = i + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨Y, _, _, _, hY⟩ : ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (_ : Inhabited Y),
    Fintype.card Y = n + 1 := ⟨Fin (n + 1), inferInstance, inferInstance, inferInstance, by simp⟩
  have ident : ∀ (x : Sym Y (i + 1)) y z w, (lift_equiv (x = z) * lift_equiv (y = w) : K) =
      (∑ t, lift_equiv (y ::ₛ x = t) * (Multiset.count y t : K) * lift_equiv (t = w ::ₛ z)) +
        ∑ t, -lift_equiv (x = w ::ₛ t) * (lift_equiv (y ::ₛ t = z) * (Multiset.count y z : K)) := by
    intro x y z w
    rw [sum_eq_single (y ::ₛ x) (fun t _ ht => by simp [lift_equiv, Ne.symm ht]) (by simp)]
    by_cases hx : ∃ t, x = w ::ₛ t
    · obtain ⟨t0, rfl⟩ := hx
      rw [sum_eq_single t0 (fun t _ ht => by simp [lift_equiv, Sym.cons_inj_right, Ne.symm ht]) (by simp),
        Sym.cons_swap y w t0]
      rcases eq_or_ne y w with rfl | hyw <;> by_cases hz : y ::ₛ t0 = z <;>
        simp [lift_equiv, Sym.cons_inj_right, Sym.coe_cons, Multiset.count_cons, hz, *] <;> ring
    · rw [sum_eq_zero fun t _ => by rw [lift_equiv, if_neg fun h => hx ⟨t, h⟩, neg_zero, zero_mul]]
      rcases eq_or_ne y w with rfl | hyw
      · simp [lift_equiv, Sym.cons_inj_right, Sym.coe_cons,
          show Multiset.count y x = 0 from
            Multiset.count_eq_zero_of_notMem fun hy => hx ⟨_, (Sym.cons_erase hy).symm⟩]
      · simp [lift_equiv, hyw, show ¬ y ::ₛ x = w ::ₛ z from fun h =>
          (Sym.mem_cons.1 (h ▸ Sym.mem_cons_self w z : w ∈ y ::ₛ x)).elim (fun h' => hyw h'.symm)
            fun h' => hx ⟨_, (Sym.cons_erase h').symm⟩]
  have ratio (j : ℕ) :
      (n + j + 1) * Fintype.card (Sym Y j) = Fintype.card (Sym Y (j + 1)) * (j + 1) := by
    rw [Sym.card_sym_eq_choose, Sym.card_sym_eq_choose, hY, show n + 1 + j - 1 = n + j by omega,
      show n + 1 + (j + 1) - 1 = n + j + 1 by omega]
    exact Nat.add_one_mul_choose_eq _ _
  have e0 : 2 ^ v * (i + 1) = n + 1 := by rw [← hi, ← pow_add, ← hn]; congr 1; omega
  have up : Fintype.card (Sym Y (i + 1 + 1)) ≤ Fintype.card (Sym Y (i + 1)) * 2 ^ (v + 1) := by
    have : i + 1 ≤ n + 1 := by nlinarith [Nat.one_le_two_pow (n := v)]
    refine Nat.le_of_mul_le_mul_right (c := i + 1 + 1) ?_ (by omega)
    nlinarith [ratio (i + 1), Nat.mul_le_mul_left (Fintype.card (Sym Y (i + 1)))
      (show n + (i + 1) + 1 ≤ 2 ^ (v + 1) * (i + 1 + 1) by rw [pow_succ]; nlinarith)]
  have down : Fintype.card (Sym Y i) * 2 ^ v ≤ Fintype.card (Sym Y (i + 1)) := by
    refine Nat.le_of_mul_le_mul_right (c := i + 1) ?_ (by omega)
    nlinarith [ratio i, congrArg (Fintype.card (Sym Y i) * ·) e0,
      Nat.zero_le (Fintype.card (Sym Y i) * i)]
  obtain ⟨l, hX⟩ : ∃ l : ℝ, (Fintype.card (Sym Y (i + 1)) : ℝ) = 2 ^ l :=
    ⟨Real.log (Fintype.card (Sym Y (i + 1))) / Real.log 2, by rw [Real.rpow_def_of_pos two_pos,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by simp [Fintype.card_pos])]⟩
  have eval_option_bound : (Fintype.card Y : ℝ) = 2 ^ (m : ℝ) := by
    rw [hY, Real.rpow_natCast]; exact_mod_cast hn.symm
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, hψ, hd⟩ := h.pull ![a, b, c, e, b', e']
  have fin := le_of_pairwise_le_left (((Real.rpow_add two_pos _ _).trans_le ((mul_le_mul
    (hψ.phi_lower_bound_by_two_pow hX.ge 0 2 2) (hψ.phi_lower_bound_by_two_pow eval_option_bound.ge 1 3 3) (by positivity) (hψ.s_nonneg _)).trans_eq
    (hψ.mul' _ _).symm)).trans ((hψ.sub_2
      (T := four_arg_typed_product (0 : Fin 6) 1 2 3 fun (x : Sym Y (i + 1)) (y : Y) z w =>
      (lift_equiv (x = z) * lift_equiv (y = w) : K)) (fun _ p => (p.1, p.2, p.1, p.2))
      fun _ => by simp [proj_second_component, teichm_ller_lift, four_arg_typed_product]).trans (le_of_eq_of_le (congrArg (fun T => ψ (mk_indexed_function T))
      (funext fun _ => ident _ _ _ _)) (hψ.norm_add_bound_cone_color_count _ _ ((hψ.norm_inner_product_bound (r := l + (v + 1)) hX.le eval_option_bound.le (by
        rw [Real.rpow_add two_pos, ← hX, show (2 : ℝ) ^ ((v : ℝ) + 1) = 2 ^ (v + 1) by norm_cast]
        exact_mod_cast up) 0 1 2 3 4 (fun p t => lift_equiv (p.2 ::ₛ p.1 = t) * (Multiset.count p.2 t : K))
        fun p t => lift_equiv (t = p.2 ::ₛ p.1)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left _ _)))
      (((hψ.sub_2 (S := four_arg_typed_product (0 : Fin 6) 1 2 3 fun (x : Sym Y (i + 1)) y z w =>
          ∑ t, -lift_equiv (x = w ::ₛ t) * (lift_equiv (y ::ₛ t = z) * (Multiset.count y z : K)))
        (fun _ p => (p.1, p.2.2.2, p.2.2.1, p.2.1)) fun _ => rfl).trans
        (hψ.norm_inner_product_bound (r := l - v) hX.le eval_option_bound.le (by
          rw [Real.rpow_sub two_pos, ← hX, Real.rpow_natCast, le_div_iff₀ (by positivity)]
          exact_mod_cast down) 0 3 2 1 5 (fun p t => -lift_equiv (p.1 = p.2 ::ₛ t))
          fun p t => lift_equiv (p.2 ::ₛ t = p.1) * (Multiset.count p.2 p.1 : K))).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right _ _)))))))
  rw [show (univ : Finset (Fin 6)) = {5, 4, 3, 2, 0, 1} by decide, hψ.distance_self_zero_cone_color_count, hψ.distance_self_zero_cone_color_count,
    distance_symmetric_cone_color_count (φ := ψ) 2 4, distance_symmetric_cone_color_count (φ := ψ) 3 4, distance_symmetric_cone_color_count (φ := ψ) 2 5] at fin
  have key : l * d ψ 0 2 + m * d ψ 1 3 ≤ (d ψ 0 1 + d ψ 0 2 + d ψ 0 3 + d ψ 0 4 + d ψ 0 5) +
      max (l * (d ψ 0 1 + d ψ 1 4 + d ψ 4 2) + m * d ψ 4 3 + (v + 1) * d ψ 1 4)
        (l * (d ψ 0 3 + d ψ 3 5 + d ψ 5 2) + m * d ψ 1 5 - v * d ψ 3 5) := by
    refine fin.trans (add_le_add ?_ (le_of_eq (by congr 1 <;> ring)))
    linarith [hψ.weight_insert_bound (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5,
      hψ.weight_insert_bound (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4,
      hψ.weight_insert_bound (Q := {2, 0, 1}) (a := 0) (by simp) 3,
      hψ.weight_insert_bound (Q := {0, 1}) (a := 0) (by simp) 2, weight_pair_eq_d (φ := ψ) 0 1]
  simpa [hd] using key

end cone_color_count
