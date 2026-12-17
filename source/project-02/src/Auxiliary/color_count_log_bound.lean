module
public import Auxiliary.false_prop_cast_zero
public import Mathlib.Data.Nat.Choose.Sum
public import Auxiliary.metric_preserving_lift
public import Auxiliary.nat_pow_cast_cone
public import Auxiliary.walsh_orthonormality
public import Auxiliary.molin_kernel_matrix
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Auxiliary.cut_rank_doubling
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace cone_color_count
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : poly_functional K V → ℝ}
  {Q : Finset V} {a b c : V}

noncomputable def inverse_weighted_sup (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  is_unit_of_is_unit_submodule (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
noncomputable def g_image_finset (φ : poly_functional K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (pairwise_sup_bound (inverse_weighted_sup K Bool Q))) / Real.log 2

lemma multiplicative_submultiplicative.color_count_monotone_in_card (h : multiplicative_submultiplicative φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (pairwise_sup_bound (inverse_weighted_sup K X Q)) ≤ φ (pairwise_sup_bound (inverse_weighted_sup K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.residue_map_abbrev (approximation_data_structure_inner_product_convergence.sub' (fun _ => e) fun x => by simp [inverse_weighted_sup])

lemma multiplicative_submultiplicative.color_count_power_law (h : multiplicative_submultiplicative φ) (n Q) :
    φ (pairwise_sup_bound (inverse_weighted_sup K (Fin n → X) Q)) = φ (pairwise_sup_bound (inverse_weighted_sup K X Q)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp only [inverse_weighted_sup, power_2, prod_ite_eq_ite_all, funext_iff]; congr 1; grind

lemma multiplicative_submultiplicative.color_count_at_least_one (h : multiplicative_submultiplicative φ) [Nonempty X] (Q) : 1 ≤ φ (pairwise_sup_bound (inverse_weighted_sup K X Q)) :=
  h.lam_ge_1 _ (fun _ => Classical.arbitrary X) (by simp [inverse_weighted_sup])

lemma multiplicative_submultiplicative.log2_color_count_nonneg (h : multiplicative_submultiplicative φ) (Q) : 0 ≤ g_image_finset φ Q :=
  div_nonneg (Real.log_nonneg (h.color_count_at_least_one Q)) (Real.log_nonneg one_le_two)

lemma multiplicative_submultiplicative.bool_color_count_exp (h : multiplicative_submultiplicative φ) (Q) : φ (pairwise_sup_bound (inverse_weighted_sup K Bool Q)) = 2 ^ g_image_finset φ Q := by
  rw [g_image_finset, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.color_count_at_least_one Q))]

lemma multiplicative_submultiplicative.color_count_exp_formula (h : multiplicative_submultiplicative φ) [Nonempty X] (Q) :
    φ (pairwise_sup_bound (inverse_weighted_sup K X Q)) = (Fintype.card X : ℝ) ^ g_image_finset φ Q := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.log2_color_count_nonneg Q
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g_image_finset φ Q) ^ n = (a ^ n) ^ g_image_finset φ Q := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (exponential_growth_implies_leq (C := 2 ^ g_image_finset φ Q) 0 (by positivity) fun n => ?_)
    (exponential_growth_implies_leq (C := 2 ^ g_image_finset φ Q) 0 (one_pos.trans_le (h.color_count_at_least_one Q)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.color_count_power_law, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.color_count_monotone_in_card (Y := Fin (k + 1) → Bool) (by simpa using h2) Q).trans ?_
    rw [h.color_count_power_law, h.bool_color_count_exp, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.color_count_monotone_in_card (X := Fin k → Bool) (by simpa using h1) Q) (by positivity))
    rw [h.color_count_power_law, h.bool_color_count_exp, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma log2_color_count_triple_equals_g (u v w : V) : g_image_finset φ {u, v, w} = g φ u v w := by
  unfold g_image_finset g; congr 4; ext x; simp only [inverse_weighted_sup, teichm_ller_lift]; congr 1; simp; grind
lemma log2_color_count_pair_equals_d (u v : V) : g_image_finset φ {u, v} = d φ u v := by rw [d, ← log2_color_count_triple_equals_g]; simp
lemma insert_element_product_decomposition (ha : a ∈ Q) (x : V → X) :
    inverse_weighted_sup K X (insert c Q) x = is_unit_of_is_unit_submodule (x a = x c) * inverse_weighted_sup K X Q x := by
  simp only [inverse_weighted_sup, prop_to_field_indicator_mul, mem_insert]; congr 1; grind
lemma multiplicative_submultiplicative.insert_distance_bound (h : multiplicative_submultiplicative φ) (ha : a ∈ Q) (c) : g_image_finset φ (insert c Q) ≤ d φ a c + g_image_finset φ Q := by
  refine rpow_le_iff_le ?_
  rw [← h.bool_color_count_exp, funext (insert_element_product_decomposition ha)]
  exact h.height_mul_bound_cone_color_count _ _ (by simpa using h.height_equality_test_bound (Y := Bool) (r := 1) (by simp) a c id id) (h.bool_color_count_exp Q).le

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.sum_preserves_orthogonality {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, approximation_data_structure_inner_product_convergence (S t) T) :
    approximation_data_structure_inner_product_convergence (∑ t, S t) (add_params (inverse_weighted_sup K ι univ) T) :=
  approximation_data_structure_inner_product_convergence.name (Z := fun _ => Y) (fun _ z => (z.1, z.2)) (fun t => by simpa [add_params, inverse_weighted_sup] using h t)
    fun z hz v => sorting_network_permutation_bounds.prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul hz) v (mem_univ _) _ (mem_univ _)

lemma multiplicative_submultiplicative.pull (h : multiplicative_submultiplicative φ) (σ : W → V) : ∃ ψ : poly_functional K W → ℝ, multiplicative_submultiplicative ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ : multiplicative_submultiplicative fun S : poly_functional K W => φ (pairwise_sup_bound (push σ S.f)) := ⟨⟨fun S T R => h.residue_map_abbrev (R.push σ),
    fun X _ F G => h.add _ (push σ F) (push σ G), fun X _ => h.zero _⟩,
    le_antisymm (h.subset_U default fun _ => 1) (h.lam_ge_1 _ (fun _ _ => ()) one_ne_zero), fun S T => by
      rw [← h.mul']
      exact le_antisymm (h.sub_2 (S := push _ (add_params S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.sub_2 (T := push _ (add_params S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl)⟩
  refine ⟨_, hψ, fun a b => le_antisymm (rpow_le_iff_le ?_) (rpow_le_iff_le ?_)⟩
  · rw [d, ← hψ.phi_bool_eq_two_pow_g]
    have := h.height_equality_test_bound (Y := Bool) (r := 1) (by simp) (σ a) (σ b) (fun s : W → Bool => s a) fun s => s b
    rw [one_mul] at this
    exact le_trans (h.sub_2 (fun _ s => s) fun x => by simp [push, teichm_ller_lift]) this
  · rw [d, d, ← h.phi_bool_eq_two_pow_g, ← hψ.phi_bool_eq_two_pow_g]; exact h.sub_2 (fun _ s _ => s) fun x => rfl

abbrev Sub (k j : ℕ) := {B : Finset (Fin k) // #B = j}
lemma subset_sum_equiv_exists {k i j : ℕ} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  refine ⟨fun B => (Equiv.sumCongr (Fintype.equivFinOfCardEq (α := {x // x ∈ B.1}) (by simp [B.2])).symm
    (Fintype.equivFinOfCardEq (α := {x // ¬ x ∈ B.1}) (by simp [B.2]; omega)).symm).trans
    (Equiv.sumCompl _), ?_⟩
  rintro B (t | t)
  · simp
  · simpa using Subtype.prop (p := fun x => ¬ x ∈ B.1) _
lemma product_expansion_by_subsets (k : ℕ) (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  have := Fintype.prod_sum fun i (s : Bool) => cond s (F i) (G i)
  simp only [Fintype.sum_bool, cond_true, cond_false] at this
  rw [this, ← Fintype.sum_sigma' fun (j : Fin (k + 1)) (B : Sub k j) =>
    ∏ i, if i ∈ B.1 then F i else G i]
  refine (Fintype.sum_bijective (fun p i => decide (i ∈ p.2.1)) ⟨?_, fun σ => ⟨⟨⟨_, Nat.lt_succ_of_le
    ((card_le_univ _).trans (by simp))⟩, univ.filter (σ · = true), rfl⟩, by simp⟩⟩ _ _
    fun p => by simp only [Bool.cond_decide]).symm
  rintro ⟨j, B, h⟩ ⟨j', B', h'⟩ e
  obtain rfl : B = B' := by ext i; simpa using congrFun e i
  obtain rfl : j = j' := Fin.ext (h.symm.trans h')
  rfl
lemma subset_product_split_via_equiv {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k} (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft)
    (F G : Fin k → K) : (∏ t, if t ∈ B.1 then F t else G t) =
      (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp]; simp [hE]
lemma sub_nonempty_of_le_cone_color_count_2 {k j : ℕ} (h : j ≤ k) : Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos h)

lemma multiplicative_submultiplicative.norm_sum_bound_cone_color_count (h : multiplicative_submultiplicative φ) (F G : (V → X) → K) {A : ℝ} (hF : φ (pairwise_sup_bound F) ≤ 2 ^ A) (hG : φ (pairwise_sup_bound G) ≤ 2 ^ A) :
    φ (pairwise_sup_bound (F + G)) ≤ 2 ^ (g_image_finset φ univ + A) := by
  refine exponential_growth_implies_leq (C := 1) 1 (by positivity) fun k => ?_
  rw [← h.pow]
  refine (h.norm_sum_le_sup (fun j : Fin (k + 1) => ∑ B : Sub k j, fun z : V → Fin k → X => ∏ i, if i ∈ B.1 then
    F fun v => z v i else G fun v => z v i) (fun z => by simp [power_2, product_expansion_by_subsets])
    (b := (2 ^ (g_image_finset φ univ + A)) ^ k) fun j => ?_).trans (by simp)
  obtain ⟨l, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ j.2)
  obtain ⟨E, hE⟩ := subset_sum_equiv_exists e
  have := sub_nonempty_of_le_cone_color_count_2 (Nat.le_of_lt_succ j.2)
  refine (h.residue_map_abbrev (approximation_data_structure_inner_product_convergence.sum_preserves_orthogonality (T := add_params (power_2 j F) (power_2 l G)) fun B => approximation_data_structure_inner_product_convergence.sub'
    (fun _ s => (fun t => s (E B (.inl t)), fun t => s (E B (.inr t)))) fun z =>
    subset_product_split_via_equiv (hE B) _ _)).trans ?_
  rw [h.mul', h.mul', h.pow, h.pow, h.color_count_exp_formula, Real.rpow_add two_pos, mul_pow,
    show ((2:ℝ) ^ A) ^ k = (2 ^ A) ^ j.1 * (2 ^ A) ^ l by rw [← pow_add, ← e],
    ← Real.rpow_mul_natCast two_pos.le, mul_comm _ (k:ℝ), Real.rpow_natCast_mul two_pos.le]
  have := h.nonneg_order_subring (pairwise_sup_bound F); have := h.nonneg_order_subring (pairwise_sup_bound G); have := h.log2_color_count_nonneg univ
  gcongr
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact_mod_cast Nat.choose_le_two_pow ..

def four_arg_typed_product {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) : K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma multiplicative_submultiplicative.four_arg_product_bound {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : multiplicative_submultiplicative φ) {r : ℝ}
    (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) (a b c e p : V) (F : A → B → C → D → K) :
    φ (pairwise_sup_bound (four_arg_typed_product a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (pairwise_sup_bound (four_arg_typed_product b c e p fun y z w x => F x y z w)) := by
  refine (h.move hr a p fun x (z : V → B × C × D) => F x (z b).1 (z c).2.1 (z e).2.2).trans ?_
  gcongr
  exact h.residue_map_abbrev (approximation_data_structure_inner_product_convergence.sub' (fun _ s => (s.2.1, s.2.2.1, s.2.2.2, s.1)) fun x => rfl)
lemma multiplicative_submultiplicative.tensor_rank_bound (h : multiplicative_submultiplicative φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l)
    (hm : (Fintype.card Y : ℝ) ≤ 2 ^ m) (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (pairwise_sup_bound (four_arg_typed_product a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.four_arg_product_bound hl a b c e b _).trans ?_; gcongr
  refine (h.four_arg_product_bound hm _ _ _ _ b _).trans ?_; gcongr
  refine (h.four_arg_product_bound hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.four_arg_product_bound hm _ _ _ _ q _).trans ?_; gcongr
  exact h.objective_function hr b q (fun s : X × Y × X × Y => α (s.1, s.2.1)) fun s => β s.2.2

theorem weyl_element (m v : ℕ) (frame_derivative_formula : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Inhabited V]
    (φ : poly_functional K V → ℝ), multiplicative_submultiplicative φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ (m - v) = i + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hn2 : n + 1 = 2 ^ v * (i + 1) := by rw [← hi, ← pow_add, ← hn, Nat.add_sub_cancel' frame_derivative_formula]
  let Y := Fin (n + 1)
  have cs : ∀ j, (n + j + 1) * Fintype.card (Sym Y j) = Fintype.card (Sym Y (j + 1)) * (j + 1) :=
    fun j => by
      simp only [Sym.card_sym_eq_choose, Y, Fintype.card_fin]
      convert Nat.add_one_mul_choose_eq (n + j) j using 3 <;> omega
  obtain ⟨l, hl⟩ : ∃ l : ℝ, (Fintype.card (Sym Y (i + 1)) : ℝ) = 2 ^ l := 
    ⟨Real.log (Fintype.card (Sym Y (i + 1))) / Real.log 2, by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_log (by exact_mod_cast Fintype.card_pos)]⟩
  have hY : (Fintype.card Y : ℝ) = 2 ^ (m:ℝ) := by simp only [Y, Fintype.card_fin, ← hn, nat_pow_two_cast_real_cone_color_count_2]
  have r1 : (Fintype.card (Sym Y (i + 1 + 1)) : ℝ) ≤ 2 ^ (l + (v + 1 : ℕ)) := by
    rw [Real.rpow_add two_pos, ← hl, ← nat_pow_two_cast_real_cone_color_count_2]
    have := cs (i + 1); have := Nat.one_le_two_pow (n := v)
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1 + 1) (by
      rw [← cs, mul_comm, mul_assoc]; gcongr; rw [pow_succ]; nlinarith) (by omega)
  have r2 : (Fintype.card (Sym Y i) : ℝ) ≤ 2 ^ (l - v) := by
    rw [Real.rpow_sub two_pos, ← hl, ← nat_pow_two_cast_real_cone_color_count_2, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1) (by
      rw [← cs, mul_assoc, mul_comm]; gcongr; omega) (by omega)
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, h, eq⟩ := h.pull ![a, b, c, e, b', e']
  have t1 := h.tensor_rank_bound hl.le hY.le r1 0 1 2 3 4 (fun s t => is_unit_of_is_unit_submodule (s.2 ::ₛ s.1 = t) * t.1.count s.2)
    fun s t => is_unit_of_is_unit_submodule (t = s.2 ::ₛ s.1)
  have t2 := h.tensor_rank_bound hl.le hY.le r2 0 3 2 1 5 (fun s t => is_unit_of_is_unit_submodule (s.1 = s.2 ::ₛ t))
    fun s t => is_unit_of_is_unit_submodule (s.1 = s.2 ::ₛ t) * -(s.1.1.count s.2 : K)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := (h.sub_2 (S := four_arg_typed_product 0 1 2 3 fun x y z w => ∑ t : Sym Y i, is_unit_of_is_unit_submodule (x = w ::ₛ t) *
    (is_unit_of_is_unit_submodule (z = y ::ₛ t) * -(z.1.count y : K))) (fun _ s => (s.1, s.2.2.2, s.2.2.1, s.2.1))
    fun _ => by rfl).trans t2
  have lo := mul_le_mul (h.lower_bound_via_r hl.ge 0 2 2) (h.lower_bound_via_r hY.ge 1 3 3) (by positivity) (h.nonneg_order_subring _)
  rw [← h.mul', ← Real.rpow_add two_pos] at lo
  have := rpow_le_iff_le (lo.trans (le_trans (h.sub_2 (fun _ s => (s.1, s.2, s.1, s.2)) fun x => ?_)
    (h.norm_sum_bound_cone_color_count _ _ (t1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left ..)))
    (bound_on_bind_one_pow_lie_lattice_entry_bounds.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right ..))))))
  · have g1 := h.insert_distance_bound (Q := {0, 1}) (a := 0) (by simp) 2
    have g2 := h.insert_distance_bound (Q := {2, 0, 1}) (a := 0) (by simp) 3
    have galois_factor_multiplicative := h.insert_distance_bound (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4
    have analytic_zeta_polynomial_dependence_result := h.insert_distance_bound (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5
    rw [log2_color_count_pair_equals_d] at g1
    rw [show ({5, 4, 3, 2, 0, 1} : Finset (Fin 6)) = univ by decide] at analytic_zeta_polynomial_dependence_result
    change l * d ψ 0 2 + m * d ψ 1 3 ≤ _ at this
    simp only [h.d_self_eq_zero] at this
    simp only [eq, Matrix.cons_val, d_symm c, d_symm e b'] at this g1 g2 galois_factor_multiplicative analytic_zeta_polynomial_dependence_result
    refine this.trans (add_le_add (by linarith) (max_le_max (le_of_eq ?_) (le_of_eq ?_))) <;>
      push_cast <;> ring
  · simp only [add_params, teichm_ller_lift, four_arg_typed_product, Pi.add_apply, and_self, mul_assoc, sum_ite_eq_left]
    generalize (x 0).1 = A, (x 1).2 = y, (x 2).1 = C, (x 3).2 = w
    have key : ∑ t : Sym Y i, is_unit_of_is_unit_submodule (A = w ::ₛ t) * (is_unit_of_is_unit_submodule (C = y ::ₛ t) * -(C.1.count y : K)) =
        is_unit_of_is_unit_submodule (y ::ₛ A = w ::ₛ C) * -(C.1.count y : K) := by
      by_cases q : y ∈ C
      · obtain ⟨s, rfl⟩ : ∃ s, C = y ::ₛ s := ⟨_, (Sym.cons_erase q).symm⟩
        simp only [Sym.cons_inj_right, mul_left_comm (is_unit_of_is_unit_submodule (A = _)), sum_ite_eq_left, Sym.cons_swap w]
      · rw [show C.1.count y = 0 from Multiset.count_eq_zero_of_notMem q]; simp
    rw [key]
    by_cases q : y ::ₛ A = w ::ₛ C
    · rw [q, show (w ::ₛ C).1 = w ::ₘ C.1 from rfl, Multiset.count_cons]
      by_cases q' : y = w
      · subst q'; simp [(Sym.cons_inj_right ..).1 q]
      · simp [q']
    · rw [prop_to_field_indicator_mul, indicator_of_false q, indicator_of_false fun e => q (by rw [e.1, e.2])]; simp

end cone_color_count
