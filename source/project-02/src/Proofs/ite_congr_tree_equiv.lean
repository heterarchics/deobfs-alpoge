module

public import Proofs.psi_val_subadditivity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : entropy_function_axioms P B G)

theorem ite_congr_of_iff_setoid_quotient_action {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq' : q <;> simp [h, hq']

theorem ite_and_product {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r} (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp [h, hp', hq']

theorem ite_iff_mul_indicator {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq' : q <;> simp [h, hq']

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem structure_dominance_transitive_closure.of_product_decomposition [Fintype V'] {S : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X'} {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} {y' : V' → P} {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : Val_valid_encoding_pair y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : structure_dominance_transitive_closure S y' T y := by
  classical
  refine structure_dominance_transitive_closure.equivalence_of_reindexed_product (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) ((Loc.finprod_2 univ (L := fun v x _ => a v (x v))
    fun v _ => kernel_well_defined_on_fiber.center_subring (p := y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, kernel_apply_indicator]; simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem structure_dominance_transitive_closure.of_injection_decomposition [Nonempty Z'] {S : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X'} {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} {y' : V' → P} {y : V → P}
    (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K} (hK : Loc y' y K)
    (h : ∀ z w x, S z w x = if ∀ b, z b ∈ D b then kernel_apply_x K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    structure_dominance_transitive_closure S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← tensor_reindex_commutes_variable_change]
  funext z w x
  simp only [h, tensor_reindex, tensor_variable_change, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD : ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl

def approximation_step_frobenius_approximation_convergence (node : A → B) (graded_module_and_diophantine_approximation : B → Finset M) : good_tuple_structure_truncated_gauge_approximation B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ graded_module_and_diophantine_approximation b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem node_constraint_indicator_nonzero (node : A → B) {graded_module_and_diophantine_approximation : B → Finset M} (h : ∀ b, (graded_module_and_diophantine_approximation b).Nonempty) : approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation ≠ 0 := by
  choose z hz using h
  exact tensor_nonzero_iff_exists_nonzero.2 ⟨z, default, fun a => z (node a), by simp [approximation_step_frobenius_approximation_convergence, hz]⟩

theorem tree_equiv_of_subtree_equiv (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (node : A → B) (graded_module_and_diophantine_approximation : B → Finset M) (y : V ⊕ A → P) :
    structure_dominance_transitive_closure (T.weighted_sum_constrain node graded_module_and_diophantine_approximation) y (wittPair_on_direct_sum T (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation)) y :=
  structure_dominance_transitive_closure.pullback_finite (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => ite_iff_mul_indicator Iff.rfl

theorem tree_equiv_of_subtree_equiv_symm (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (node : A → B) (graded_module_and_diophantine_approximation : B → Finset M) (y : V ⊕ A → P) :
    structure_dominance_transitive_closure (wittPair_on_direct_sum T (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation)) y (T.weighted_sum_constrain node graded_module_and_diophantine_approximation) y :=
  structure_dominance_transitive_closure.pullback_finite (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (ite_iff_mul_indicator Iff.rfl).symm

theorem equiv_of_card_le {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {graded_module_and_diophantine_approximation : B → Finset M} {finset_bound : B → Finset M'} (h : ∀ b, (graded_module_and_diophantine_approximation b).card ≤ (finset_bound b).card) :
    structure_dominance_transitive_closure (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation) pos (approximation_step_frobenius_approximation_convergence node finset_bound) pos := by
  classical
  choose j hm hj using fun b => (graded_module_and_diophantine_approximation b).finite_toSet.exists_injOn_of_encard_le (t := (finset_bound b : Set M'))
    (by simpa using h b)
  refine structure_dominance_transitive_closure.of_injection_decomposition j (fun b => graded_module_and_diophantine_approximation b) hj id ((Loc.finprod_2 univ
    (L := fun a (x : A → M) (_ : A → M') => if x a ∈ graded_module_and_diophantine_approximation (node a) then (1 : ℚ) else 0) fun a _ =>
    kernel_well_defined_on_fiber.center_subring (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (Val_valid_encoding_pair.map_of_injective_2 (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [kernel_apply_indicator]
  simp only [approximation_step_frobenius_approximation_convergence, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz : ∀ b, z b ∈ graded_module_and_diophantine_approximation b
  · have hz' : ∀ b, j b (z b) ∈ finset_bound b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine ite_congr_of_iff_setoid_quotient_action ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]

theorem equiv_product_of_trees {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (graded_module_and_diophantine_approximation : B → Finset M)
    (finset_bound : B → Finset M') :
    structure_dominance_transitive_closure (approximation_step_frobenius_approximation_convergence node fun b => graded_module_and_diophantine_approximation b ×ˢ finset_bound b) pos ((approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation).add_params (approximation_step_frobenius_approximation_convergence node finset_bound)) pos ∧
      structure_dominance_transitive_closure ((approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation).add_params (approximation_step_frobenius_approximation_convergence node finset_bound)) pos (approximation_step_frobenius_approximation_convergence node fun b => graded_module_and_diophantine_approximation b ×ˢ finset_bound b) pos := by
  have key : ∀ z w w' x, (approximation_step_frobenius_approximation_convergence node fun b => graded_module_and_diophantine_approximation b ×ˢ finset_bound b) z w x = (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation).add_params (approximation_step_frobenius_approximation_convergence node finset_bound) z w' x := by
    intro z w w' x
    refine ite_and_product ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨structure_dominance_transitive_closure.pullback_finite (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    structure_dominance_transitive_closure.pullback_finite (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩

def bool_filter_at_node (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem bool_filter_at_node_membership {b : B} {z : B → Bool} : (∀ b', z b' ∈ bool_filter_at_node b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [bool_filter_at_node, h]

theorem equiv_singleton_fiber_to_bool_tree (node : A → B) (pos : A → P) (b : B) :
    structure_dominance_transitive_closure (good_tuple_structure_truncated_gauge_approximation.weighted_sum_indicator_weighted_sum_operations b {a // node a = b}) (fun a => pos a) (approximation_step_frobenius_approximation_convergence node (bool_filter_at_node b)) pos := by
  refine structure_dominance_transitive_closure.pullback_finite (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h : node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [good_tuple_structure_truncated_gauge_approximation.weighted_sum_indicator_weighted_sum_operations, approximation_step_frobenius_approximation_convergence, bool_filter_at_node_membership, Equiv.refl_apply]
    refine ite_congr_of_iff_setoid_quotient_action (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h : node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a

theorem equiv_bool_tree_to_singleton_fiber (node : A → B) (pos : A → P) (b : B) :
    structure_dominance_transitive_closure (approximation_step_frobenius_approximation_convergence node (bool_filter_at_node b)) pos (good_tuple_structure_truncated_gauge_approximation.weighted_sum_indicator_weighted_sum_operations b {a // node a = b}) fun a => pos a := by
  classical
  refine structure_dominance_transitive_closure.of_product_decomposition (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (Val_valid_encoding_pair.map_of_injective_2 (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [good_tuple_structure_truncated_gauge_approximation.weighted_sum_indicator_weighted_sum_operations, approximation_step_frobenius_approximation_convergence, bool_filter_at_node_membership, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine ite_and_product ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h : node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]

theorem le_of_mul_le_add_const {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  have hp : 0 < a - b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

theorem mu_is_log_scale (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) : μ k = μ 2 / Real.log 2 * Real.log k := by
  have one : μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have power_2 : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have q_times_H1_times_exp_le_H1_pi : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ μ 2 / Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) q_times_H1_times_exp_le_H1_pi.le
  have e2 : μ 2 = μ 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ q_times_H1_times_exp_le_H1_pi.ne').symm
  set c := μ 2 / Real.log 2
  have key : ∀ n : ℕ, ∃ j : ℕ, j * μ 2 ≤ n * μ k ∧ n * μ k ≤ (j + 1) * μ 2 ∧
      j * Real.log 2 ≤ n * Real.log k ∧ n * Real.log k ≤ (j + 1) * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    set j := Nat.log 2 (k ^ n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have exponential_size_bound := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have product_le_exponential := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [power_2 _ _ two_pos, power_2 _ _ hk] at a1 a2
    push_cast at a2 exponential_size_bound product_le_exponential
    rw [Real.log_pow, Real.log_pow] at exponential_size_bound product_le_exponential
    push_cast at product_le_exponential
    exact ⟨j, a1, a2, exponential_size_bound, product_le_exponential⟩
  refine le_antisymm (le_of_mul_le_add_const (C := μ 2) fun n => ?_) (le_of_mul_le_add_const (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, exponential_size_bound, -⟩ := key n
    have := mul_le_mul_of_nonneg_left exponential_size_bound hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, product_le_exponential⟩ := key n
    have := mul_le_mul_of_nonneg_left product_le_exponential hc
    rw [e2] at a1 ⊢; linarith

def fin_range_of_card (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem fin_range_of_card_eq (m : B → ℕ) (b : B) : (fin_range_of_card m b).card = m b := by simp [fin_range_of_card]

theorem val_depends_only_on_card {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {graded_module_and_diophantine_approximation : B → Finset M} {finset_bound : B → Finset M'} (h : ∀ b, (graded_module_and_diophantine_approximation b).card = (finset_bound b).card) :
    ψ.val (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation) pos = ψ.val (approximation_step_frobenius_approximation_convergence node finset_bound) pos :=
  valuation_antisymmetric ψ (equiv_of_card_le node pos fun b => (h b).le) (equiv_of_card_le node pos fun b => (h b).ge)

theorem val_formula_sum_log_card (node : A → B) (pos : A → P) {graded_module_and_diophantine_approximation : B → Finset M} (hM : ∀ b, (graded_module_and_diophantine_approximation b).Nonempty) :
    ψ.val (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation) pos = ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (graded_module_and_diophantine_approximation b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((valuation_monotone_under_relation ψ ?_).trans (valuation_of_trivial_map_is_zero ψ 1 Empty.elim).le) (nonneg_order_subring ..)
    refine structure_dominance_transitive_closure.equivalence_of_reindexed_product (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ => 1) Loc.multiset_nil fun z w x => ?_
    have : IsEmpty A := node.isEmpty
    simp [approximation_step_frobenius_approximation_convergence, kernel_apply_x, trivial_map_with_valuation, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const]
  have : Nonempty M := ⟨(hM b₀).choose⟩
  let lam : (B → ℕ) → ℝ := fun m => ψ.val (approximation_step_frobenius_approximation_convergence node (fin_range_of_card m)) pos
  have ne : ∀ {m : B → ℕ}, (∀ b, 0 < m b) → approximation_step_frobenius_approximation_convergence node (fin_range_of_card m) ≠ 0 := fun h =>
    node_constraint_indicator_nonzero node fun b => card_pos.1 (by rw [fin_range_of_card_eq]; exact h b)
  have mul : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m * m') = lam m + lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← valuation_antisymmetric ψ (equiv_product_of_trees ..).1 (equiv_product_of_trees ..).2]
    exact val_depends_only_on_card ψ node pos fun b => by simp [fin_range_of_card_eq]
  have mono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    valuation_monotone_under_relation ψ (equiv_of_card_le node pos fun b => by simpa only [fin_range_of_card_eq] using h b)
  have pos1 : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single : ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := fun b k hk => by
    have := mu_is_log_scale (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, entropy_function_axioms.I, valuation_antisymmetric ψ (equiv_singleton_fiber_to_bool_tree node pos b) (equiv_bool_tree_to_singleton_fiber node pos b)]
    congr 2
    refine val_depends_only_on_card ψ node pos fun b' => ?_
    rw [fin_range_of_card_eq, Pi.mulSingle_apply, bool_filter_at_node]
    split_ifs <;> simp
  have all : ∀ (m : B → ℕ), (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (graded_module_and_diophantine_approximation b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [val_depends_only_on_card ψ node pos fun b => (fin_range_of_card_eq (fun b => (graded_module_and_diophantine_approximation b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))

theorem complexity_additive_formula {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (graded_module_and_diophantine_approximation : B → Finset M) (hM : ∀ b, (graded_module_and_diophantine_approximation b).Nonempty) :
    ψ.val (T.weighted_sum_constrain node graded_module_and_diophantine_approximation) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (graded_module_and_diophantine_approximation b).card := by
  rw [valuation_antisymmetric ψ (tree_equiv_of_subtree_equiv ..) (tree_equiv_of_subtree_equiv_symm ..), tensor_product_val_additive ψ h0 (node_constraint_indicator_nonzero node hM), val_formula_sum_log_card ψ node pos hM]

theorem I_nonneg (b : B) (pos : A → P) : 0 ≤ ψ.I b pos := div_nonneg (nonneg_order_subring ..) (Real.log_pos one_lt_two).le

theorem fisher_info_monotone_under_map {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (valuation_monotone_under_relation ψ ?_) (Real.log_pos one_lt_two).le
  refine structure_dominance_transitive_closure.equivalence_of_reindexed_product (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.finprod_2 univ
    (L := fun a (x' : A' → Bool) (x : A → Bool) => if x' a = x (f a) then (1 : ℚ) else 0) fun a _ =>
    kernel_well_defined_on_fiber.center_subring (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl, h' (f a) rfl]) fun z w x => ?_
  simp only [kernel_apply_x, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [good_tuple_structure_truncated_gauge_approximation.weighted_sum_indicator_weighted_sum_operations, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact ite_congr_of_iff_setoid_quotient_action and_comm
  · rw [good_tuple_structure_truncated_gauge_approximation.weighted_sum_indicator_weighted_sum_operations, ite_eq_right fun h => hx (funext h.2), mul_zero]

theorem info_measure_eq_under_surjection {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (fisher_info_monotone_under_map ψ b pos f) ?_
  have := fisher_info_monotone_under_map ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this

theorem functional_bounded_by_info_measure {F : valuation_class_entropy_decomposition_determinant_2 P} (hF : ψ.derivation_extension_property_derivation_valuation_extension F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [valuation_class_entropy_decomposition_determinant_2.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => isEmptyElim u, zero_div]
    exact I_nonneg ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have : constant_on_finset_indicator (A := Bool) (univ : Finset A) = (good_tuple_structure_truncated_gauge_approximation.weighted_sum_indicator_weighted_sum_operations b A).weighted_sum_eval_weighted_sum_operations (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [good_tuple_structure_truncated_gauge_approximation.weighted_sum_eval_weighted_sum_operations, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [constant_on_finset_indicator, good_tuple_structure_truncated_gauge_approximation.weighted_sum_indicator_weighted_sum_operations, mem_univ, forall_const, Pi.single_eq_same]
      exact ite_congr_of_iff_setoid_quotient_action ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb : b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact complexity_monotone_under_map ..

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
