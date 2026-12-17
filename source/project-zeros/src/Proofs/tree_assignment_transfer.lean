module

public import Proofs.evaluation_decomposition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : entropy_function_axioms P B G)

theorem ite_congruence {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q)
    {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hp' : p <;> simp_all

theorem ite_conjunction_product {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r}
    (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp_all

theorem ite_equiv_factorization {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> simp_all

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem structure_dominance_transitive_closure.product_transfer [Fintype V'] {S : approximation_data_field_sieve_construction B Z' W' V' X'} {T : approximation_data_field_sieve_construction B Z W V X} {y' : V' → P}
    {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : Val_valid_encoding_pair y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) :
    structure_dominance_transitive_closure S y' T y := by
  classical
  refine structure_dominance_transitive_closure.loc_equiv_product_factorization (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1)
    ((Loc.prod_finite (L := fun v (x' : ∀ v, X' v) (_ : ∀ v, X v) => a v (x' v)) univ fun v _ =>
      kernel_well_defined_on_fibers_weight_system_pairing.depends_on (p := y' v) fun _ _ _ _ h1 _ => by simp only [h1 v rfl]).mul (Loc.subst hg))
    fun z w x => ?_
  rw [apply_kernel_delta_kernel, h]
  simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem structure_dominance_transitive_closure.local_injection_transfer [Nonempty Z'] {S : approximation_data_field_sieve_construction B Z' W' V' X'} {T : approximation_data_field_sieve_construction B Z W V X} {y' : V' → P}
    {y : V → P} (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K}
    (hK : Loc y' y K) (h : ∀ z w x, S z w x =
      if ∀ b, z b ∈ D b then kernel_apply_x K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    structure_dominance_transitive_closure S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b u _ => if u ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← push_forward_commutes_transform]
  funext z' w' x
  simp only [tensor_reindex, quotient_ker_map_first, Fintype.prod_ite_zero, prod_const_one, h]
  split_ifs with hD
  · rw [Fintype.sum_eq_single (fun b => j b (z' b)),
      if_pos fun b => (hj b).leftInvOn_invFunOn (hD b),
      if_pos fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    intro z hz
    refine ite_eq_right_iff.2 fun hf => ?_
    rw [if_neg fun hi => hz (funext fun b => by rw [← hf b, Function.invFunOn_eq (hi b)]), zero_mul]
  · refine (Fintype.sum_eq_zero _ fun z => ite_eq_right_iff.2 fun hf => ?_).symm
    rw [if_neg fun hi => hD fun b => hf b ▸ Function.invFunOn_mem (hi b), zero_mul]

def approximation_step_frobenius_approximation_convergence (node : A → B) (graded_module_and_diophantine_approximation : B → Finset M) : approximation_data_field_sieve_construction B M Unit A fun _ => M :=
  fun z _ x => open Classical in
  if (∀ b, z b ∈ graded_module_and_diophantine_approximation b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem tree_assignment_nonzero_when_nonempty (node : A → B) {graded_module_and_diophantine_approximation : B → Finset M} (h : ∀ b, (graded_module_and_diophantine_approximation b).Nonempty) :
    approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation ≠ 0 := by
  choose m hm using h
  intro h0
  have := congrFun (congrFun (congrFun h0 m) fun _ => ()) fun a => m (node a)
  simp [approximation_step_frobenius_approximation_convergence, hm] at this

theorem tree_extend_leq_original (T : approximation_data_field_sieve_construction B Z W V X) (node : A → B) (graded_module_and_diophantine_approximation : B → Finset M) (y : V ⊕ A → P) :
    structure_dominance_transitive_closure (T.weighted_sum_constrain node graded_module_and_diophantine_approximation) y (product_of_structures T (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation)) y := by
  exact structure_dominance_transitive_closure.map_down (.refl _) (fun w => (w, ())) (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    ite_equiv_factorization Iff.rfl

theorem tree_original_leq_extend (T : approximation_data_field_sieve_construction B Z W V X) (node : A → B) (graded_module_and_diophantine_approximation : B → Finset M) (y : V ⊕ A → P) :
    structure_dominance_transitive_closure (product_of_structures T (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation)) y (T.weighted_sum_constrain node graded_module_and_diophantine_approximation) y := by
  exact structure_dominance_transitive_closure.map_down (.refl _) Prod.fst (g := id) (fun _ _ _ h => h _ rfl) fun _ _ _ =>
    (ite_equiv_factorization Iff.rfl).symm

theorem tree_assignment_monotone_in_sets {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {graded_module_and_diophantine_approximation : B → Finset M} {finset_bound : B → Finset M'} (h : ∀ b, (graded_module_and_diophantine_approximation b).card ≤ (finset_bound b).card) :
    structure_dominance_transitive_closure (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation) pos (approximation_step_frobenius_approximation_convergence node finset_bound) pos := by
  classical
  choose j hjm hji using fun b => (graded_module_and_diophantine_approximation b).finite_toSet.exists_injOn_of_encard_le
    (t := (finset_bound b : Set M')) (by simpa using h b)
  refine structure_dominance_transitive_closure.local_injection_transfer j (graded_module_and_diophantine_approximation ·) hji id
    ((Loc.prod_finite (L := fun a (x' : A → M) (_ : A → M') => if x' a ∈ graded_module_and_diophantine_approximation (node a) then (1 : ℚ) else 0)
      univ fun a _ => kernel_well_defined_on_fibers_weight_system_pairing.depends_on (p := pos a) fun _ _ _ _ h1 _ =>
        congrArg (fun t => if t ∈ graded_module_and_diophantine_approximation (node a) then (1 : ℚ) else 0) (h1 a rfl)).mul
      (Loc.subst (g := fun (x : A → M) a => j (node a) (x a)) fun v _ _ h => by
        simp only [h v rfl])) fun z w x => ?_
  rw [apply_kernel_delta_kernel]
  simp only [approximation_step_frobenius_approximation_convergence, Fintype.prod_ite_zero, prod_const_one, Finset.mem_coe]
  by_cases hz : ∀ b, z b ∈ graded_module_and_diophantine_approximation b
  · rw [if_pos hz]
    exact ite_conjunction_product ⟨fun ⟨_, hx⟩ => ⟨fun a => hx a ▸ hz _, fun b => hjm b (hz b),
      fun a => by rw [hx a]⟩, fun ⟨hx, _, he⟩ => ⟨hz, fun a => hji _ (hx a) (hz _) (he a)⟩⟩
  · rw [if_neg hz, if_neg fun h => hz h.1]

theorem tree_assignment_product_equivalence {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (graded_module_and_diophantine_approximation : B → Finset M)
    (finset_bound : B → Finset M') :
    structure_dominance_transitive_closure (approximation_step_frobenius_approximation_convergence node fun b => graded_module_and_diophantine_approximation b ×ˢ finset_bound b) pos ((approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation).of_product (approximation_step_frobenius_approximation_convergence node finset_bound)) pos ∧
      structure_dominance_transitive_closure ((approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation).of_product (approximation_step_frobenius_approximation_convergence node finset_bound)) pos (approximation_step_frobenius_approximation_convergence node fun b => graded_module_and_diophantine_approximation b ×ˢ finset_bound b) pos := by
  have h : ∀ z w x, approximation_step_frobenius_approximation_convergence node (fun b => graded_module_and_diophantine_approximation b ×ˢ finset_bound b) z w x =
      (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation).of_product (approximation_step_frobenius_approximation_convergence node finset_bound) z (fun _ => ((), ())) x := by
    intro z w x
    simp only [approximation_data_field_sieve_construction.of_product, entropy_decomposition_determinant.of_product, approximation_step_frobenius_approximation_convergence]
    exact ite_conjunction_product (by simp only [mem_product, Prod.ext_iff, forall_and]; tauto)
  exact ⟨structure_dominance_transitive_closure.map_down (.refl _) (fun _ => ((), ())) (g := id) (fun _ _ _ h => h _ rfl) h,
    structure_dominance_transitive_closure.map_down (.refl _) (fun _ => ()) (g := id) (fun _ _ _ h => h _ rfl) fun z _ x =>
      (h z _ x).symm⟩

def bool_filter_at_node (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem singleton_indicator_characterization {b : B} {z : B → Bool} :
    (∀ b', z b' ∈ bool_filter_at_node b b') ↔ ∀ b', b' ≠ b → z b' = false := by
  exact forall_congr' fun b' => by by_cases h : b' = b <;> simp [bool_filter_at_node, h]

theorem fiber_leq_singleton_indicator (node : A → B) (pos : A → P) (b : B) :
    structure_dominance_transitive_closure (approximation_data_field_sieve_construction.weighted_sum_indicator_weighted_sum_operations b {a // node a = b}) (fun a => pos a) (approximation_step_frobenius_approximation_convergence node (bool_filter_at_node b)) pos := by
  classical
  refine structure_dominance_transitive_closure.map_down (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' hx => by
      show dite _ _ _ = dite _ _ _
      split
      exacts [hx _ rfl, rfl]) fun z w x => ?_
  simp only [approximation_data_field_sieve_construction.weighted_sum_indicator_weighted_sum_operations, approximation_step_frobenius_approximation_convergence, Equiv.refl_apply, id, singleton_indicator_characterization]
  refine ite_congruence ⟨fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  · by_cases ha : node a = b
    · rw [dif_pos ha, h2, ha]
    · rw [dif_neg ha, h1 _ ha]
  · have := h2 a.1
    rwa [dif_pos a.2, a.2] at this

theorem singleton_indicator_leq_fiber (node : A → B) (pos : A → P) (b : B) :
    structure_dominance_transitive_closure (approximation_step_frobenius_approximation_convergence node (bool_filter_at_node b)) pos (approximation_data_field_sieve_construction.weighted_sum_indicator_weighted_sum_operations b {a // node a = b}) fun a => pos a := by
  classical
  refine structure_dominance_transitive_closure.product_transfer (.refl _) id (fun a t => if node a ≠ b → t = false then 1 else 0)
    (g := fun x a => x a.1) (fun v _ _ h => h v.1 rfl) fun z w x => ?_
  simp only [approximation_step_frobenius_approximation_convergence, approximation_data_field_sieve_construction.weighted_sum_indicator_weighted_sum_operations, Fintype.prod_ite_zero, prod_const_one, Equiv.refl_apply, id,
    singleton_indicator_characterization]
  refine ite_conjunction_product ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (h2 a).trans (h1 _ ha), h1,
    fun a => (h2 a).trans (by rw [a.2])⟩, fun ⟨h0, h1, h2⟩ => ⟨h1, fun a => ?_⟩⟩
  by_cases ha : node a = b
  · exact (h2 ⟨a, ha⟩).trans (by rw [ha])
  · exact (h0 a ha).trans (h1 _ ha).symm

theorem linear_inequality_cancel_weight_system_pairing {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  push_neg at hab
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 hab)] at hn
  linarith [h n]

theorem mu_is_logarithmic (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) :
    μ k = μ 2 / Real.log 2 * Real.log k := by
  have h1 : μ 1 = 0 := by simpa using mul 1 1 one_pos one_pos
  have hp : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, mul _ _ (pow_pos ha n) ha, ih]; push_cast; ring
  have hl := Real.log_pos one_lt_two
  have h2 : 0 ≤ μ 2 := by linarith [mono 1 2 one_pos one_le_two]
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne']
  refine le_antisymm (linear_inequality_cancel_weight_system_pairing (C := μ 2 * Real.log 2) fun n => ?_)
    (linear_inequality_cancel_weight_system_pairing (C := μ 2 * Real.log 2) fun n => ?_)
  all_goals
    have main_result_q_submodule_and_formal_series := pow_pos hk n
    have hlo := Nat.pow_log_le_self 2 main_result_q_submodule_and_formal_series.ne'
    have hhi := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    have a1 := mono _ _ (pow_pos two_pos _) hlo
    have a2 := mono _ _ main_result_q_submodule_and_formal_series hhi
    have choice_2_aI1_n1_le_k0_2T := Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).2 hlo)
    have choice_a_n1_bound := Real.log_le_log (by exact_mod_cast main_result_q_submodule_and_formal_series) ((Nat.cast_le (α := ℝ)).2 hhi)
    simp only [hp _ _ hk, hp _ _ two_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ]
      at a1 a2 choice_2_aI1_n1_le_k0_2T choice_a_n1_bound
    nlinarith [mul_le_mul_of_nonneg_right a1 hl.le, mul_le_mul_of_nonneg_right a2 hl.le,
      mul_le_mul_of_nonneg_left choice_2_aI1_n1_le_k0_2T h2, mul_le_mul_of_nonneg_left choice_a_n1_bound h2]

def fin_range_of_card (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem fin_range_card_equals_value (m : B → ℕ) (b : B) : (fin_range_of_card m b).card = m b := by
  simp [fin_range_of_card]

theorem tree_assignment_val_equal_card {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B)
    (pos : A → P)
    {graded_module_and_diophantine_approximation : B → Finset M} {finset_bound : B → Finset M'} (h : ∀ b, (graded_module_and_diophantine_approximation b).card = (finset_bound b).card) :
    ψ.val (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation) pos = ψ.val (approximation_step_frobenius_approximation_convergence node finset_bound) pos := by
  exact val_eq_under_mutual_morphism ψ (tree_assignment_monotone_in_sets node pos fun b => (h b).le) (tree_assignment_monotone_in_sets node pos fun b => (h b).ge)

theorem tree_assignment_val_formula (node : A → B) (pos : A → P) {graded_module_and_diophantine_approximation : B → Finset M} (hM : ∀ b, (graded_module_and_diophantine_approximation b).Nonempty) :
    ψ.val (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation) pos =
      ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (graded_module_and_diophantine_approximation b).card := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · have : IsEmpty A := ⟨fun a => isEmptyElim (node a)⟩
    rw [show approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation = indicator_map default 1 by ext; simp [approximation_step_frobenius_approximation_convergence, indicator_map]; exact Subsingleton.elim _ _,
      Finset.univ_eq_empty, Finset.sum_empty]
    exact le_antisymm ((val_monotone_under_morphism ψ (morphism_from_data_tuple _ 1 pos Empty.elim)).trans_eq (val_of_empty_indexed_tower_is_zero ψ 1 _))
      (s_nonneg ψ _ _)
  haveI : Nonempty M := ⟨(hM b₀).choose⟩
  set lam : (B → ℕ) → ℝ := fun m => ψ.val (approximation_step_frobenius_approximation_convergence node (fin_range_of_card m)) pos
  have jacobian_eq : ∀ {M' : Type} [Fintype M'] [Nonempty M'] (finset_bound : B → Finset M'),
      ψ.val (approximation_step_frobenius_approximation_convergence node finset_bound) pos = lam fun b => (finset_bound b).card := fun finset_bound =>
    tree_assignment_val_equal_card ψ node pos fun b => (fin_range_card_equals_value (fun b => (finset_bound b).card) b).symm
  have hmono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    val_monotone_under_morphism ψ (tree_assignment_monotone_in_sets node pos fun b => by rw [fin_range_card_equals_value, fin_range_card_equals_value]; exact h b)
  have kernel_nonzero_2 : ∀ m : B → ℕ, (∀ b, 0 < m b) → approximation_step_frobenius_approximation_convergence node (fin_range_of_card m) ≠ 0 := fun m hm =>
    tree_assignment_nonzero_when_nonempty node fun b => card_pos.1 (by rw [fin_range_card_equals_value]; exact hm b)
  have bound_add_diophantine_approximation_bounds_7 : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) →
      lam (m * m') = lam m + lam m' := by
    intro m m' hm hm'
    have e1 : ψ.val (approximation_step_frobenius_approximation_convergence node fun b => fin_range_of_card m b ×ˢ fin_range_of_card m' b) pos = lam (m * m') := by
      rw [jacobian_eq (fun b => fin_range_of_card m b ×ˢ fin_range_of_card m' b)]
      congr 1; funext b; simp [card_product, fin_range_card_equals_value]
    rw [← e1, val_eq_under_mutual_morphism ψ (tree_assignment_product_equivalence node pos _ _).1 (tree_assignment_product_equivalence node pos _ _).2,
      ψ.mul pos (kernel_nonzero_2 m hm) (kernel_nonzero_2 m' hm')]
  have h1 : lam 1 = 0 := by simpa using bound_add_diophantine_approximation_bounds_7 1 1 (fun _ => one_pos) fun _ => one_pos
  have hms : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < (Pi.mulSingle b k : B → ℕ) b' :=
    fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs
    exacts [hk, one_pos]
  have sieve_exists : ∀ b (k : ℕ), 0 < k →
      lam (Pi.mulSingle b k) = ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := by
    intro b k hk
    have e : lam (Pi.mulSingle b 2) = ψ.val (approximation_step_frobenius_approximation_convergence node (bool_filter_at_node b)) pos := by
      rw [jacobian_eq (bool_filter_at_node b)]
      congr 1; funext b'; by_cases h : b' = b <;> simp [bool_filter_at_node, h, Pi.mulSingle_apply]
    rw [mu_is_logarithmic (fun k => lam (Pi.mulSingle b k)) (fun a a' ha ha' => by
        rw [← bound_add_diophantine_approximation_bounds_7 _ _ (hms b a ha) (hms b a' ha'), Pi.mulSingle_mul])
      (fun a a' _ h => hmono _ _ (Pi.mulSingle_mono b h)) hk, e,
      val_eq_under_mutual_morphism ψ (singleton_indicator_leq_fiber node pos b) (fiber_leq_singleton_indicator node pos b), entropy_function_axioms.I]
  have H_product_rule : ∀ m : B → ℕ, (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) =
        ∑ b ∈ s, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (m b) := by
    intro m hm s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, bound_add_diophantine_approximation_bounds_7 _ _ (hms a _ (hm a)) ?_, sieve_exists a _ (hm a), ih]
      intro b
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => hms i _ (hm i) b
  rw [jacobian_eq graded_module_and_diophantine_approximation, ← H_product_rule _ (fun b => card_pos.2 (hM b)), univ_prod_mulSingle]

theorem complexity_additive_formula {T : approximation_data_field_sieve_construction B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (graded_module_and_diophantine_approximation : B → Finset M) (hM : ∀ b, (graded_module_and_diophantine_approximation b).Nonempty) :
    ψ.val (T.weighted_sum_constrain node graded_module_and_diophantine_approximation) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (graded_module_and_diophantine_approximation b).card := by
  rw [val_eq_under_mutual_morphism ψ (tree_extend_leq_original T node graded_module_and_diophantine_approximation _) (tree_original_leq_extend T node graded_module_and_diophantine_approximation _),
    tensor_val_additive ψ h0 (tree_assignment_nonzero_when_nonempty node hM) y pos, tree_assignment_val_formula ψ node pos hM]

theorem fisher_info_monotone_under_map {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (val_monotone_under_morphism ψ (structure_dominance_transitive_closure.loc_equiv_product_factorization (fun _ => .refl _) (fun _ _ => id)
    (fun _ _ _ => 1) (Loc.prod_finite (L := fun a (x' : A' → Bool) (x : A → Bool) =>
      if x' a = x (f a) then (1 : ℚ) else 0) univ fun a _ => kernel_well_defined_on_fibers_weight_system_pairing.depends_on (p := pos (f a))
        fun _ _ _ _ h1 h2 =>
          congrArg₂ (fun s t => if s = t then (1 : ℚ) else 0) (h1 a rfl) (h2 (f a) rfl))
      fun z w x' => ?_))
    (Real.log_pos one_lt_two).le
  simp only [Equiv.refl_apply, id, prod_const_one, one_mul, kernel_apply_x, approximation_data_field_sieve_construction.weighted_sum_indicator_weighted_sum_operations]
  rw [Fintype.sum_eq_single (fun _ => z b) fun x hx =>
    mul_eq_zero_of_right _ (if_neg fun h => hx (funext h.2))]
  simp only [Fintype.prod_ite_zero, prod_const_one]
  exact ite_conjunction_product (by tauto)

theorem index_invariant_under_surjection {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  refine le_antisymm (fisher_info_monotone_under_map ψ b pos f) ?_
  have := fisher_info_monotone_under_map ψ b (pos ∘ f) (Function.surjInv hf)
  rwa [show (pos ∘ f) ∘ Function.surjInv hf = pos from
    funext fun a => by simp [Function.surjInv_eq hf]] at this

theorem g_bounded_by_index {F : valuation_class_entropy_decomposition_determinant_3 P} (hF : ψ.entropy_compatibility F id id) (b : B) (pos : A → P) :
    F.g pos ≤ ψ.I b pos := by
  classical
  rw [valuation_class_entropy_decomposition_determinant_3.g, entropy_function_axioms.I]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main (of_finset_x (A := Bool) (univ : Finset A)) pos fun u => isEmptyElim u]
    exact s_nonneg ψ _ _
  have he : of_finset_x (A := Bool) (univ : Finset A) =
      (approximation_data_field_sieve_construction.weighted_sum_indicator_weighted_sum_operations b A).loc_product_form_transfer (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [approximation_data_field_sieve_construction.loc_product_form_transfer, prod_const_one, one_mul, approximation_data_field_sieve_construction.weighted_sum_indicator_weighted_sum_operations]
    rw [Fintype.sum_eq_single (Function.update (fun _ => false) b (x a₀)) fun z hz => ?_]
    · simp only [of_finset_x, mem_univ, true_implies, forall_const, Function.update_self]
      exact ite_congruence ⟨fun h => ⟨fun b' hb' => Function.update_of_ne hb' _ _, fun a => h a a₀⟩,
        fun ⟨_, h⟩ u v => (h u).trans (h v).symm⟩
    exact if_neg fun ⟨h1, h2⟩ => hz (funext fun b' => if hb : b' = b then by subst hb; simp [h2 a₀]
      else by simp [h1 b' hb, Function.update_of_ne hb])
  exact (hF _ pos).symm.trans_le (by rw [he]; exact dist_cubic_root_bound ψ _ pos _ _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
