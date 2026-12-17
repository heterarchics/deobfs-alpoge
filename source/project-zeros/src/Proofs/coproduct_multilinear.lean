module

public import Proofs.tree_assignment_transfer

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : entropy_function_axioms P B G)

def sum_coprincipal_collapse {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_product_split_unit {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)]
    (L : ∀ p, E p → R) (c : E (.inr ())) (h1 : L (.inr ()) c = 1)
    (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y =
      ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (sum_coprincipal_collapse y c) := by
  rw [← (Equiv.sumPiEquivProdPi E).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => (Fintype.sum_eq_single (fun _ => c) fun z hz => ?_).trans ?_
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hz
    rw [Fintype.prod_sum_type, Finset.prod_eq_zero (Finset.mem_univ u) (h0 _ hu), mul_zero,
      zero_mul]
  · rw [Fintype.prod_sum_type,
      show (Equiv.sumPiEquivProdPi E).symm (y, fun _ => c) = sum_coprincipal_collapse y c from
        funext fun p => by rcases p with v | ⟨⟩ <;> rfl]
    simp [sum_coprincipal_collapse, h1]

def flat (T : approximation_data_field_sieve_construction B Z W V X) (x : ∀ p, sum_type_family X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def poly_matrix_from_family {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, sum_type_family X (fun _ : Unit => Λ) p → sum_type_family Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem map_gen_x (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)]
    {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : approximation_data_field_sieve_construction B Z W V X} {T : approximation_data_field_sieve_construction B Z W V Y}
    (h : ∀ z w, polynomial_interpolation_condition_entropy_decomposition_determinant_3 A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd : polynomial_interpolation_condition_entropy_decomposition_determinant_3 (poly_matrix_from_family ((B → Z) × (B → W)) A) e (flat S) (flat T) := by
    intro x i hi
    rw [sum_product_split_unit (fun p => poly_matrix_from_family _ A p (x p)) (x (.inr ())) (by simp [poly_matrix_from_family])
      (fun b hb => by simp [poly_matrix_from_family, hb]) fun y => Polynomial.C (flat T y)]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := polynomial_interpolation_condition_entropy_decomposition_determinant_3.exists_bounded_degree_polynomial_factorization (poly_matrix_from_family ((B → Z) × (B → W)) A) e (.inl v₀)
  refine log_comparison_implies_inequality D hG.le fun n => ?_
  obtain ⟨L, complexification_tensor_lift, hL2⟩ := hD n
  have hL := fun j => complexification_tensor_lift j (.inr ()) (by simp) (fun a b => if b = a then 1 else 0)
    fun _ _ => by simp only [poly_matrix_from_family]; congr
  let R : Fin (D * n + 1) → approximation_data_field_sieve_construction B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
    fun j z w => factor_sum_product (fun v => L j (.inl v)) (T.power_2 n z w)
  have hR : S.power_2 n = ∑ j, R j := by
    funext z w x
    simp only [Finset.sum_apply]
    refine (congrFun (hL2 _ _ hd) (sum_coprincipal_collapse x fun i => (fun b => z b i, fun b => w b i))).trans ?_
    rw [Finset.sum_apply]
    refine Fintype.sum_congr _ _ fun j =>
      sum_product_split_unit (E := fun p => Fin n → sum_type_family Y (fun _ : Unit => _) p) _
        (fun i => (fun b => z b i, fun b => w b i)) ?_ ?_ _
    · show L j (.inr ()) _ _ = 1
      rw [hL j]; simp [sum_coprincipal_collapse]
    · intro b hb
      show L j (.inr ()) _ _ = 0
      rw [hL j]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [← weight_system_pairing.pow ψ S y n, ← weight_system_pairing.pow ψ T y n, hR]
  by_cases h0 : ∑ j, R j = 0
  · rw [h0, ψ.zero]
    exact add_nonneg (s_nonneg ψ _ _) (mul_nonneg hG.le (Real.log_natCast_nonneg _))
  · simpa using
      sum_beta_bound ψ hG R y (fun j hj => ψ.res y ⟨fun v => L j (.inl v), fun _ _ _ => rfl⟩ hj) h0

variable {F : valuation_class_entropy_decomposition_determinant_3 P}

theorem val_additive_decomposition_weight_system_pairing_3 (hF : ψ.entropy_compatibility F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : approximation_data_field_sieve_construction B Z W V X}
    (hT : T ≠ 0) {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => of_product (T z w) U : approximation_data_field_sieve_construction B Z W V _) y = ψ.val T y + F.val (mk_problem_instance U y) := by
  refine (val_eq_under_mutual_morphism ψ (T := T.of_product (approximation_data_field_sieve_construction.weighted_sum_const B U)) (y := y) ?_ ?_).trans ?_
  · exact structure_dominance_transitive_closure.map_down (Equiv.prodPUnit Z).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
      fun _ _ _ => rfl
  · exact structure_dominance_transitive_closure.map_down (Equiv.prodPUnit Z) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  · rw [ψ.mul y hT (embedding_nonzero_iff.2 hU)]
    exact congrArg _ (hF U y)

def finset_index_select (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem nonempty_weight_system_pairing (m : ℕ) [NeZero m] (b b' : B) : (finset_index_select m b b').Nonempty := by
  unfold finset_index_select
  split_ifs <;> simp

theorem val_equals_I_times_log (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (approximation_step_frobenius_approximation_convergence (fun _ : A => b) (finset_index_select m b)) pos = ψ.I b pos * Real.log m := by
  rw [tree_assignment_val_formula ψ _ pos (nonempty_weight_system_pairing m b),
    Fintype.sum_eq_single b fun b' hb => by simp [finset_index_select, hb],
    show finset_index_select m b b = univ from if_pos rfl, card_univ, Fintype.card_fin]
  congr 1
  exact index_invariant_under_surjection ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩

theorem option_elim_I_bound (hG : 0 < G) (hF : ψ.entropy_compatibility F id id) [Nonempty A] (b : B) (pos : A → P)
    (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  set yo : Option A → P := fun o => o.elim q pos
  set S := (univ : Finset A).map Function.Embedding.some
  have hq : none ∉ S := by simp [S]
  let T' : approximation_data_field_sieve_construction B (Fin m) Unit (Option A) fun _ => Fin m :=
    fun z w x => approximation_step_frobenius_approximation_convergence (fun _ : A => b) (finset_index_select m b) z w fun a => x (some a)
  have hT' : T' ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := nonzero_iff_exists_nonzero_value.1 (tree_assignment_nonzero_when_nonempty (fun _ : A => b) (nonempty_weight_system_pairing m b))
    exact nonzero_iff_exists_nonzero_value.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := coloring_polynomial_construction m S (by simp [S]) none hq fun _ => id
  have h1 := map_gen_x ψ hG (S := fun z w => tensor_X_extension S none (fun _ => id) (T' z w))
    (fun z w => hrel (T' z w) fun x hx u hu v boolean_component_weight => by
      simp only [T', approximation_step_frobenius_approximation_convergence] at hx
      split_ifs at hx with hl
      · obtain _ | a := u; · exact absurd hu hq
        obtain _ | a' := v; · exact absurd boolean_component_weight hq
        exact (hl.2 a).trans (hl.2 a').symm
      · exact absurd rfl hx) yo
  have h2 := val_monotone_under_morphism ψ (y' := yo) (y := yo) (S := fun z w =>
      of_product (approximation_step_frobenius_approximation_convergence (fun _ : Option A => b) (finset_index_select m b) z w) (of_finset_x (A := Fin m) S))
    (structure_dominance_transitive_closure.map_down (T := fun z w => tensor_X_extension S none (fun _ => id) (T' z w)) (.refl _) id
    (Val_valid_encoding_pair.lifted_map_preserves_relation (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => (a.1, if o = none then a.1 else a.2))
    fun z w off_diag_param => by
      have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
      obtain ⟨a₀⟩ := ‹Nonempty A›
      simp only [of_product, tensor_X_extension, T', approximation_step_frobenius_approximation_convergence, of_finset_x, hS, Option.forall, id, Equiv.refl_apply, ← ite_and,
        reduceCtorEq, ↓reduceIte]
      refine (ite_conjunction_product ?_).symm
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, (h1 a₀).symm.trans (h4 a₀), h4⟩, h2⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩)
  have h3 := val_monotone_under_morphism ψ (y' := yo) (y := pos)
    (structure_dominance_transitive_closure.map_down (S := T') (T := approximation_step_frobenius_approximation_convergence (fun _ : A => b) (finset_index_select m b)) (.refl _) id
    (Val_valid_encoding_pair.lifted_map_preserves_relation (h := some) (fun _ => rfl) fun _ => id)
    fun _ _ _ => rfl)
  rw [val_additive_decomposition_weight_system_pairing_3 ψ hF hT' (basis_element_nonzero_entropy_decomposition_determinant _), F.subset_uniform_entropy, Fintype.card_fin,
    show S.card = Fintype.card A by simp [S],
    F.entropy_range_equal (y' := yo) (by ext; simp [S, yo, Option.exists])] at h1
  rw [val_additive_decomposition_weight_system_pairing_3 ψ hF (tree_assignment_nonzero_when_nonempty _ (nonempty_weight_system_pairing m b)) (basis_element_nonzero_entropy_decomposition_determinant _),
    val_equals_I_times_log, F.subset_uniform_entropy,
    Fintype.card_fin, F.entropy_range_equal (y' := pos) (by ext; simp [S, yo])] at h2
  rw [val_equals_I_times_log] at h3
  linarith

theorem option_elim_I_inequality (hG : 0 < G) (hF : ψ.entropy_compatibility F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  refine le_of_mul_le_mul_right (linear_inequality_cancel_weight_system_pairing (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) (Real.log_pos one_lt_two)
  have h := option_elim_I_bound ψ hG hF b pos q (2 ^ n)
  have hl : Real.log ((2 * Fintype.card A * 2 ^ n + 1 : ℕ) : ℝ) ≤
      Real.log ((2 * Fintype.card A + 1) * 2 ^ n) :=
    Real.log_le_log (by positivity)
      (by push_cast; nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  push_cast [Real.log_pow] at h hl
  nlinarith [mul_le_mul_of_nonneg_left hl (F.g_is_nonneg (fun o : Option A => o.elim q pos))]

theorem move (hF : ψ.entropy_compatibility F id id) [Nonempty M] (T : approximation_data_field_sieve_construction B Z W V fun _ => M) (y : V → P)
    (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  rcases eq_or_ne T 0 with rfl | hT
  · simp only [ψ.zero, zero_add]
    exact mul_nonneg (F.d_is_nonneg _ _) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let yo : Option V → P := fun o => o.elim q y
  let H z w a (x : Option V → M) := T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨nested_bool_fin_sum_type, -, hBt⟩ := boolean_function_factorization (X := fun _ : Option V => M) (some v) none (by simp) a₀
  have i_two_ge_one := val_monotone_under_morphism ψ (y' := Function.update y v q) (y := yo) (S := T)
    (T := fun z w => eval_at_o none (H z w)) (structure_dominance_transitive_closure.map_down (.refl Z) id
    (g := fun x o => o.elim (x v, x v) fun u => (if u = v then a₀ else x u, a₀)) (fun o x x' h => by
      obtain _ | u := o
      · simp [h v (Function.update_self v q y)]
      by_cases hu : u = v
      · simp [hu]
      · simp [hu, h u (Function.update_of_ne hu q y)]) fun z w x =>
    congrArg (T z w) (funext fun u => by by_cases hu : u = v <;> simp [hu]))
  have alpha_plus_three_le_two_pow_i_two := val_monotone_under_morphism ψ (structure_dominance_transitive_closure.existence_from_fintype_bound (y := yo) (S := fun z w => eval_at_o none (H z w))
    ⟨_, fun z w x => congrFun (hBt (H z w)) x⟩)
  have index_type_d_lower_bound_one := val_monotone_under_morphism ψ (S := fun z w => eval_at_o (some v) (H z w)) (structure_dominance_transitive_closure.map_down (.refl Z) id
    (g := fun x => Function.update (fun u => (x (some u)).1) v (x (some v)).2) (fun u x x' h => by
      by_cases hu : u = v
      · subst hu; simp [h (some u) rfl]
      · simp [hu, h (some u) rfl]) fun _ _ _ => rfl) (T := T) (y' := yo) (y := y)
  have hS : (fun z w => eval_at_o (some v) (H z w) : approximation_data_field_sieve_construction B Z W (Option V) _) ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := nonzero_iff_exists_nonzero_value.1 hT
    exact nonzero_iff_exists_nonzero_value.2
      ⟨z, w, fun o => o.elim (a₀, a₀) fun u => (x u, x u), by simpa [H, eval_at_o] using hx⟩
  rw [val_additive_decomposition_weight_system_pairing_3 ψ hF hS (basis_element_nonzero_entropy_decomposition_determinant _), F.pair_evaluation] at alpha_plus_three_le_two_pow_i_two
  exact i_two_ge_one.trans (alpha_plus_three_le_two_pow_i_two.trans (add_le_add index_type_d_lower_bound_one le_rfl))

theorem multi_vertex_update_bound (hF : ψ.entropy_compatibility F id id) [Nonempty M] (T : approximation_data_field_sieve_construction B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert ha]
      have := move ψ hF T (s.piecewise y' y) a (y' a)
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha] at this
      linarith
  simpa using key univ

theorem psi_I_lipschitz (hF : ψ.entropy_compatibility F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have h2 := Real.log_pos one_lt_two
  unfold entropy_function_axioms.I
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  simpa using multi_vertex_update_bound ψ hF (approximation_data_field_sieve_construction.weighted_sum_indicator_weighted_sum_operations b A) pos pos'

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
