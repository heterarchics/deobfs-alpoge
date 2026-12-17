module

public import Proofs.ite_congr_tree_equiv

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : entropy_function_axioms P B G)

def sum_coprincipal_collapse {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_coprincipal_factorization {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)] (L : ∀ p, E p → R)
    (c : E (.inr ())) (h1 : L (.inr ()) c = 1) (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y = ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (sum_coprincipal_collapse y c) := by
  classical
  have inj : Function.Injective fun y : ∀ v, E (.inl v) => sum_coprincipal_collapse y c := fun y y' h =>
    funext fun v => congrFun h (.inl v)
  symm
  refine sum_of_injOn (fun y => sum_coprincipal_collapse y c) inj.injOn (fun _ _ => mem_univ _) (fun y _ hy => ?_) fun y _ => ?_
  · have : y (.inr ()) ≠ c := fun h => hy ⟨fun v => y (.inl v), mem_coe.2 (mem_univ _), by
      funext p; rcases p with v | ⟨⟨⟩⟩; exacts [rfl, h.symm]⟩
    rw [prod_eq_zero (mem_univ (Sum.inr ())) (h0 _ this), zero_mul]
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show L (.inr default) (sum_coprincipal_collapse y c _) = 1 from h1,
      mul_one]
    rfl

def flat (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (x : ∀ p, sum_type_family X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def poly_matrix_from_family {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, sum_type_family X (fun _ : Unit => Λ) p → sum_type_family Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem map_gen_x (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)] {A : ∀ v, X v → Y v → Polynomial ℚ}
    {e : ℕ} {S : good_tuple_structure_truncated_gauge_approximation B Z W V X} {T : good_tuple_structure_truncated_gauge_approximation B Z W V Y} (h : ∀ z w, polynomial_interpolation_condition_entropy_decomposition_determinant_2 A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact nonneg_s ..
  have hd : polynomial_interpolation_condition_entropy_decomposition_determinant_2 (poly_matrix_from_family ((B → Z) × (B → W)) A) e (flat S) (flat T) := fun x i hi => by
    rw [sum_coprincipal_factorization (fun p => poly_matrix_from_family _ A p (x p)) (x (.inr ())) (by simp [poly_matrix_from_family])
      fun b hb => by simp [poly_matrix_from_family, hb]]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := polynomial_interpolation_condition_entropy_decomposition_determinant_2.exists_low_degree_interpolation_family (poly_matrix_from_family ((B → Z) × (B → W)) A) e (.inl (Classical.arbitrary V))
  refine asymptotic_inequality_implies_le D hG.le fun n => ?_
  obtain ⟨L, hL, hrel⟩ := hD n
  have fiber_product_construction := fun j => hL j (.inr ()) Sum.inr_ne_inl (fun a b => if b = a then 1 else 0)
    fun _ _ => congrArg Polynomial.C (ite_congr_of_iff_setoid_quotient_action Iff.rfl)
  have key : S.power_2 n = ∑ j, fun z w => tensor_contraction (fun v => L j (.inl v)) (T.power_2 n z w) := by
    funext z w x
    have := congrFun (hrel _ _ hd) (sum_coprincipal_collapse x fun i => (fun b => z b i, fun b => w b i))
    simp only [Finset.sum_apply] at this ⊢
    refine this.trans (sum_congr rfl fun j _ => ?_)
    refine sum_coprincipal_factorization (fun p => L j p (sum_coprincipal_collapse (E := fun p => Fin n → _) x _ p))
      (fun i => (fun b => z b i, fun b => w b i)) ?_ (fun b hb => ?_) _
    · rw [fiber_product_construction]; exact prod_eq_one fun i _ => ite_eq_left rfl
    · rw [fiber_product_construction]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have h1 : S.power_2 n ≠ 0 := tensor_pi_nonzero (T := fun _ => S) fun _ => h0
  rw [← pow, ← pow, key]
  refine (column_sum_bound ψ hG _ y (fun j hj => ψ.res y ⟨_, fun _ _ _ => rfl⟩ hj) (key ▸ h1)).trans_eq ?_
  rw [Fintype.card_fin]

variable {F : valuation_class_entropy_decomposition_determinant_2 P}

theorem val_additive_decomposition_weight_system_pairing_2 (hF : ψ.derivation_extension_property_derivation_valuation_extension F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (hT : T ≠ 0)
    {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => add_params (T z w) U : good_tuple_structure_truncated_gauge_approximation B Z W V _) y = ψ.val T y + F.val (mk_valuation_data_entropy_decomposition_determinant U y) := by
  have e : ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B U) y = F.val (mk_valuation_data_entropy_decomposition_determinant U y) := hF U y
  rw [← e, ← ψ.mul y hT (tensor_map_nonzero_iff.2 hU)]
  exact valuation_antisymmetric ψ (structure_dominance_transitive_closure.pullback_finite (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (structure_dominance_transitive_closure.pullback_finite (Equiv.prodPUnit _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def finset_index_select (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem nonempty_construction_m_b_bprime (m : ℕ) [NeZero m] (b b' : B) : (finset_index_select m b b').Nonempty := by
  unfold finset_index_select; split_ifs <;> simp

theorem val_eq_info_times_log (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (approximation_step_frobenius_approximation_convergence (fun _ : A => b) (finset_index_select m b)) pos = ψ.I b pos * Real.log m := by
  rw [val_formula_sum_log_card ψ _ pos (nonempty_construction_m_b_bprime m b), sum_eq_single b (fun b' _ h => by simp [finset_index_select, h]) (by simp)]
  congr 1
  · exact info_measure_eq_under_surjection ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩
  · simp [finset_index_select]

theorem nonzero_implies_membership_and_compatibility {node : A → B} {graded_module_and_diophantine_approximation : B → Finset M} {z w x} (h : approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation z w x ≠ 0) :
    (∀ b, z b ∈ graded_module_and_diophantine_approximation b) ∧ ∀ a, x a = z (node a) := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem extended_info_bound (hG : 0 < G) (hF : ψ.derivation_extension_property_derivation_valuation_extension F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  classical
  let y : Option A → P := fun o => o.elim q pos
  let S : Finset (Option A) := univ.map Function.Embedding.some
  have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
  let T : good_tuple_structure_truncated_gauge_approximation B (Fin m) Unit (Option A) fun _ => Fin m := fun z w x =>
    approximation_step_frobenius_approximation_convergence (fun _ : A => b) (finset_index_select m b) z w fun a => x (some a)
  have hT : structure_dominance_transitive_closure T y (approximation_step_frobenius_approximation_convergence (fun _ : A => b) (finset_index_select m b)) pos :=
    structure_dominance_transitive_closure.pullback_finite (.refl _) id (Val_valid_encoding_pair.ultrafilter_limit_map_single (h := some) (fun _ => rfl) fun _ => id) fun _ _ _ => rfl
  have valuation_subring_integral_2 : T ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := tensor_nonzero_iff_exists_nonzero.1 (node_constraint_indicator_nonzero (fun _ : A => b) (nonempty_construction_m_b_bprime m b))
    exact tensor_nonzero_iff_exists_nonzero.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := polynomial_interpolation_bound_existence (X := fun _ : Option A => Fin m) m S (by simp [S]) none (by simp [S])
    fun _ => id
  have mid := map_gen_x ψ hG (S := fun z w => flat_glue_vertex S none (fun _ => id) (T z w)) (fun z w => hrel (T z w)
    fun x hx => hS.2 fun u => hS.2 fun v => by
      have := (nonzero_implies_membership_and_compatibility hx).2
      exact (this u).trans (this v).symm) y
  rw [val_additive_decomposition_weight_system_pairing_2 ψ hF valuation_subring_integral_2 (basis_element_nonzero_entropy_decomposition_determinant _), F.val_subset_eq_g_times_log_card, Fintype.card_fin, card_map, card_univ,
    F.g_eq_of_range_eq (y' := y) (by ext p; simp [S, y, Option.exists])] at mid
  have low : structure_dominance_transitive_closure (fun z w => add_params (approximation_step_frobenius_approximation_convergence (fun _ : Option A => b) (finset_index_select m b) z w) (constant_on_finset_indicator (A := Fin m) S)) y
      (fun z w => flat_glue_vertex S none (fun _ => id) (T z w)) y := by
    refine structure_dominance_transitive_closure.pullback_finite (.refl _) id (Val_valid_encoding_pair.ultrafilter_limit_map_single (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => o.elim (0, a.1) fun _ => a) fun z w x => ?_
    simp only [add_params, flat_glue_vertex, T, approximation_step_frobenius_approximation_convergence, constant_on_finset_indicator, hS, Option.forall, Option.elim, id, Equiv.refl_apply, ← ite_and]
    refine (ite_and_product ?_).symm
    refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, ?_, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (h1 a).symm.trans (h4 a)
  have ring_hom_vanishing_coefficient := valuation_monotone_under_relation ψ low
  rw [val_additive_decomposition_weight_system_pairing_2 ψ hF (node_constraint_indicator_nonzero _ (nonempty_construction_m_b_bprime m b)) (basis_element_nonzero_entropy_decomposition_determinant _), val_eq_info_times_log, F.val_subset_eq_g_times_log_card,
    Fintype.card_fin, F.g_eq_of_range_eq (y' := pos) (by ext p; simp [S, y])] at ring_hom_vanishing_coefficient
  have up := valuation_monotone_under_relation ψ hT
  rw [val_eq_info_times_log] at up
  linarith

theorem fisher_info_option_bound (hG : 0 < G) (hF : ψ.derivation_extension_property_derivation_valuation_extension F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  have q_times_H1_times_exp_le_H1_pi : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right (le_of_mul_le_add_const (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) q_times_H1_times_exp_le_H1_pi
  have h := extended_info_bound ψ hG hF b pos q (2 ^ n)
  have h1 : Real.log (2 * Fintype.card A * 2 ^ n + 1 : ℕ) ≤ Real.log (2 * Fintype.card A + 1) + n * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (F.g_nonneg_cone_color_count fun o : Option A => o.elim q pos)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  linarith

theorem move (hF : ψ.derivation_extension_property_derivation_valuation_extension F id id) [Nonempty M] (T : good_tuple_structure_truncated_gauge_approximation B Z W V fun _ => M) (y : V → P) (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, ψ.zero, ψ.zero, zero_add]
    exact mul_nonneg (F.d_nonneg_cone_color_count ..) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let y' : Option V → P := fun o => o.elim q y
  let H : (B → Z) → (B → W) → M → (Option V → M) → ℚ := fun z w a x =>
    T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨L, -, hrel⟩ := gate_construction_for_evaluation (X := fun _ : Option V => M) (some v) none (Option.some_ne_none v) a₀
  have choice_I2_lower_bound : structure_dominance_transitive_closure T (Function.update y v q) (fun z w => eval_at_o none (H z w)) y' := by
    refine structure_dominance_transitive_closure.pullback_finite (.refl _) id (g := fun x o => o.elim (a₀, x v) fun u => (Function.update x v a₀ u, a₀))
      (fun o x x' h => ?_) fun z w x => by simp [eval_at_o, H]
    rcases o with _ | u
    · simp only [Option.elim, h v (Function.update_self ..)]
    · by_cases hu : u = v
      · simp [hu]
      · simp only [Option.elim, Function.update_of_ne hu, h u (Function.update_of_ne hu ..)]
  have choice_alpha_exponential_bound : structure_dominance_transitive_closure (fun z w => eval_at_o (some v) (H z w) : good_tuple_structure_truncated_gauge_approximation B Z W _ _) y' T y := by
    refine structure_dominance_transitive_closure.pullback_finite (.refl _) id (Val_valid_encoding_pair.ultrafilter_limit_map_single (h := some) (fun _ => rfl)
      fun u (a : M × M) => if u = v then a.2 else a.1) fun z w x => ?_
    refine congrArg (T z w) (funext fun u => ?_)
    by_cases hu : u = v <;> simp [hu]
  have choice_lower_bound : structure_dominance_transitive_closure (fun z w => eval_at_o none (H z w) : good_tuple_structure_truncated_gauge_approximation B Z W _ _) y'
      (fun z w => add_params (eval_at_o (some v) (H z w)) (constant_on_finset_indicator (A := M) {some v, none})) y' :=
    structure_dominance_transitive_closure.integral_subrelation_of_dominates ⟨_, fun z w => congrFun (hrel (H z w))⟩
  have h1 : (fun z w => eval_at_o (some v) (H z w) : good_tuple_structure_truncated_gauge_approximation B Z W _ _) ≠ 0 := fun h => (choice_I2_lower_bound.trans choice_lower_bound).ne_zero_of_equiv h0 (by
    funext z w x; simp only [add_params, congrFun (congrFun h z) w, Pi.zero_apply, zero_mul])
  have := valuation_monotone_under_relation ψ (choice_I2_lower_bound.trans choice_lower_bound)
  rw [val_additive_decomposition_weight_system_pairing_2 ψ hF h1 (basis_element_nonzero_entropy_decomposition_determinant _), F.edge_indicator_pair_eq_ite] at this
  exact this.trans (add_le_add_left (valuation_monotone_under_relation ψ choice_alpha_exponential_bound) _)

theorem multi_move_bound (hF : ψ.derivation_extension_property_derivation_valuation_extension F id id) [Nonempty M] (T : good_tuple_structure_truncated_gauge_approximation B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s boolean_component_weight ih =>
      have := move ψ hF T (s.piecewise y' y) v (y' v)
      rw [piecewise_eq_of_notMem _ _ _ boolean_component_weight] at this
      rw [piecewise_insert, sum_insert boolean_component_weight]
      linarith
  simpa using key univ

theorem info_change_bound (hF : ψ.derivation_extension_property_derivation_valuation_extension F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have q_times_H1_times_exp_le_H1_pi : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := multi_move_bound ψ hF (good_tuple_structure_truncated_gauge_approximation.weighted_sum_indicator_weighted_sum_operations b A) pos pos'
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  rw [entropy_function_axioms.I, entropy_function_axioms.I, div_le_iff₀ q_times_H1_times_exp_le_H1_pi, add_mul, div_mul_cancel₀ _ q_times_H1_times_exp_le_H1_pi.ne']
  exact this

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
