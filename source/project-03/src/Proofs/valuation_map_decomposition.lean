module

public import Proofs.sigma_type_pi_decomposition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : entropy_function_axioms P B G)

theorem valuation_decreases_under_nonzero_map {S : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X'} {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} {y' : V' → P} {y : V → P} (h : structure_dominance_transitive_closure S y' T y)
    (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  have h1 : tensor_reindex f κ c T ≠ 0 := fun h => h0 (by rw [h, partition_function_zero])
  obtain ⟨-, -, x₀, -⟩ := tensor_nonzero_iff_exists_nonzero.1 h1
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := hK.derive_sign_function_existence x₀
  refine le_trans ?_ (ψ.step _ (tensor_reindex_relation f κ c T) h1)
  rw [← ψ.push α _ h0, ← ψ.push β _ h1]
  refine ψ.res _ ⟨L, fun z w x => H _ x⟩ ?_
  obtain ⟨z, w, x, hx⟩ := tensor_nonzero_iff_exists_nonzero.1 h0
  exact tensor_nonzero_iff_exists_nonzero.2 ⟨z, w, fun _ => x, hx⟩

def trivial_map_with_valuation (B : Type) (c : ℚ) : good_tuple_structure_truncated_gauge_approximation B Unit Unit Empty fun _ => Unit := good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B fun _ => c

theorem valuation_of_trivial_map_is_zero (c : ℚ) (y : Empty → P) : ψ.val (trivial_map_with_valuation B c) y = 0 := ψ.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => u.elim

theorem trivial_map_relates_to_any_map (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    structure_dominance_transitive_closure (trivial_map_with_valuation B (T z w x)) y₀ T y := by
  classical
  refine structure_dominance_transitive_closure.trans ?_ (structure_dominance_transitive_closure.symmetric_set_bound_for_p_adic_transfer (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  refine structure_dominance_transitive_closure.pullback_finite (.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl) fun _ _ _ => ?_
  simp only [trivial_map_with_valuation, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const, good_tuple_structure_truncated_gauge_approximation.symmetric_set_bound_for_p_adic_transfer, prod_ite_zero, prod_const_one, mem_univ, forall_const, ← funext_iff]
  simp

open Classical in
def indicator_map (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : good_tuple_structure_truncated_gauge_approximation B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem map_decomposition_into_indicators (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) : T = ∑ i, indicator_map i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [indicator_map, Finset.sum_apply]

theorem indicator_map_relates_to_trivial (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    structure_dominance_transitive_closure (indicator_map i c) y (trivial_map_with_valuation B c) y₀ := by
  classical
  obtain ⟨z, w, x⟩ := i
  refine Or.inr ⟨fun b _ => z b, fun _ _ _ => (), fun b _ a => if a = w b then 1 else 0,
    fun a _ => ∏ v, if a v = x v then 1 else 0,
    Loc.finset_prod_x _ fun v _ => kernel_well_defined_on_fiber.implies_loc (p := y v) fun a a' _ _ h _ => by rw [h v rfl], ?_⟩
  funext z' w' x'
  simp only [indicator_map, tensor_variable_change, kernel_apply_x, tensor_reindex, trivial_map_with_valuation, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    ← funext_iff, Fintype.sum_unique, Prod.ext_iff, eq_comm (a := z)]
  by_cases hz : z' = z <;> by_cases hw : w' = w <;> by_cases hx : x' = x <;> simp [hz, hw, hx]

theorem nonneg_s (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]
  obtain ⟨z, w, x, h⟩ := tensor_nonzero_iff_exists_nonzero.1 h0
  rw [← valuation_of_trivial_map_is_zero ψ (T z w x) Empty.elim]
  exact valuation_decreases_under_nonzero_map ψ (trivial_map_relates_to_any_map T y _ z w x) (tensor_nonzero_iff_exists_nonzero.2 ⟨default, default, default, h⟩)

theorem valuation_monotone_under_relation {S : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X'} {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} {y' : V' → P} {y : V → P} (h : structure_dominance_transitive_closure S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact nonneg_s ψ T y
  · exact valuation_decreases_under_nonzero_map ψ h h0

theorem valuation_antisymmetric {S : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X'} {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} {y' : V' → P} {y : V → P} (h : structure_dominance_transitive_closure S y' T y)
    (h' : structure_dominance_transitive_closure T y S y') : ψ.val S y' = ψ.val T y := le_antisymm (valuation_monotone_under_relation ψ h) (valuation_monotone_under_relation ψ h')

theorem complexity_monotone_under_map (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (T.symmetric_set_bound_for_p_adic_transfer u θ)) y ≤ ψ.val T y := valuation_monotone_under_relation ψ (structure_dominance_transitive_closure.symmetric_set_bound_for_p_adic_transfer u θ)

theorem valuation_sum_exp_bound {ι : Type} (t : Finset ι) (T : ι → good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert i t hi ih =>
    rw [sum_insert hi] at h0 ⊢
    rw [card_insert_of_notMem hi]
    push_cast
    have ih' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self ..)
    have ht : 0 ≤ (t.card : ℝ) * e := by positivity
    by_cases h1 : T i = 0
    · rw [h1, zero_add] at h0 ⊢; linarith [ih' h0]
    by_cases h2 : ∑ i ∈ t, T i = 0
    · rw [h2, add_zero]; linarith [hi' h1]
    linarith [ψ.add y h1 h2 h0, ih' h2, hi' h1]

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have key := valuation_sum_exp_bound ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  have hc : (0 : ℝ) < Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with _ | _
    · simp at h0
    · exact_mod_cast Fintype.card_pos
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ _ hG.ne'] at key
  linarith

theorem tensor_val_log_bound (hG : 0 < G) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]; exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  have := norm_finset_sum_le_padic_norm_bounds_and_embeddings ψ hG (fun i => indicator_map i (T i.1 i.2.1 i.2.2)) y (s := 0)
    (fun i _ => (valuation_monotone_under_relation ψ (indicator_map_relates_to_trivial i _ y Empty.elim)).trans (valuation_of_trivial_map_is_zero ψ _ _).le) (by rwa [← map_decomposition_into_indicators])
  rwa [← map_decomposition_into_indicators, zero_add] at this

theorem mul_ne_zero_2 {Y : V → Type} {S : good_tuple_structure_truncated_gauge_approximation B Z W V X} {T : good_tuple_structure_truncated_gauge_approximation B Z' W' V Y} (hS : S ≠ 0) (hT : T ≠ 0) :
    S.add_params T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := tensor_nonzero_iff_exists_nonzero.1 hS
  obtain ⟨z', w', b, hb⟩ := tensor_nonzero_iff_exists_nonzero.1 hT
  exact tensor_nonzero_iff_exists_nonzero.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), fun v => (a v, b v), mul_ne_zero ha hb⟩

theorem tensor_product_val_eqn_a {Y : V → Type} [∀ v, Fintype (Y v)] (S : good_tuple_structure_truncated_gauge_approximation B Z W V X) (T : good_tuple_structure_truncated_gauge_approximation B Z' W' V Y) (y : V → P) :
    structure_dominance_transitive_closure (S.add_params T) y (wittPair_on_direct_sum S T) (Sum.elim y y) :=
  structure_dominance_transitive_closure.pullback_finite (.refl _) id (g := fun a => piSum_of_families (fun v => (a v).1) fun v => (a v).2)
    (fun v a a' H => by rcases v with v | v <;> simp [H v rfl]) fun _ _ _ => rfl

theorem tensor_product_val_eqn_b {Y : V → Type} [∀ v, Fintype (Y v)] (S : good_tuple_structure_truncated_gauge_approximation B Z W V X) (T : good_tuple_structure_truncated_gauge_approximation B Z' W' V Y) (y : V → P) :
    structure_dominance_transitive_closure (wittPair_on_direct_sum S T) (Sum.elim y y) (S.add_params T) y :=
  structure_dominance_transitive_closure.pullback_finite (.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v a a' H => by simp only [H (.inl v) rfl, H (.inr v) rfl]) fun _ _ _ => rfl

theorem tensor_push_val_eqn_a (h : V → V') (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V' → P) : structure_dominance_transitive_closure (T.push h) y T (y ∘ h) :=
  structure_dominance_transitive_closure.pullback_finite (.refl _) id (Val_valid_encoding_pair.map_of_injective_2 (h := h) (fun _ => rfl) fun v (a : ∀ v, X v) => a v) fun _ _ _ => rfl

theorem tensor_push_val_eqn_b (h : V → V') (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V' → P) : structure_dominance_transitive_closure T (y ∘ h) (T.push h) y := by
  by_cases h0 : T = 0
  · exact Or.inl h0
  obtain ⟨-, -, x₀, -⟩ := tensor_nonzero_iff_exists_nonzero.1 h0
  refine structure_dominance_transitive_closure.pullback_finite (.refl _) id (g := fun a => lift_to_QD h x₀ a) (fun v' a a' H => funext fun v => ?_) fun _ _ _ => ?_
  · by_cases boolean_component_weight : h v = v'
    · simp only [lift_to_QD, boolean_component_weight, ite_true]; exact H v (congrArg y boolean_component_weight)
    · simp only [lift_to_QD, boolean_component_weight, ite_false]
  · simp [good_tuple_structure_truncated_gauge_approximation.push, entropy_decomposition_determinant.push, lift_to_QD]

theorem tensor_product_val_additive {S : good_tuple_structure_truncated_gauge_approximation B Z W V X} {T : good_tuple_structure_truncated_gauge_approximation B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P) (y' : V' → P) :
    ψ.val (wittPair_on_direct_sum S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have l := tensor_push_val_eqn_b (Sum.inl : V → V ⊕ V') S (Sum.elim y y')
  have r := tensor_push_val_eqn_b (Sum.inr : V' → V ⊕ V') T (Sum.elim y y')
  have := ψ.mul (Sum.elim y y') (l.ne_zero_of_equiv hS) (r.ne_zero_of_equiv hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  refine Eq.trans (valuation_antisymmetric ψ ?_ ?_) this
  · exact (l.relation_sum_map_right_compat.trans r.relation_sum_map_compat).trans (tensor_product_val_eqn_b ..)
  · exact (tensor_product_val_eqn_a ..).trans ((tensor_push_val_eqn_a ..).relation_sum_map_right_compat.trans (tensor_push_val_eqn_a ..).relation_sum_map_compat)

def tensor_pi_construction {n : ℕ} (T : Fin n → good_tuple_structure_truncated_gauge_approximation B Z W V X) : good_tuple_structure_truncated_gauge_approximation B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem tensor_pi_nonzero {n : ℕ} {T : Fin n → good_tuple_structure_truncated_gauge_approximation B Z W V X} (h : ∀ i, T i ≠ 0) : tensor_pi_construction T ≠ 0 := by
  choose z w x hx using fun i => tensor_nonzero_iff_exists_nonzero.1 (h i)
  exact tensor_nonzero_iff_exists_nonzero.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem tensor_pi_val_sum {n : ℕ} (T : Fin n → good_tuple_structure_truncated_gauge_approximation B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (tensor_pi_construction T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    refine le_antisymm ?_ (nonneg_s ..)
    refine (valuation_monotone_under_relation ψ ?_).trans (valuation_of_trivial_map_is_zero ψ 1 Empty.elim).le
    exact structure_dominance_transitive_closure.pullback_finite (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
      simp [tensor_pi_construction, trivial_map_with_valuation, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h i.succ, ← ψ.mul y (h 0) (tensor_pi_nonzero fun i => h i.succ)]
    refine valuation_antisymmetric ψ ?_ ?_
    · refine structure_dominance_transitive_closure.pullback_finite (Fin.consEquiv fun _ => Z).symm (fun w => (w 0, Fin.tail w))
        (Val_valid_encoding_pair.map_of_injective_2 (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a)) fun _ _ _ => ?_
      simp only [tensor_pi_construction, Fin.prod_univ_succ]; rfl
    · refine structure_dominance_transitive_closure.pullback_finite (Fin.consEquiv fun _ => Z) (fun w => Fin.cons w.1 w.2)
        (Val_valid_encoding_pair.map_of_injective_2 (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) => Fin.cons a.1 a.2)
        fun _ _ _ => ?_
      simp only [tensor_pi_construction, Fin.prod_univ_succ]; rfl

theorem pow (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.power_2 n) y = n * ψ.val T y := by
  by_cases h0 : T = 0
  · rcases n with _ | n
    · exact (tensor_pi_val_sum ψ (fun _ : Fin 0 => T) Fin.elim0 y).trans (by simp)
    · have : T.power_2 (n + 1) = 0 := by funext z w x; simp [h0, good_tuple_structure_truncated_gauge_approximation.power_2]
      rw [this, h0, ψ.zero, ψ.zero, mul_zero]
  · exact (tensor_pi_val_sum ψ (fun _ : Fin n => T) (fun _ => h0) y).trans (by simp)

theorem full_limit_construction {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → entropy_function_axioms P B G) : ∃ ψ : entropy_function_axioms P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : good_tuple_structure_truncated_gauge_approximation B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have lim : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P),
      ∃ a, Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 a) := fun T y => by
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (Ψ i).val T y)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => ⟨nonneg_s (Ψ i) T y, tensor_val_log_bound (Ψ i) hG T y⟩)))
    exact ⟨a, ha⟩
  choose val lim using @lim
  have ex : ∀ {f : ι → ℝ} {a}, Tendsto f 𝒰 (𝓝 a) →
      Tendsto (fun i => Real.exp (f i / G)) 𝒰 (𝓝 (Real.exp (a / G))) := fun h => (h.div_const G).rexp
  refine ⟨⟨@val, fun y => ?_, fun y h h0 => ?_, fun y h h0 => ?_, fun y hS hT => ?_, fun h _ y h0 => ?_,
    fun T y h => ?_, fun y hS hT h => ?_⟩, @lim⟩
  · exact tendsto_nhds_unique (lim _ y) (by simp only [entropy_function_axioms.zero]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).res y h h0
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).step y h h0
  · exact tendsto_nhds_unique (lim _ y) (by simp only [entropy_function_axioms.mul _ y hS hT]; exact (lim _ y).add (lim _ y))
  · exact tendsto_nhds_unique (lim _ y) (by simp only [entropy_function_axioms.push _ h y h0]; exact lim _ _)
  · exact tendsto_nhds_unique (lim _ y) (by simp only [entropy_function_axioms.main_conclusion_from_eleven_hypotheses_integral_section_main _ T y h]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (ex (lim _ y)) ((ex (lim _ y)).add (ex (lim _ y)))
      fun i => (Ψ i).add y hS hT h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
