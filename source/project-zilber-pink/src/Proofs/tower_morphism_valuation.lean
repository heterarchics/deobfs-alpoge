module

public import Proofs.pi_sum_decomposition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : entropy_function_axioms P B G)


private theorem push_preserves_nonzero_weight_system_pairing {T : compatible_family_truncated_gauge_approximation B Z W V X} (h : V → V') (hT : T ≠ 0) : T.push h ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := nonzero_iff_exists_nonzero_value.1 hT
  exact nonzero_iff_exists_nonzero_value.2 ⟨z, w, fun _ => x, hx⟩

theorem val_monotone_under_morphism_nonzero {S : compatible_family_truncated_gauge_approximation B Z' W' V' X'} {T : compatible_family_truncated_gauge_approximation B Z W V X} {y' : V' → P} {y : V → P}
    (h : structure_dominance_transitive_closure S y' T y) (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  rcases h with h | ⟨f, κ, c, K, hK, rfl⟩
  · exact absurd h h0
  have hs : tensor_reindex f κ c T ≠ 0 := fun e => h0 (by rw [e, push_forward_zero])
  obtain ⟨-, -, x₀, -⟩ := nonzero_iff_exists_nonzero_value.1 hs
  obtain ⟨s, α, β, L, hα, hβ, hL⟩ := hK.existence_of_K_n x₀
  subst hα hβ
  exact (ψ.push α _ h0).symm.trans_le
    ((ψ.res _ (by exact ⟨L, fun _ _ x => hL _ x⟩) (push_preserves_nonzero_weight_system_pairing α h0)).trans
    ((ψ.push β _ hs).trans_le (ψ.step _ (contraction_satisfies_property f κ c T) hs)))

def eval2_U_j_scaling (B : Type) (c : ℚ) : compatible_family_truncated_gauge_approximation B Unit Unit Empty fun _ => Unit := compatible_family_truncated_gauge_approximation.weighted_sum_const B fun _ => c

theorem val_of_empty_indexed_tower_is_zero (c : ℚ) (y : Empty → P) : ψ.val (eval2_U_j_scaling B c) y = 0 :=
  ψ.main_conclusion_from_eleven_hypotheses_integral_section_main _ y fun u => u.elim

theorem morphism_from_empty_indexed (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    structure_dominance_transitive_closure (eval2_U_j_scaling B (T z w x)) y₀ T y := by
  classical
  refine structure_dominance_transitive_closure.trans (structure_dominance_transitive_closure.map_down (Equiv.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl)
    fun _ _ _ => ?_)
    (structure_dominance_transitive_closure.loc_product_form_transfer (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  simp [eval2_U_j_scaling, compatible_family_truncated_gauge_approximation.weighted_sum_const, compatible_family_truncated_gauge_approximation.loc_product_form_transfer, prod_ite_zero, ← funext_iff]

open Classical in
def indicator_map (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : compatible_family_truncated_gauge_approximation B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem map_decomposition_into_indicators (T : compatible_family_truncated_gauge_approximation B Z W V X) : T = ∑ i, indicator_map i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [indicator_map, Finset.sum_apply]

theorem morphism_from_data_tuple (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    structure_dominance_transitive_closure (indicator_map i c) y (eval2_U_j_scaling B c) y₀ := by
  classical
  refine Or.inr ⟨fun b _ => i.1 b, fun _ _ _ => (), fun b _ a => if a = i.2.1 b then 1 else 0,
    fun a _ => ∏ v, if a v = i.2.2 v then 1 else 0,
    Loc.height_prod_le univ fun v _ => kernel_well_defined_on_fibers_weight_system_pairing.unit_avoidance_subset (p := y v) fun a a' _ _ ha _ => by simp only [ha v rfl], ?_⟩
  funext z w x
  obtain ⟨z₀, w₀, x₀⟩ := i
  simp only [indicator_map, quotient_ker_map_first, kernel_apply_x, tensor_reindex, eval2_U_j_scaling, compatible_family_truncated_gauge_approximation.weighted_sum_const, Fintype.sum_unique,
    prod_ite_zero, prod_const_one,
    mem_univ, forall_const, Prod.mk.injEq]
  simp only [← funext_iff]
  split_ifs <;> simp_all [eq_comm]

theorem s_nonneg (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
  obtain ⟨z, w, x, hx⟩ := nonzero_iff_exists_nonzero_value.1 hT
  simpa [val_of_empty_indexed_tower_is_zero] using val_monotone_under_morphism_nonzero ψ (morphism_from_empty_indexed T y (fun e => e.elim) z w x)
    (embedding_nonzero_iff.2 (Function.ne_iff.2 ⟨fun e => e.elim, hx⟩))

theorem val_monotone_under_morphism {S : compatible_family_truncated_gauge_approximation B Z' W' V' X'} {T : compatible_family_truncated_gauge_approximation B Z W V X} {y' : V' → P} {y : V → P}
    (h : structure_dominance_transitive_closure S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases hS : S = 0
  · rw [hS, ψ.zero]
    exact s_nonneg ψ T y
  · exact val_monotone_under_morphism_nonzero ψ h hS

theorem val_eq_under_mutual_morphism {S : compatible_family_truncated_gauge_approximation B Z' W' V' X'} {T : compatible_family_truncated_gauge_approximation B Z W V X} {y' : V' → P} {y : V → P}
    (h : structure_dominance_transitive_closure S y' T y) (h' : structure_dominance_transitive_closure T y S y') : ψ.val S y' = ψ.val T y :=
  le_antisymm (val_monotone_under_morphism ψ h) (val_monotone_under_morphism ψ h')

theorem val_decreases_under_transform (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B (T.loc_product_form_transfer u θ)) y ≤ ψ.val T y :=
  val_monotone_under_morphism ψ (structure_dominance_transitive_closure.loc_product_form_transfer u θ)

theorem exp_val_sum_bound {ι : Type} (t : Finset ι) (T : ι → compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) {e : ℝ}
    (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert a s ha ih =>
    have ih := fun h0 => ih (fun i hi => h i (mem_insert_of_mem hi)) h0
    rw [sum_insert ha] at h0 ⊢
    rw [card_insert_of_notMem ha, Nat.cast_succ]
    by_cases hA : T a = 0
    · rw [hA, zero_add] at h0 ⊢
      linarith [ih h0]
    by_cases hR : ∑ i ∈ s, T i = 0
    · rw [hR, add_zero]
      linarith [h a (mem_insert_self a s) hA, mul_nonneg s.card.cast_nonneg he]
    linarith [ψ.add y hA hR h0, h a (mem_insert_self a s) hA, ih hR]

theorem sum_beta_bound (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have := exp_val_sum_bound ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ s hG.ne'] at this
  linarith

theorem valuation_norm_le_scaled (hG : 0 < G) (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
    exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  rw [map_decomposition_into_indicators T] at hT ⊢
  simpa using sum_beta_bound ψ hG _ y (s := 0)
    (fun i _ => (val_monotone_under_morphism ψ (morphism_from_data_tuple i _ y fun e => e.elim)).trans (val_of_empty_indexed_tower_is_zero ψ _ _).le) hT

theorem mul_ne_zero_2 {Y : V → Type} {S : compatible_family_truncated_gauge_approximation B Z W V X} {T : compatible_family_truncated_gauge_approximation B Z' W' V Y}
    (hS : S ≠ 0) (hT : T ≠ 0) : S.proj_second_component T ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := nonzero_iff_exists_nonzero_value.1 hS
  obtain ⟨z', w', x', hx'⟩ := nonzero_iff_exists_nonzero_value.1 hT
  exact nonzero_iff_exists_nonzero_value.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), fun v => (x v, x' v),
    mul_ne_zero hx hx'⟩

theorem tensor_eval_swap {Y : V → Type} [∀ v, Fintype (Y v)] (S : compatible_family_truncated_gauge_approximation B Z W V X) (T : compatible_family_truncated_gauge_approximation B Z' W' V Y)
    (y : V → P) :
    structure_dominance_transitive_closure (S.proj_second_component T) y (product_of_structures S T) (Sum.elim y y) :=
  structure_dominance_transitive_closure.map_down (Equiv.refl _) id (g := fun a => lift_concat (fun v => (a v).1) fun v => (a v).2)
    (by rintro (v | v) a a' H <;> simp only [lift_concat, H v rfl]) fun _ _ _ => rfl

theorem tensor_eval_swap_rev {Y : V → Type} [∀ v, Fintype (Y v)] (S : compatible_family_truncated_gauge_approximation B Z W V X) (T : compatible_family_truncated_gauge_approximation B Z' W' V Y)
    (y : V → P) :
    structure_dominance_transitive_closure (product_of_structures S T) (Sum.elim y y) (S.proj_second_component T) y :=
  structure_dominance_transitive_closure.map_down (Equiv.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v _ _ H => Prod.ext (H (.inl v) rfl) (H (.inr v) rfl)) fun _ _ _ => rfl

theorem push_eval_forward (h : V → V') (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V' → P) : structure_dominance_transitive_closure (T.push h) y T (y ∘ h) :=
  structure_dominance_transitive_closure.map_down (Equiv.refl _) id (Val_valid_encoding_pair.of_injective_map (fun _ => rfl) fun v (a : ∀ v, X v) => a v)
    fun _ _ _ => rfl

theorem push_eval_reverse (h : V → V') (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V' → P) : structure_dominance_transitive_closure T (y ∘ h) (T.push h) y := by
  by_cases hT : T = 0
  · exact Or.inl hT
  obtain ⟨-, -, x₀, -⟩ := nonzero_iff_exists_nonzero_value.1 hT
  refine structure_dominance_transitive_closure.map_down (Equiv.refl _) id (g := lift_to_QD h x₀) (fun v a a' H => funext fun u => ?_)
    fun _ _ x => ?_
  · unfold lift_to_QD
    split_ifs with e
    exacts [H u (by simp [e]), rfl]
  · simp [compatible_family_truncated_gauge_approximation.push, entropy_decomposition_determinant.push, lift_to_QD]

theorem tensor_val_additive {S : compatible_family_truncated_gauge_approximation B Z W V X} {T : compatible_family_truncated_gauge_approximation B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) : ψ.val (product_of_structures S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have := ψ.mul (Sum.elim y y') (push_preserves_nonzero_weight_system_pairing Sum.inl hS) (push_preserves_nonzero_weight_system_pairing Sum.inr hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  exact (val_eq_under_mutual_morphism ψ (((push_eval_reverse Sum.inl S _).loc_sum_type_fintype_inclusion.trans
    (push_eval_reverse Sum.inr T _).loc_sum_type_inclusion).trans
    (tensor_eval_swap_rev _ _ _)) ((tensor_eval_swap _ _ _).trans ((push_eval_forward Sum.inr T _).loc_sum_type_inclusion.trans
    (push_eval_forward Sum.inl S _).loc_sum_type_fintype_inclusion))).trans this

def pi_tensor_product {n : ℕ} (T : Fin n → compatible_family_truncated_gauge_approximation B Z W V X) :
    compatible_family_truncated_gauge_approximation B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem pi_tensor_nonzero {n : ℕ} {T : Fin n → compatible_family_truncated_gauge_approximation B Z W V X} (h : ∀ i, T i ≠ 0) : pi_tensor_product T ≠ 0 := by
  choose z w x hx using fun i => nonzero_iff_exists_nonzero_value.1 (h i)
  exact nonzero_iff_exists_nonzero_value.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v,
    prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem pi_tensor_val_sum {n : ℕ} (T : Fin n → compatible_family_truncated_gauge_approximation B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (pi_tensor_product T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    refine le_antisymm ((val_monotone_under_morphism ψ (structure_dominance_transitive_closure.map_down (Equiv.ofUnique _ Unit) (fun _ => ())
      (g := fun _ e => e.elim) (fun v => v.elim) fun _ _ _ => ?_
      : structure_dominance_transitive_closure _ _ (eval2_U_j_scaling B 1) fun e => e.elim)).trans
      (val_of_empty_indexed_tower_is_zero ψ 1 _).le) (s_nonneg ψ _ y)
    simp [pi_tensor_product, eval2_U_j_scaling, compatible_family_truncated_gauge_approximation.weighted_sum_const]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h _, ← ψ.mul y (h 0) (pi_tensor_nonzero fun i => h _)]
    refine val_eq_under_mutual_morphism ψ (structure_dominance_transitive_closure.map_down (Fin.consEquiv fun _ => Z).symm (fun a => (a 0, Fin.tail a))
      (Val_valid_encoding_pair.of_injective_map (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a))
      fun _ _ _ => ?_)
      (structure_dominance_transitive_closure.map_down (Fin.consEquiv fun _ => Z) (fun a => Fin.cons a.1 a.2)
      (Val_valid_encoding_pair.of_injective_map (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) =>
        (Fin.cons a.1 a.2 : Fin (n + 1) → X v)) fun _ _ _ => ?_) <;>
    simp [pi_tensor_product, compatible_family_truncated_gauge_approximation.proj_second_component, entropy_decomposition_determinant.proj_second_component, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

theorem pow (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.nat_poly_bound_growth_bound_predicates n) y = n * ψ.val T y := by
  by_cases hT : T = 0
  · subst hT
    rcases n with _ | n
    · exact (pi_tensor_val_sum ψ (fun _ => (0 : compatible_family_truncated_gauge_approximation B Z W V X)) Fin.elim0 y).trans (by simp)
    · have : (0 : compatible_family_truncated_gauge_approximation B Z W V X).nat_poly_bound_growth_bound_predicates (n + 1) = 0 := by
        funext z w x
        simp [compatible_family_truncated_gauge_approximation.nat_poly_bound_growth_bound_predicates, Fin.prod_univ_succ]
      simp [this, ψ.zero]
  · rw [show T.nat_poly_bound_growth_bound_predicates n = pi_tensor_product fun _ => T from rfl, pi_tensor_val_sum ψ _ fun _ => hT]
    simp

theorem existence_of_phi_good_function_structure {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → entropy_function_axioms P B G) :
    ∃ ψ : entropy_function_axioms P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : compatible_family_truncated_gauge_approximation B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have key : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P),
      Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (limUnder 𝒰 fun i => (Ψ i).val T y)) := fun T y => by
    obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => (Ψ i).val T y)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i => ⟨s_nonneg (Ψ i) T y, valuation_norm_le_scaled (Ψ i) hG T y⟩))
    exact tendsto_nhds_limUnder ⟨L, by rwa [Ultrafilter.coe_map] at hL⟩
  refine ⟨⟨fun T y => limUnder 𝒰 fun i => (Ψ i).val T y, fun y => ?_, fun y hr h0 => ?_,
    fun y hr h0 => ?_, fun y hS hT => ?_, fun h T y hT => ?_, fun T y hy => ?_,
    fun y hS hT h0 => ?_⟩, key⟩
  · exact tendsto_nhds_unique (key 0 y) (tendsto_const_nhds.congr fun i => ((Ψ i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).res y hr h0
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).step y hr h0
  · exact tendsto_nhds_unique (key _ y)
      (((key _ y).add (key _ y)).congr fun i => ((Ψ i).mul y hS hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      ((key _ (y ∘ h)).congr fun i => ((Ψ i).push h y hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      (tendsto_const_nhds.congr fun i => ((Ψ i).main_conclusion_from_eleven_hypotheses_integral_section_main T y hy).symm)
  · exact le_of_tendsto_of_tendsto' ((key _ y).div_const G).rexp
      (((key _ y).div_const G).rexp.add ((key _ y).div_const G).rexp)
      fun i => (Ψ i).add y hS hT h0

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
