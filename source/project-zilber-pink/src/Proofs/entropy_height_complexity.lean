module

public import Proofs.fiber_count_height
import Proofs.schwarz_lemma_log_correction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]

set_option linter.unusedSectionVars false

section entropy_structure_instance
variable (F : valuation_class_entropy_decomposition_determinant_3 P) (y : V → P)

theorem complexity_sub_add_log_card {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S :
    Finset V)
    (h0 : T ≠ 0) : F.val (approx_of_leq_R (proj_second_component T (of_finset_x (A := M) S)) y) =
      F.val (approx_of_leq_R T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ _ h0 (basis_element_nonzero_entropy_decomposition_determinant _), F.subset_uniform_entropy]

def entropy_structure_instance : height_function_structure_indexed_norm_entropy_fiber V where
  val T := F.val (approx_of_leq_R T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.g_is_nonneg _
  g_le_b _ := F.monotone_of_G (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.lift_zmod_equidistribution_approximation h0
  eval_eq_identity_under_condition hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.sum_beta_bound T y h h0
  map_gen_x h _ := F.map_gen_x h y
  unit := complexity_sub_add_log_card F y

@[simp] theorem entropy_val_simp (T : (∀ v, X v) → ℚ) : (entropy_structure_instance F y).val T = F.val (approx_of_leq_R T y) := rfl
@[simp] theorem entropy_G_simp : (entropy_structure_instance F y).G = F.g y := rfl
@[simp] theorem entropy_g_simp (S : Finset V) : (entropy_structure_instance F y).g S = F.g fun v : S => y v := rfl
end entropy_structure_instance

namespace height_function_structure_indexed_norm_entropy_fiber
variable (φ : height_function_structure_indexed_norm_entropy_fiber V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem height_bound_via_weighted_sum (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v,
    Λ v → ℕ)
    (h : index_var c T n τ ≠ 0) :
    φ.val (index_var c T n τ) + weighted_sum_indexed_norm_entropy_fiber β τ ≤ n * φ.sup_valuation_ratio T fun v a => β v (c v a) :=
  φ.val_bound_by_invariant (mv_polynomial_weight_bounded.index_var c β (mv_polynomial_weight_bounded.identity_2 _ _)) h

theorem complexity_zero_weight_eq_val {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.sup_valuation_ratio T 0 = φ.val T := by
  refine le_antisymm (φ.invariant_le_s_of_bound h0 fun n τ hp => by simpa [weighted_sum_indexed_norm_entropy_fiber] using φ.val_bound_by_degree_times_T hp) ?_
  simpa using φ.val_bound_via_family (n := 1) (w := 0) (wt := 0) (fun v a _ => a) (fun _ _ => True)
    (fun x _ => by simp [nat_poly_bound_growth_bound_predicates]) (fun x h => absurd (fun _ => trivial) h) (fun _ _ => by simp) h0

theorem complexity_weight_comparison {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt conditional_weight_sq : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, conditional_weight_sq v (x v) + c) : φ.sup_valuation_ratio T wt ≤ φ.sup_valuation_ratio T conditional_weight_sq + c :=
        by
  refine φ.invariant_le_s_of_bound h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have ht := nonzero_weighted_count_implies_fiber_match hz
  have hT : ∀ i, T (fun v => z v i) ≠ 0 := fun i =>
    prod_ne_zero_iff.1 (nonzero_weighted_count_implies_nonzero_base hz) i (mem_univ _)
  have e1 : weighted_sum_indexed_norm_entropy_fiber wt τ = ∑ v, ∑ i, wt v (z v i) := weighted_sum_expansion_indexed_norm_entropy_fiber wt ht
  have e2 : weighted_sum_indexed_norm_entropy_fiber conditional_weight_sq τ = ∑ v, ∑ i, conditional_weight_sq v (z v i) := weighted_sum_expansion_indexed_norm_entropy_fiber conditional_weight_sq ht
  have := φ.height_bound_via_weighted_sum (fun _ a => a) conditional_weight_sq T n τ hp
  have key : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ i, conditional_weight_sq v (z v i) + n * c :=
    calc _ = ∑ i, ∑ v, wt v (z v i) := sum_comm
      _ ≤ ∑ i : Fin n, (∑ v, conditional_weight_sq v (z v i) + c) := sum_le_sum fun i _ => h _ (hT i)
      _ = _ := by rw [sum_add_distrib, sum_comm]; simp
  rw [mul_add]; linarith

private theorem complexity_map_monotone {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀
    v, Y v → ℝ}
    (h : mv_polynomial_weight_bounded S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.sup_valuation_ratio S ws ≤
        φ.sup_valuation_ratio T wt := by
  refine φ.invariant_le_s_of_bound h0 fun n τ hp => ?_
  obtain ⟨A, e, hl, hw⟩ := h.nat_poly_bound_growth_bound_predicates n
  have h' : mv_polynomial_weight_bounded (nat_poly_bound_growth_bound_predicates n S) (fun z => ∑ v, ∑ i, ws v (z v i)) (nat_poly_bound_growth_bound_predicates n T) fun z => ∑ v, ∑ i, wt v (z v i)
      :=
    ⟨A, e, hl, fun x z hz hA => (sum_comm.trans_le (hw x z hz hA)).trans_eq sum_comm⟩
  exact φ.val_bound_by_invariant (mv_polynomial_weight_bounded.index_var (fun _ a => a) ws h') hp

theorem entropy_le_of_integer_matrix_domination {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = factor_sum_product (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.sup_valuation_ratio S ws ≤ φ.sup_valuation_ratio T wt :=
  φ.complexity_map_monotone (mv_polynomial_weight_bounded.integer_realization_backward A h hw) h0

theorem entropy_le_of_polynomial_matrix_domination {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e
    : ℕ}
    (h : polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤
        ∑ v, wt v (z v)) :
    φ.sup_valuation_ratio S ws ≤ φ.sup_valuation_ratio T wt :=
  φ.complexity_map_monotone ⟨A, e, h, hw⟩ h0

theorem entropy_le_of_pointwise_function_domination {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T
    fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.sup_valuation_ratio S ws ≤ φ.sup_valuation_ratio T wt :=
  φ.complexity_map_monotone ((mv_polynomial_weight_bounded.identity_2 T _).preimage_2 f (fun _ _ => True) (fun x _ => h x) (fun _ hx => absurd
      (fun _ => trivial) hx)
    fun x _ => sum_le_sum fun v _ => hw v (x v)) h0

theorem entropy_subadditivity_product {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X
    v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.sup_valuation_ratio (proj_second_component S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.sup_valuation_ratio S ws + φ.sup_valuation_ratio T
        wt := by
  refine φ.invariant_le_s_of_bound (mul_ne_zero_2 hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := nonzero_weighted_count_implies_fiber_match hz
  set τ := fun v => finsupp_of_tuple Prod.fst (z v)
  set τ' := fun v => finsupp_of_tuple Prod.snd (z v)
  have heq : ∀ x : ∀ v, Fin n → X v × Y v, (∀ v, finsupp_of_tuple (fun a => a) (x v) = σ v) →
      index_var (fun _ a => a) (proj_second_component S T) n σ x =
        index_var (fun _ a => a) S n τ (fun v i => (x v i).1) * index_var (fun _ a => a) T n τ' (fun v i => (x
            v i).2) := by
    intro x hx
    have h1 : ∀ v, finsupp_of_tuple (fun a => a) (fun i => (x v i).1) = τ v := fun v =>
      fiber_count_congruence Prod.fst ((hx v).trans (hσ v).symm)
    have h2 : ∀ v, finsupp_of_tuple (fun a => a) (fun i => (x v i).2) = τ' v := fun v =>
      fiber_count_congruence Prod.snd ((hx v).trans (hσ v).symm)
    rw [weighted_count_matches_when_fiber_equals_type _ _ hx, weighted_count_matches_when_fiber_equals_type _ _ h1, weighted_count_matches_when_fiber_equals_type _ _ h2]
    simp only [nat_poly_bound_growth_bound_predicates, proj_second_component, prod_mul_distrib]
  have hR : integer_factorizable (index_var (fun _ a => a) (proj_second_component S T) n σ)
      (proj_second_component (index_var (fun _ a => a) S n τ) (index_var (fun _ a => a) T n τ')) :=
    multilinear_function_agreement (fun v a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => finsupp_of_tuple (fun a => a) a =
        σ v)
      heq fun x hx => weighted_count_vanishes_on_fiber_mismatch _ _ hx
  have hS' : index_var (fun _ a => a) S n τ ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have hT' : index_var (fun _ a => a) T n τ' ≠ 0 := fun h => hz (by rw [heq z hσ, h]; simp)
  have t1 : weighted_sum_indexed_norm_entropy_fiber ws τ = ∑ v, ∑ i, ws v (z v i).1 := weighted_sum_expansion_indexed_norm_entropy_fiber (c := fun _ a => a) (z := fun v i =>
      (z v i).1) ws
    fun v => rfl
  have t2 : weighted_sum_indexed_norm_entropy_fiber wt τ' = ∑ v, ∑ i, wt v (z v i).2 := weighted_sum_expansion_indexed_norm_entropy_fiber (c := fun _ a => a) (z := fun v i
      => (z v i).2) wt
    fun v => rfl
  have iterated_power_tower_bounded_height_finiteness : weighted_sum_indexed_norm_entropy_fiber (fun v a => ws v a.1 + wt v a.2) σ = weighted_sum_indexed_norm_entropy_fiber ws τ + weighted_sum_indexed_norm_entropy_fiber wt τ' := by
    rw [weighted_sum_expansion_indexed_norm_entropy_fiber _ hσ, t1, t2]; simp [sum_add_distrib]
  rw [iterated_power_tower_bounded_height_finiteness, mul_add]
  linarith [φ.mono hR hp, φ.eval_eq_identity_under_condition hS' hT', φ.height_bound_via_weighted_sum (fun _ a => a) ws S n τ hS',
    φ.height_bound_via_weighted_sum (fun _ a => a) wt T n τ' hT']

private theorem entropy_le_sum_finite_family {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u :
    Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.sup_valuation_ratio (indexed_mul fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.sup_valuation_ratio (T (u i)) wt := by
  induction n with
  | zero =>
    have e1 : (indexed_mul fun i : Fin 0 => T (u i)) = nat_poly_bound_growth_bound_predicates 0 (0 : (∀ v, X v) → ℚ) := by funext z; simp
        [indexed_mul, nat_poly_bound_growth_bound_predicates]
    have e2 : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [e2, φ.complexity_zero_weight_eq_val (tensor_product_nonzero_entropy_decomposition_determinant hu), e1, φ.zero_val_of_zero_construction]; simp
  | succ n ih =>
    have h1 : φ.sup_valuation_ratio (indexed_mul fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
        φ.sup_valuation_ratio (proj_second_component (T (u 0)) (indexed_mul fun i : Fin n => T (u i.succ))) (fun v a => wt v a.1 + ∑ i, wt v
            (a.2 i)) :=
      φ.entropy_le_of_pointwise_function_domination (fun v a => (a 0, fun i => a i.succ)) (fun x => by simp only [indexed_mul, proj_second_component,
          Fin.prod_univ_succ])
        (tensor_product_nonzero_entropy_decomposition_determinant hu) fun v a => (Fin.sum_univ_succ _).le
    have h2 := φ.entropy_subadditivity_product (hu 0) (tensor_product_nonzero_entropy_decomposition_determinant fun i : Fin n => hu i.succ) wt fun v a => ∑ i, wt v
        (a i)
    have h3 := ih (fun i : Fin n => u i.succ) fun i : Fin n => hu i.succ
    rw [Fin.sum_univ_succ]; linarith

theorem entropy_nfold_product {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.sup_valuation_ratio (nat_poly_bound_growth_bound_predicates n T) (fun v a => ∑ i, wt v (a i)) = n * φ.sup_valuation_ratio T wt := by
  refine le_antisymm ?_ ?_
  · rw [as_product]; exact (φ.entropy_le_sum_finite_family (fun _ : Unit => T) wt (fun _ => ()) fun _ =>
      h0).trans_eq (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun v (a : Fin 0 → X v) => ∑ i, wt v (a i)) = 0 := by funext v a; simp
    rw [this, φ.complexity_zero_weight_eq_val (tensor_power_nonzero h0 0), φ.zero_val_of_zero_construction]; simp
  rw [← le_div_iff₀' (by exact_mod_cast hn : (0 : ℝ) < n)]
  refine φ.invariant_le_s_of_bound h0 fun m τ hp => ?_
  have := φ.val_bound_via_family (n := m) (T := nat_poly_bound_growth_bound_predicates n T) (wt := fun v a => ∑ i, wt v (a i)) (w := n *
      weighted_sum_indexed_norm_entropy_fiber wt τ)
    (R := nat_poly_bound_growth_bound_predicates n (index_var (fun _ a => a) T m τ)) (fun v a j i => a i j) (fun v a => ∀ i, finsupp_of_tuple (fun x => x)
        (a i) = τ v)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (tensor_power_nonzero hp n)
  · rw [φ.pow n hp] at this
    rw [mul_div_assoc', le_div_iff₀ (by exact_mod_cast hn)]; linarith
  · simp only [nat_poly_bound_growth_bound_predicates, weighted_count_matches_when_fiber_equals_type _ _ (fun v => hx v _)]; exact prod_comm
  · push Not at hx; obtain ⟨v, i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (weighted_count_vanishes_on_fiber_mismatch _ _ fun h => hi (h v))
  · have e : ∀ i, weighted_sum_indexed_norm_entropy_fiber wt τ = ∑ v, ∑ j, wt v (x v i j) := fun i =>
      weighted_sum_expansion_indexed_norm_entropy_fiber (c := fun _ a => a) (z := fun v => x v i) wt fun v => hx v i
    refine le_of_eq ?_
    calc (n : ℝ) * weighted_sum_indexed_norm_entropy_fiber wt τ = ∑ i : Fin n, ∑ v, ∑ j, wt v (x v i j) := by simp [← e]
      _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem height_monotone_under_val_bound (ψ : height_function_structure_indexed_norm_entropy_fiber V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, index_var (fun _ a => a) T n τ ≠ 0 →
      φ.val (index_var (fun _ a => a) T n τ) ≤ ψ.val (index_var (fun _ a => a) T n τ)) :
    φ.sup_valuation_ratio T wt ≤ ψ.sup_valuation_ratio T wt :=
  φ.invariant_le_s_of_bound h0 fun n τ hp => by linarith [h n τ hp, ψ.height_bound_via_weighted_sum (fun _ a => a) wt T n τ hp]

private theorem entropy_decomposition_with_weighted_bound {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n
    : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      index_var (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + weighted_sum_indexed_norm_entropy_fiber wt τ ≤ ∑ i, φ.sup_valuation_ratio (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, finsupp_of_tuple (fun a => a) (z v) = τ v then indexed_mul (fun i => T (u i)) z else 0, ?_,
      fun u hu => ?_⟩
  · funext z
    by_cases hz : ∀ v, finsupp_of_tuple (fun a => a) (z v) = τ v
    · simp [weighted_count_matches_when_fiber_equals_type _ _ hz, Finset.sum_apply, hz, nat_poly_bound_growth_bound_predicates, indexed_mul, Fintype.prod_sum]
    · simp only [weighted_count_vanishes_on_fiber_mismatch _ _ hz, Finset.sum_apply, hz, ↓reduceIte, sum_const_zero]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hu
  have hz' : ∀ v, finsupp_of_tuple (fun a => a) (z v) = τ v := by by_contra h; exact hz (by simp only [h,
      ↓reduceIte, Pi.zero_apply])
  have hT : ∀ i, T (u i) ≠ 0 := fun i h => hz (by
    simp only [hz', implies_true, ↓reduceIte, indexed_mul]; exact prod_eq_zero (mem_univ i) (congrFun h _))
  refine ⟨hT, le_trans ?_ (φ.entropy_le_sum_finite_family T wt u hT)⟩
  simpa using φ.val_bound_via_family (n := 1) (T := indexed_mul fun i => T (u i)) (wt := fun v a => ∑ i, wt v
      (a i))
    (fun v a _ => a) (fun v a => finsupp_of_tuple (fun a => a) a = τ v) (fun x hx => by simp [nat_poly_bound_growth_bound_predicates, hx])
    (fun x hx => by simp only [hx, ↓reduceIte]) (fun x hx => by rw [weighted_sum_expansion_indexed_norm_entropy_fiber wt hx]; simp) hu

theorem entropy_sum_log_card_bound {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.sup_valuation_ratio (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.sup_valuation_ratio (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  refine φ.invariant_le_s_of_bound hs fun n τ hp => ?_
  obtain ⟨W, hW, hb⟩ := φ.entropy_decomposition_with_weighted_bound T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - weighted_sum_indexed_norm_entropy_fiber wt τ) (fun u hu => by
    obtain ⟨hT, hle⟩ := hb u hu
    have : ∑ i, φ.sup_valuation_ratio (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ (hT i)
    simp at this; linarith) hp
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  nlinarith

private theorem entropy_val_exp_sum_bound {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U
    → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K)
        := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u /
      G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨⟨u₀, h_u0_le_u⟩, -, h_w_nonneg⟩ := exists_ne_zero_of_sum_ne_zero hk
  have opaque_X_property_from_group_data := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w) (fun u hu => by
    have := h u hu; rw [hs u u₀ (u.2.trans h_u0_le_u.symm)] at this; linarith) hk
  have hc : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := Nat.one_le_cast.2 (Fintype.card_pos_iff.2
      ⟨⟨u₀, h_u0_le_u⟩⟩)
  have e1 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) :=
    calc _ = ∑ u ∈ univ.filter (cl · = k), Real.exp (s u / G) := by
          rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun u hu => by rw [hs u u₀ ((mem_filter.1 hu).2.trans h_u0_le_u.symm)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have e2 := Real.log_le_log (by positivity) e1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at e2
  have g_inverse_lipschitz := mul_le_mul_of_nonneg_left e2 h0.le
  rw [mul_add, mul_div_cancel₀ _ h0.ne'] at g_inverse_lipschitz
  have eventually_property_c_at_top := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hc)
  linarith

private theorem entropy_sum_exp_bound {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ)
    {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.sup_valuation_ratio (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.sup_valuation_ratio (T m) wt / G)) := by
  classical
  refine height_bound_with_log_correction_height_entropy_bounds.invariant_le_s_of_bound (C := G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hb⟩ := φ.entropy_decomposition_with_weighted_bound T wt n τ
  rw [hW] at hp ⊢
  have := φ.entropy_val_exp_sum_bound W (fun u m => (⟨finsupp_of_tuple (fun a => a) u m, fiber_count_lt_succ_indexed_norm_entropy_fiber_3 _ _ _⟩ : Fin (n + 1))) hG h0
    (s := fun u => ∑ i, φ.sup_valuation_ratio (T (u i)) wt) (w := weighted_sum_indexed_norm_entropy_fiber wt τ) (fun u u' he => ?_) (fun u hu => (hb
        u hu).2) hp
  · have e : ∑ u : Fin n → M, Real.exp ((∑ i, φ.sup_valuation_ratio (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.sup_valuation_ratio (T m) wt / G)) ^ n := by
      rw [Fintype.sum_pow]; simp [sum_div, Real.exp_sum]
    rw [e, Real.log_pow, Fintype.card_fun, Fintype.card_fin] at this
    push_cast at this
    rw [Real.log_pow] at this
    have := mul_le_mul_of_nonneg_right hG
      (mul_nonneg (Nat.cast_nonneg (Fintype.card M)) (Real.log_nonneg (le_add_of_nonneg_left
          n.cast_nonneg)))
    linarith
  · have hc : finsupp_of_tuple (fun a => a) u = finsupp_of_tuple (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun
      he m)
    exact (fiber_count_sum_reindexing (fun a => a) u fun m => φ.sup_valuation_ratio (T m) wt).trans
      (by rw [hc]; exact (fiber_count_sum_reindexing (fun a => a) u' fun m => φ.sup_valuation_ratio (T m) wt).symm)

theorem entropy_exp_sum_inequality {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG
    : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.sup_valuation_ratio (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.sup_valuation_ratio (T m) wt / G) := by
  classical
  have e : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m :=
    (sum_filter_ne_zero _).symm.trans (sum_subtype _ (p := fun m => T m ≠ 0) (fun _ => by simp) _)
  have := φ.entropy_sum_exp_bound (fun m : {m // T m ≠ 0} => T m) wt hG h0 (e ▸ hs)
  rw [← e] at this
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hpos : 0 < ∑ m : {m // T m ≠ 0}, Real.exp (φ.sup_valuation_ratio (T m) wt / G) :=
    sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨m, hm⟩, mem_univ _⟩
  calc _ ≤ ∑ m : {m // T m ≠ 0}, Real.exp (φ.sup_valuation_ratio (T m) wt / G) := by
        rw [← Real.le_log_iff_exp_le hpos, div_le_iff₀' h0]; exact this
    _ = _ := by convert (sum_subtype (univ.filter fun m => T m ≠ 0) (p := fun m => T m ≠ 0) (fun _
        => by simp) _).symm; rfl

theorem exists_common_top_time (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ)
    :
    ∃ τ, index_var c T n τ ≠ 0 ∧ n * (φ.sup_valuation_ratio T fun v a => β v (c v a)) ≤ φ.val (index_var c T n τ) + weighted_sum_indexed_norm_entropy_fiber β
        τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), index_var c T n (fun v l => τ v l) ≠ 0 := by
    rw [sum_weighted_count_equals_base]; exact tensor_power_nonzero h0 n
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) =>
    index_var c T n (fun v l => τ v l) ≠ 0) (fun τ => φ.val (index_var c T n (fun v l => τ v l)) + weighted_sum_indexed_norm_entropy_fiber β
        (fun v l => τ v l))
    (by obtain ⟨τ, -, h⟩ := exists_ne_zero_of_sum_ne_zero hs; exact ⟨τ, by simpa⟩)
  refine ⟨fun v l => τ v l, (mem_filter.1 hτ).2, ?_⟩
  have hB := φ.entropy_sum_log_card_bound (s := φ.val (index_var c T n fun v l => τ v l) + weighted_sum_indexed_norm_entropy_fiber β fun v l => τ v l) _
    (fun v a => ∑ i, β v (c v (a i))) (fun τ' hτ' => ?_) hs
  · rw [sum_weighted_count_equals_base, log_card_pi_fin_succ_indexed_norm_entropy_fiber_3, φ.entropy_nfold_product h0 (fun v a => β v (c v a))] at hB
    linarith
  refine (φ.complexity_weight_comparison hτ' (conditional_weight_sq := 0) (c := weighted_sum_indexed_norm_entropy_fiber β fun v l => τ' v l) fun x hx => ?_).trans
      ?_
  · simp [weighted_sum_expansion_indexed_norm_entropy_fiber β (nonzero_weighted_count_implies_fiber_match hx)]
  · rw [φ.complexity_zero_weight_eq_val hτ']; exact hmax τ' (mem_filter.2 ⟨mem_univ _, hτ'⟩)

end height_function_structure_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
