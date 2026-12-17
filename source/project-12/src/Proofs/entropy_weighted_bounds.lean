module

public import Proofs.valuation_fiber_entropy
import Proofs.height_log_correction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

section entropy_structure_instance
variable (F : valuation_class_entropy_decomposition_determinant_2 P) (y : V → P)

theorem entropy_log_card_additivity {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V)
    (h0 : T ≠ 0) : F.val (mk_valuation_data_entropy_decomposition_determinant (add_params T (constant_on_finset_indicator (A := M) S)) y) =
      F.val (mk_valuation_data_entropy_decomposition_determinant T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ y h0 (basis_element_nonzero_entropy_decomposition_determinant S), F.val_subset_eq_g_times_log_card]

def entropy_structure_instance : valuation_structure_indexed_norm_entropy_fiber V where
  val T := F.val (mk_valuation_data_entropy_decomposition_determinant T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.g_nonneg_cone_color_count _
  g_le_b _ := F.g_monotone_range (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.project_x h0
  eval_eq_identity_under_condition hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.max_coeff_sum_le T y h h0
  map_gen_x h _ := F.map_gen_x h y
  unit := entropy_log_card_additivity F y

@[simp] theorem entropy_val_simp (T : (∀ v, X v) → ℚ) : (entropy_structure_instance F y).val T = F.val (mk_valuation_data_entropy_decomposition_determinant T y) := rfl
@[simp] theorem entropy_G_simp : (entropy_structure_instance F y).G = F.g y := rfl
@[simp] theorem entropy_g_simp (S : Finset V) : (entropy_structure_instance F y).g S = F.g fun v : S => y v := rfl
end entropy_structure_instance

namespace valuation_structure_indexed_norm_entropy_fiber
variable (φ : valuation_structure_indexed_norm_entropy_fiber V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem entropy_bound_with_coefficients (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (h : color_indicator c T n τ ≠ 0) :
    φ.val (color_indicator c T n τ) + weighted_type_sum β τ ≤ n * φ.sup_valuation_ratio T fun v a => β v (c v a) :=
  φ.valuation_bound_by_optimal_height ((mv_polynomial_weight_bounded.Le_refl _ _).color_indicator c β) h

theorem entropy_zero_weight_equals_val {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.sup_valuation_ratio T 0 = φ.val T := by
  refine le_antisymm (φ.optimal_height_leq_s h0 fun n τ h => by simpa [weighted_type_sum] using φ.valuation_bound_by_degree_height_entropy_bounds h) ?_
  simpa using φ.valuation_bound_via_indexed_family (T := T) (wt := 0) (w := 0) (n := 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [power_2]) (by simp) (by simp) h0

theorem entropy_weight_monotonicity {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt conditional_weight_sq : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, conditional_weight_sq v (x v) + c) : φ.sup_valuation_ratio T wt ≤ φ.sup_valuation_ratio T conditional_weight_sq + c := by
  refine φ.optimal_height_leq_s h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw : weighted_type_sum wt τ ≤ weighted_type_sum conditional_weight_sq τ + n * c := by
    rw [weighted_sum_decomposition_indexed_norm_entropy_fiber wt (weighted_count_nonzero_implies_type_match hz), weighted_sum_decomposition_indexed_norm_entropy_fiber conditional_weight_sq (weighted_count_nonzero_implies_type_match hz), sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun v i => conditional_weight_sq v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (weighted_count_nonzero_implies_standard_nonzero hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.entropy_bound_with_coefficients (fun _ a => a) conditional_weight_sq T n τ hp]

private theorem entropy_transfer_via_relation {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (h : mv_polynomial_weight_bounded S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.sup_valuation_ratio S ws ≤ φ.sup_valuation_ratio T wt := by
  refine φ.optimal_height_leq_s h0 fun n τ hp => φ.valuation_bound_by_optimal_height (mv_polynomial_weight_bounded.color_indicator (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.power_2 n

theorem entropy_transfer_via_matrix {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = tensor_contraction (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.sup_valuation_ratio S ws ≤ φ.sup_valuation_ratio T wt :=
  φ.entropy_transfer_via_relation (.bounded_ratio_of_integer_matrix A h hw) h0

theorem entropy_transfer_via_polynomial {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}
    (h : polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.sup_valuation_ratio S ws ≤ φ.sup_valuation_ratio T wt :=
  φ.entropy_transfer_via_relation ⟨A, e, h, hw⟩ h0

theorem entropy_transfer_via_map {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.sup_valuation_ratio S ws ≤ φ.sup_valuation_ratio T wt :=
  φ.entropy_transfer_via_relation ((mv_polynomial_weight_bounded.Le_refl _ _).reindex_T f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0

theorem entropy_subadditivity_height_entropy_bounds {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.sup_valuation_ratio (add_params S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.sup_valuation_ratio S ws + φ.sup_valuation_ratio T wt := by
  refine φ.optimal_height_leq_s (mul_ne_zero_2 hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := weighted_count_nonzero_implies_type_match hz
  set τ : ∀ v, X v → ℕ := fun v => complexity_card_filter Prod.fst (z v)
  set τ' : ∀ v, Y v → ℕ := fun v => complexity_card_filter Prod.snd (z v)
  have hsplit (x : ∀ v, Fin n → X v × Y v) (hx : ∀ v, complexity_card_filter (fun a => a) (x v) = σ v) :
      color_indicator (fun _ a => a) (add_params S T) n σ x =
        color_indicator (fun _ a => a) S n τ (fun v i => (x v i).1) * color_indicator (fun _ a => a) T n τ' fun v i => (x v i).2 := by
    rw [weighted_count_matches_when_type_matches _ _ hx, weighted_count_matches_when_type_matches, weighted_count_matches_when_type_matches]
    · exact prod_mul_distrib
    · exact fun v => fiber_count_congr_of_index_fibers Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => fiber_count_congr_of_index_fibers Prod.fst ((hx v).trans (hσ v).symm)
  have kernel_nonzero_3 := mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1 : color_indicator (fun _ a => a) S n τ ≠ 0 := Function.ne_iff.2 ⟨_, kernel_nonzero_3.1⟩
  have h2 : color_indicator (fun _ a => a) T n τ' ≠ 0 := Function.ne_iff.2 ⟨_, kernel_nonzero_3.2⟩
  have hres : integer_representable (color_indicator (fun _ a => a) (add_params S T) n σ)
      (add_params (color_indicator (fun _ a => a) S n τ) (color_indicator (fun _ a => a) T n τ')) :=
    multiset_integral_agrees_on_support (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => complexity_card_filter (fun a => a) a = σ v) hsplit
      fun _ => weighted_count_zero_when_type_mismatch _ _
  have boolean_component_weight := (φ.mono hres hp).trans (φ.eval_eq_identity_under_condition h1 h2)
  have hw : weighted_type_sum (fun v a => ws v a.1 + wt v a.2) σ = weighted_type_sum ws τ + weighted_type_sum wt τ' := by
    rw [weighted_sum_decomposition_indexed_norm_entropy_fiber _ hσ, weighted_sum_decomposition_indexed_norm_entropy_fiber ws (weighted_count_nonzero_implies_type_match kernel_nonzero_3.1), weighted_sum_decomposition_indexed_norm_entropy_fiber wt (weighted_count_nonzero_implies_type_match kernel_nonzero_3.2)]
    simp only [sum_add_distrib]
  linarith [φ.entropy_bound_with_coefficients (fun _ a => a) ws S n τ h1, φ.entropy_bound_with_coefficients (fun _ a => a) wt T n τ' h2]

theorem entropy_power_scaling {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.sup_valuation_ratio (power_2 n T) (fun v a => ∑ i, wt v (a i)) = n * φ.sup_valuation_ratio T wt := by
  refine le_antisymm (φ.optimal_height_leq_s (tensor_power_nonzero_in_good_family h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.valuation_bound_by_optimal_height (mv_polynomial_weight_bounded.color_indicator (fun _ a => a) _ ?_) hp
    exact (mv_polynomial_weight_bounded.Le_refl _ _).reindex_T (fun v => fin_m_n_to_fin_mn_equiv (X v) m n) (fun _ _ => True) (fun z _ => (standard_count_multiplicative T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (sum_over_flattened_index (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have := φ.entropy_zero_weight_equals_val (tensor_power_nonzero_in_good_family h0 0)
      rw [φ.valuation_of_zero_exponent_is_zero] at this
      simpa [Pi.zero_def] using this.ge
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.optimal_height_leq_s h0 fun m τ hp => ?_
    rw [← mul_div_assoc, le_div_iff₀' hn', mul_add, ← φ.pow n hp]
    refine φ.valuation_bound_via_indexed_family (fun _ a j i => a i j) (fun v a => ∀ i, complexity_card_filter (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (tensor_power_nonzero_in_good_family hp n)
    · exact (prod_congr rfl fun i _ => weighted_count_matches_when_type_matches _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i, hi⟩ := not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (weighted_count_zero_when_type_mismatch _ T hi)
    · refine le_of_eq ?_
      calc (n : ℝ) * weighted_type_sum wt τ = ∑ _i : Fin n, weighted_type_sum wt τ := by simp
        _ = ∑ i, ∑ v, ∑ j, wt v (x v i j) := sum_congr rfl fun i _ => weighted_sum_decomposition_indexed_norm_entropy_fiber wt fun v => hx v i
        _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem height_monotone_under_val_bound (ψ : valuation_structure_indexed_norm_entropy_fiber V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, color_indicator (fun _ a => a) T n τ ≠ 0 →
      φ.val (color_indicator (fun _ a => a) T n τ) ≤ ψ.val (color_indicator (fun _ a => a) T n τ)) :
    φ.sup_valuation_ratio T wt ≤ ψ.sup_valuation_ratio T wt :=
  φ.optimal_height_leq_s h0 fun n τ hp => by linarith [h n τ hp, ψ.entropy_bound_with_coefficients (fun _ a => a) wt T n τ hp]

private theorem height_subadditive_over_finite_family {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u : Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.sup_valuation_ratio (indexed_mul fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.sup_valuation_ratio (T (u i)) wt := by
  induction n with
  | zero =>
    have h0 : (indexed_mul fun i => T (u i)) ≠ 0 := tensor_product_nonzero_entropy_decomposition_determinant hu
    have h1 : (indexed_mul fun i => T (u i)) = power_2 0 (0 : (∀ v, X v) → ℚ) := funext fun _ => by simp [indexed_mul, power_2]
    have h2 := φ.entropy_zero_weight_equals_val h0
    rw [h1, φ.valuation_of_zero_exponent_is_zero] at h2
    simpa [h1, Pi.zero_def] using h2.le
  | succ n ih =>
    have ht : ∀ i : Fin n, T (u i.succ) ≠ 0 := fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.entropy_subadditivity_height_entropy_bounds (hu 0) (tensor_product_nonzero_entropy_decomposition_determinant ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.entropy_transfer_via_map (fun _ a => (a 0, fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (tensor_product_nonzero_entropy_decomposition_determinant hu)
      fun v a => (Fin.sum_univ_succ _).le

private theorem decompose_sum_height_bound {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      color_indicator (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + weighted_type_sum wt τ ≤ ∑ i, φ.sup_valuation_ratio (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, complexity_card_filter (fun a => a) (z v) = τ v then indexed_mul (fun i => T (u i)) z else 0,
    funext fun z => ?_, fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [weighted_count_matches_when_type_matches _ _ hz, power_2, indexed_mul, Finset.sum_apply, Fintype.prod_sum]
    · simp [weighted_count_zero_when_type_mismatch _ _ hz]
  · have hT (i : Fin n) : T (u i) ≠ 0 := fun h => hu <| funext fun z => by
      simp [indexed_mul, prod_eq_zero (f := fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT, le_trans ?_ (φ.height_subadditive_over_finite_family T wt u hT)⟩
    rw [← one_mul (φ.sup_valuation_ratio _ _), ← Nat.cast_one (R := ℝ)]
    exact φ.valuation_bound_via_indexed_family (fun _ a _ => a) (fun v a => complexity_card_filter (fun a => a) a = τ v)
      (fun x hx => by simp [power_2, hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [weighted_sum_decomposition_indexed_norm_entropy_fiber wt hx]) hu

theorem height_sum_log_card_bound {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.sup_valuation_ratio (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.sup_valuation_ratio (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  classical
  refine φ.optimal_height_leq_s hs fun n τ hp => ?_
  obtain ⟨W, hW, hle⟩ := φ.decompose_sum_height_bound T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - weighted_type_sum wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
    linarith
  · have h1 : ∑ i, φ.sup_valuation_ratio (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [(hle u hu).2]

private theorem height_sum_exp_bound {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K) := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u / G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hcard : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w)
    (fun u hu => by linarith [h u hu, hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) := by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u / G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)], sum_const, nsmul_eq_mul, card_univ]
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]

private theorem height_sum_exp_log_bound {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.sup_valuation_ratio (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.sup_valuation_ratio (T m) wt / G)) := by
  classical
  refine height_bound_with_log_correction_height_entropy_bounds.optimal_height_leq_s (C := φ.G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hle⟩ := φ.decompose_sum_height_bound T wt n τ
  rw [hW] at hp ⊢
  have h1 := φ.height_sum_exp_bound W (K := M → Fin (n + 1)) (fun u m => ⟨complexity_card_filter (fun a => a) u m, fiber_count_lt_succ_indexed_norm_entropy_fiber_2 ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2 : ∑ u : Fin n → M, Real.exp ((∑ i, φ.sup_valuation_ratio (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.sup_valuation_ratio (T m) wt / G)) ^ n := by
      simp only [sum_div, Real.exp_sum, Fintype.sum_pow]
    simp only [h2, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc : complexity_card_filter (fun a => a) u = complexity_card_filter (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun h m)
    rw [fiber_count_sum_decomposition (fun a => a) u fun m => φ.sup_valuation_ratio (T m) wt,
      fiber_count_sum_decomposition (fun a => a) u' fun m => φ.sup_valuation_ratio (T m) wt, hc]

theorem exp_height_sum_le_sum_exp_height {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.sup_valuation_ratio (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.sup_valuation_ratio (T m) wt / G) := by
  classical
  have hmem (m : M) : m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0 := by simp
  have hT : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m := by rw [← sum_subtype _ hmem, sum_filter_ne_zero]
  have h1 := φ.height_sum_exp_log_bound (fun m : {m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.sup_valuation_ratio (T m) wt / G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, (hmem m₀).2 hm₀⟩)).1 h1

theorem common_top_time_exists (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ) :
    ∃ τ, color_indicator c T n τ ≠ 0 ∧ n * (φ.sup_valuation_ratio T fun v a => β v (c v a)) ≤ φ.val (color_indicator c T n τ) + weighted_type_sum β τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), color_indicator c T n (fun v l => τ v l) ≠ 0 := sum_weighted_counts_equals_standard_count c T n ▸ tensor_power_nonzero_in_good_family h0 n
  obtain ⟨τ₀, -, h_tau0_nonneg⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) => color_indicator c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (color_indicator c T n fun v l => τ v l) + weighted_type_sum β fun v l => τ v l) ⟨τ₀, by simpa using h_tau0_nonneg⟩
  refine ⟨_, (mem_filter.1 hτ).2, ?_⟩
  rw [← φ.entropy_power_scaling h0, ← log_card_pi_fin_succ_indexed_norm_entropy_fiber_2, ← sum_weighted_counts_equals_standard_count c T n]
  refine φ.height_sum_log_card_bound _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.entropy_zero_weight_equals_val hσ]
  exact φ.entropy_weight_monotonicity hσ fun z hz => by simp [weighted_sum_decomposition_indexed_norm_entropy_fiber β (weighted_count_nonzero_implies_type_match hz)]

end valuation_structure_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
