module

public import Proofs.fiber_cardinality_weighted_sum
public import Proofs.norm_entropy_fiber_2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : M → (∀ v, X v) → ℚ} {S : Finset V} {m₀ : M}

omit [∀ v, Fintype (X v)] in
theorem slice_expansion {u₀ : V} (h_u0_le_u : u₀ ∈ S) (z : ∀ v, X v × M) : def_indexed_norm_entropy_fiber_2 S m₀ T z =
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1 else 0 :=
  sum_eq_single _ (fun _ _ hm => ite_eq_right fun h => hm (h.1 u₀ h_u0_le_u).symm) fun h => (h (mem_univ _)).elim

omit [∀ v, Fintype (X v)] in
theorem slice_nonzero (hS : S.Nonempty) (hT : T m₀ ≠ 0) : def_indexed_norm_entropy_fiber_2 S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  obtain ⟨u₀, h_u0_le_u⟩ := hS
  refine Function.ne_iff.2 ⟨fun v => (x v, m₀), ?_⟩
  rw [slice_expansion h_u0_le_u]
  exact ite_ne_right_iff.2 ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, hx⟩

omit [Fintype V] in
theorem positive_degree_implies_nonempty (F : valuation_class_entropy_decomposition_determinant_2 P) (y : V → P) (hg : 0 < F.g fun v : S => y v) : S.Nonempty := by
  refine nonempty_iff_ne_empty.2 fun h => hg.ne' ?_
  subst h
  rw [valuation_class_entropy_decomposition_determinant_2.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => (notMem_empty _ u.2).elim, zero_div]

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n : ℕ} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

omit [Fintype M] in
theorem fiber_decomposition_equiv_slice_fiber_entropy_decomposition_2 {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m) :
    ∃ e : (Σ m, Fin (τ m)) ≃ Fin n, ∀ p, ω (e p) = p.1 := by
  have e m : Fin (τ m) ≃ {i // ω i = m} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  exact ⟨(Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv ω), fun p => (e p.1 p.2).2⟩

theorem slice_expansion_with_fibers (w : M → ∀ v, X v → ℝ) {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m)
    (σ : M → ∀ v, X v → ℕ) : approximation_data_structure_inner_product_convergence (indexed_mul fun m => color_indicator (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  obtain ⟨e, he⟩ := fiber_decomposition_equiv_slice_fiber_entropy_decomposition_2 ω h
  refine support_preserving_map_relation (fun v a => ∀ m, exact_fiber_cardinality (a m) (σ m v)) (fun _ a i => a (e.symm i).1 (e.symm i).2)
    (fun z hz => ?_) fun z hz v m => (nonzero_implies_fiber_and_nonzero (prod_ne_zero_iff.1 hz m (mem_univ m))).1 v
  rw [slice, ite_eq_left fun v => ?_, ← e.prod_comp, Fintype.prod_sigma]
  · refine prod_congr rfl fun m _ => ?_
    refine (fiber_count_function_evaluation ..).trans ((ite_eq_left fun v => hz v m).trans ?_)
    exact prod_congr rfl fun j _ => by rw [he, e.symm_apply_apply]
  · rw [← e.sum_comp, Fintype.sum_sigma]
    refine sum_congr rfl fun m _ => ?_
    rw [← (hz v m).supported_on_finset_sum_eq]
    exact sum_congr rfl fun j _ => by rw [he, e.symm_apply_apply]

theorem main_slice_inequality (φ : valuation_structure_indexed_norm_entropy_fiber V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ) (c : V → ℝ) {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (word : W → Fin n → M) (h_intro_23 : Function.Injective word) (omega_singleton : W)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word omega_singleton) ≠ 0) :
    φ.val (def_indexed_norm_entropy_fiber_2 S omega_singleton fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.sup_valuation_ratio (def_indexed_norm_entropy_fiber_2 S m₀ T) wt := by
  obtain ⟨u₀, h_u0_le_u⟩ := id hS
  have key (z : ∀ v, (Fin n → X v) × W) (hz : def_indexed_norm_entropy_fiber_2 S omega_singleton (fun ω =>
      slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z ≠ 0) (v : V) :
      (v ∉ S → (z v).2 = omega_singleton) ∧ ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    rw [slice_expansion h_u0_le_u] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := ite_ne_right_iff.1 hz
    refine ⟨h2 v, Eq.trans (sum_congr rfl fun i _ => ?_) ((ite_ne_right_iff.1 h3).1 v)⟩
    exact congrArg (fun m => wt v ((z v).1 i, m)) (ite_congr rfl (fun boolean_component_weight => by rw [h1 v boolean_component_weight]) fun _ => rfl)
  refine φ.entropy_bound_via_multiset_construction (Z := fun v => (Fin n → X v) × W) (slice_nonzero hS hT) wt
    (slice_nonzero (m₀ := omega_singleton) hS (by exact h0))
    (fun v a => (v ∉ S → a.2 = omega_singleton) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hz => ?_) key
    fun z hz => (sum_congr rfl fun v _ => (key z hz v).2).ge
  simp only [power_2, slice_expansion h_u0_le_u, h_u0_le_u, ite_true]
  by_cases h : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [ite_eq_left ⟨h, fun u hu => (hz u).1 hu⟩, slice, ite_eq_left fun v => ?_]
    · exact prod_congr rfl fun i _ => (ite_eq_left
        ⟨fun u hu => by rw [ite_eq_left hu, h u hu], fun u hu => ite_eq_right hu⟩).symm
    · refine Eq.trans (sum_congr rfl fun i _ => ?_) (hz v).2
      exact congrArg (fun m => wt v ((z v).1 i, m)) (ite_congr rfl (fun boolean_component_weight => by rw [h v boolean_component_weight]) fun _ => rfl)
  · rw [ite_eq_right fun h' => h h'.1]
    simp only [not_forall] at h
    obtain ⟨u, hu, h⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h_intro_23.ne h)
    exact (prod_eq_zero (mem_univ i) (ite_eq_right fun h' => hi ((ite_eq_left hu).symm.trans (h'.1 u hu)))).symm

theorem power_sum_bound_slice_fiber_entropy_decomposition (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ omega_singleton : Fin n → M, #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | omega_singleton i = m}} * ∏ i, E (omega_singleton i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let ty (ω : Fin n → M) (m : M) : Fin (n + 1) :=
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le ..).trans (card_fin n).le)⟩
  have hE (ω : Fin n → M) : ∏ i, E (ω i) = ∏ m, E m ^ (ty ω m : ℕ) := by
    rw [← prod_fiberwise univ ω]
    refine prod_congr rfl fun m _ => ?_
    rw [prod_congr rfl (g := fun _ => E m) fun i hi => by rw [(mem_filter.1 hi).2], prod_const]
  rw [← Fin.prod_const, Fintype.prod_sum, ← sum_fiberwise univ ty]
  refine (sum_le_card_nsmul _ _ B fun t _ => ?_).trans (by simp)
  rcases ({ω | ty ω = t} : Finset (Fin n → M)).eq_empty_or_nonempty with ht | ⟨omega_singleton, ht⟩
  · rwa [ht, sum_empty]
  · obtain rfl := (mem_filter.1 ht).2
    rw [sum_congr rfl (g := fun _ => ∏ i, E (omega_singleton i)) fun ω hω => by rw [hE, hE, (mem_filter.1 hω).2], sum_const,
      nsmul_eq_mul]
    refine le_of_eq_of_le ?_ (h omega_singleton)
    simp only [ty, funext_iff, Fin.mk.injEq]

variable (F : valuation_class_entropy_decomposition_determinant_2 P)

theorem entropy_bound_with_type_distribution (y : V → P) (hS : S.Nonempty) (hT : ∀ m, T m ≠ 0) (wt : ∀ v, X v × M → ℝ) {n : ℕ} (omega_singleton : Fin n → M) :
    ∑ i, (entropy_structure_instance F y).sup_valuation_ratio (T (omega_singleton i)) (fun v a => wt v (a, if v ∈ S then omega_singleton i else m₀)) + (F.g fun v : S => y v) *
      Real.log #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | omega_singleton i = m}} ≤ n * (entropy_structure_instance F y).sup_valuation_ratio (def_indexed_norm_entropy_fiber_2 S m₀ T) wt +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M * Real.log (n + 1) := by
  set w : M → ∀ v, X v → ℝ := fun m v a => wt v (a, if v ∈ S then m else m₀)
  set τ : M → ℕ := fun m => #{i | omega_singleton i = m}
  choose σ hσ htop using fun m => (entropy_structure_instance F y).common_top_time_exists (fun _ a => a) (w m) (hT m) (τ m)
  set c : V → ℝ := fun v => ∑ m, ∑ l, w m v l * σ m v l
  have hres (ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m}) := slice_expansion_with_fibers (T := T) w ω.1 ω.2 σ
  have kernel_nonzero_3 (ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m}) := (hres ω).ne_zero_of_equiv (tensor_product_nonzero_entropy_decomposition_determinant hσ)
  have h1 := F.chain_property (fun ω : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m} => slice T w c ω.1) y S hS
    (fun ω => ⟨kernel_nonzero_3 ω, (F.indexed_mul _ hσ y).ge.trans (F.project_x (hres ω) y)⟩) ⟨omega_singleton, fun _ => rfl⟩
  have h2 := main_slice_inequality (entropy_structure_instance F y) hS (hT m₀) wt c
    (Subtype.val : {ω : Fin n → M // ∀ m, #{i | ω i = m} = τ m} → _) Subtype.val_injective ⟨omega_singleton, fun _ => rfl⟩
    (kernel_nonzero_3 _)
  have h3 : ∑ i, (entropy_structure_instance F y).sup_valuation_ratio (T (omega_singleton i)) (w (omega_singleton i)) ≤
      ∑ m, (F.val (mk_valuation_data_entropy_decomposition_determinant (color_indicator (fun _ a => a) (T m) (τ m) (σ m)) y) + weighted_type_sum (w m) (σ m) +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1)) := by
    rw [fiberwise_sum_reindexing (fun m => (entropy_structure_instance F y).sup_valuation_ratio (T m) (w m)) omega_singleton]
    refine sum_le_sum fun m _ => (mul_comm ..).trans_le ((htop m).trans ?_)
    have hτ : (τ m : ℝ) ≤ n := Nat.cast_le.2 ((card_filter_le ..).trans (card_fin n).le)
    have hg := F.g_nonneg_cone_color_count y
    rw [entropy_val_simp, entropy_G_simp, mul_assoc (F.g y)]
    gcongr
  have h4 : ∑ m, weighted_type_sum (w m) (σ m) = ∑ v, c v := sum_comm
  rw [Fintype.card_subtype] at h1
  rw [sum_add_distrib, sum_add_distrib, h4, sum_const, card_univ, nsmul_eq_mul] at h3
  have h5 := add_le_add h1 (le_refl (∑ v, c v)) |>.trans h2
  linarith

theorem log_sum_exp_bound (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((entropy_structure_instance F y).sup_valuation_ratio (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (entropy_structure_instance F y).sup_valuation_ratio (def_indexed_norm_entropy_fiber_2 S m₀ T) wt := by
  have entropy_bound_fn := fun n => entropy_bound_with_type_distribution (m₀ := m₀) (n := n) F y (positive_degree_implies_nonempty F y hg) hT wt
  set g := F.g fun v : S => y v
  set γ : M → ℝ := fun m => (entropy_structure_instance F y).sup_valuation_ratio (T m) fun v a => wt v (a, if v ∈ S then m else m₀)
  set Γ := (entropy_structure_instance F y).sup_valuation_ratio (def_indexed_norm_entropy_fiber_2 S m₀ T) wt
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine log_bound_implies_inequality (C := C + g * Fintype.card M) fun n => ?_
  have h1 := power_sum_bound_slice_fiber_entropy_decomposition (fun m => Real.exp (γ m / g)) n (Real.exp_pos ((n * Γ + C * Real.log (n + 1)) / g)).le
    fun omega_singleton => by
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | omega_singleton i = m}} :=
        Nat.cast_pos.2 (card_pos.2 ⟨omega_singleton, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩)
      rw [← Real.exp_log hpos, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← sum_div, le_div_iff₀ hg, add_mul,
        div_mul_cancel₀ _ hg.ne']
      linarith [entropy_bound_fn n omega_singleton]
  have hsum : 0 < ∑ m, Real.exp (γ m / g) := sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, mem_univ _⟩
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log (pow_pos hsum n) h1) hg.le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_pow, Real.log_exp, mul_add,
    mul_div_cancel₀ _ hg.ne'] at h2
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
