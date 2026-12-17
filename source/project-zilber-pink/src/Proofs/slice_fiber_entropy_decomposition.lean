module

public import Proofs.fiber_entropy_decomposition
public import Proofs.consistent_labeling_weight

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : M → (∀ v, X v) → ℚ} {S : Finset V} {m₀ : M}

omit [∀ v, Fintype (X v)] in
theorem case_split_slice_fiber_entropy_decomposition {u₀ : V} (h_u0_le_u : u₀ ∈ S) (z : ∀ v, X v × M) : sum_over_consistent_labelings S m₀ T z =
    if (∀ u ∈ S, (z u).2 = (z u₀).2) ∧ (∀ u ∉ S, (z u).2 = m₀) then T (z u₀).2 fun v => (z v).1
    else 0 := by
  rw [sum_over_consistent_labelings, Finset.sum_eq_single (z u₀).2 (fun m _ hm => if_neg fun h => hm (h.1 u₀ h_u0_le_u).symm)
    (by simp)]

omit [∀ v, Fintype (X v)] in
theorem nonzero_slice_fiber_entropy_decomposition (hS : S.Nonempty) (hT : T m₀ ≠ 0) : sum_over_consistent_labelings S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by
    rw [case_split_slice_fiber_entropy_decomposition hS.choose_spec]; simpa using hx⟩

omit [Fintype V] in
theorem nonempty_from_positive_g (F : valuation_class_entropy_decomposition_determinant_3 P) (y : V → P) (hg : 0 < F.g fun v : S => y v) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [valuation_class_entropy_decomposition_determinant_3.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => by simpa using u.2] at hg
  simp at hg

def slice (T : M → (∀ v, X v) → ℚ) (w : M → ∀ v, X v → ℝ) (c : V → ℝ) {n : ℕ} (ω : Fin n → M)
    (x : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, w (ω i) v (x v i) = c v then ∏ i, T (ω i) fun v => x v i else 0

omit [Fintype M] in
theorem fiber_decomposition_equiv_slice_fiber_entropy_decomposition_3 {n : ℕ} (ω : Fin n → M) {τ : M → ℕ} (h : ∀ m, #{i | ω i = m} = τ m) :
    ∃ e : (Σ m, Fin (τ m)) ≃ Fin n, ∀ p, ω (e p) = p.1 := by
  let f : ∀ m, Fin (τ m) ≃ {i // ω i = m} := fun m =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h])).symm
  exact ⟨(Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv ω), fun p => (f p.1 p.2).2⟩

theorem slice_inequality_with_weights (w : M → ∀ v, X v → ℝ) {n : ℕ} (ω : Fin n → M) {τ : M → ℕ}
    (h : ∀ m, #{i | ω i = m} = τ m) (σ : M → ∀ v, X v → ℕ) :
    approximation_data_structure_inner_product_convergence (indexed_mul fun m => index_var (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l, w m v l * σ m v l) ω) := by
  obtain ⟨e, he⟩ := fiber_decomposition_equiv_slice_fiber_entropy_decomposition_3 ω h
  refine multilinear_map_equivalence (fun v z => ∀ m, exact_fiber_type (z m) (σ m v))
    (fun v z i => z (e.symm i).1 (e.symm i).2)
    (fun x hx => ?_) fun x hx v m => (nonzero_count_implies_fibers_and_nonzero_terms (prod_ne_zero_iff.1 hx m (mem_univ _))).1 v
  have hω : ∀ i, ω i = (e.symm i).1 := fun i => by rw [← he, e.apply_symm_apply]
  have key : ∀ v, ∑ i, w (ω i) v (x v (e.symm i).1 (e.symm i).2) = ∑ m, ∑ l, w m v l * σ m v l :=
    fun v => by
      simp only [hω]
      exact (e.symm.sum_comp fun p => w p.1 v (x v p.1 p.2)).trans
        ((Fintype.sum_sigma _).trans (sum_congr rfl fun m _ => (hx v m).sum_over_enumeration (w m v)))
  simp only [slice]
  rw [if_pos key]
  simp only [hω, indexed_mul]
  refine Eq.trans ?_ (e.symm.prod_comp fun p : Σ m, Fin (τ m) => T p.1 fun v => x v p.1 p.2).symm
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun m _ => by rw [weighted_count_conditional, if_pos fun v => hx v m]; rfl

theorem phi_bound_with_slice (φ : height_function_structure_indexed_norm_entropy_fiber V) (hS : S.Nonempty) (hT : T m₀ ≠ 0) (wt : ∀ v, X v × M → ℝ)
    (c : V → ℝ) {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (word : W → Fin n → M)
    (h_intro_77 : Function.Injective word) (omega_singleton : W)
    (h0 : slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word omega_singleton) ≠ 0) :
    φ.val (sum_over_consistent_labelings S omega_singleton fun ω =>
        slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) + ∑ v, c v ≤
      n * φ.sup_valuation_ratio (sum_over_consistent_labelings S m₀ T) wt := by
  obtain ⟨u₀, h_u0_le_u⟩ := hS
  have supp : ∀ z : ∀ v, (Fin n → X v) × W,
      sum_over_consistent_labelings S omega_singleton (fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω)) z
        ≠ 0 →
      ∀ v, (v ∉ S → (z v).2 = omega_singleton) ∧
        ∑ i, wt v ((z v).1 i, if v ∈ S then word (z v).2 i else m₀) = c v := by
    intro z hz
    rw [case_split_slice_fiber_entropy_decomposition h_u0_le_u] at hz
    split_ifs at hz with hc
    · simp only [slice] at hz
      split_ifs at hz with hs
      · refine fun v => ⟨hc.2 v, ?_⟩
        rw [← hs v]
        by_cases boolean_component_weight : v ∈ S <;> simp [boolean_component_weight, hc.1 v]
      · exact absurd rfl hz
    · exact absurd rfl hz
  refine φ.multi_arg_phi_bound (nonzero_slice_fiber_entropy_decomposition ⟨u₀, h_u0_le_u⟩ hT) wt (nonzero_slice_fiber_entropy_decomposition (m₀ := omega_singleton)
    (T := fun ω => slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c (word ω))
    ⟨u₀, h_u0_le_u⟩ h0)
    (fun v a => (v ∉ S → a.2 = omega_singleton) ∧ ∑ i, wt v (a.1 i, if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i, if v ∈ S then word a.2 i else m₀)) (fun z hp => ?_) supp
    fun z hz => le_of_eq (sum_congr rfl fun v _ => (supp z hz v).2.symm)
  simp only [nat_poly_bound_growth_bound_predicates, case_split_slice_fiber_entropy_decomposition h_u0_le_u, slice]
  by_cases h_sum_le_tower : ∀ u ∈ S, (z u).2 = (z u₀).2
  · rw [if_pos ⟨h_sum_le_tower, fun v boolean_component_weight => (hp v).1 boolean_component_weight⟩, if_pos fun v => ?_]
    · refine prod_congr rfl fun i _ => ?_
      rw [if_pos ⟨fun u hu => by simp [hu, h_u0_le_u, h_sum_le_tower u hu], fun u hu => by simp [hu]⟩]
      simp [h_u0_le_u]
    · rw [← (hp v).2]
      by_cases boolean_component_weight : v ∈ S <;> simp [boolean_component_weight, h_sum_le_tower v]
  · rw [if_neg fun h => h_sum_le_tower h.1]
    push_neg at h_sum_le_tower
    obtain ⟨u, hu, kernel_nonzero⟩ := h_sum_le_tower
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h_intro_77.ne kernel_nonzero)
    exact (prod_eq_zero (mem_univ i) (if_neg fun h => hi (by simpa [hu, h_u0_le_u] using h.1 u hu))).symm

theorem sum_power_bound_slice_fiber_entropy_decomposition (E : M → ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ omega_singleton : Fin n → M,
      #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | omega_singleton i = m}} * ∏ i, E (omega_singleton i) ≤ B) :
    (∑ m, E m) ^ n ≤ (n + 1) ^ Fintype.card M * B := by
  let t : (Fin n → M) → M → Fin (n + 1) := fun ω m =>
    ⟨#{i | ω i = m}, Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin n))⟩
  have hp : ∀ ω : Fin n → M, ∏ i, E (ω i) = ∏ m, E m ^ #{i | ω i = m} := fun ω => by
    rw [← prod_fiberwise univ ω]
    exact prod_congr rfl fun m _ => prod_eq_pow_card fun i hi => by rw [(mem_filter.1 hi).2]
  rw [Fintype.sum_pow, ← sum_fiberwise univ t]
  calc _ ≤ ∑ alg_hom_2 : M → Fin (n + 1), B := sum_le_sum fun τ _ => ?_
    _ = _ := by simp
  by_cases kernel_nonzero : (univ.filter fun ω => t ω = τ).Nonempty
  · obtain ⟨omega_singleton, h_extra_51⟩ := kernel_nonzero
    have hf : (univ.filter fun ω => t ω = τ) =
        univ.filter fun ω : Fin n → M => ∀ m, #{i | ω i = m} = #{i | omega_singleton i = m} := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, ← (mem_filter.1 h_extra_51).2, t, funext_iff, Fin.ext_iff]
    have hc : ∀ ω ∈ ({ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | omega_singleton i = m}} : Finset _),
        ∏ i, E (ω i) = ∏ i, E (omega_singleton i) := fun ω hω => by
      rw [hp, hp omega_singleton]
      exact prod_congr rfl fun m _ => by rw [(mem_filter.1 hω).2 m]
    rw [hf, sum_congr rfl hc, sum_const, nsmul_eq_mul]
    exact h omega_singleton
  · rw [not_nonempty_iff_eq_empty.1 kernel_nonzero, sum_empty]
    exact hB

variable (F : valuation_class_entropy_decomposition_determinant_3 P)

theorem entropy_weighted_sum_bound (y : V → P) (hS : S.Nonempty) (hT : ∀ m, T m ≠ 0) (wt : ∀ v, X v × M → ℝ) {n : ℕ}
    (omega_singleton : Fin n → M) :
    ∑ i, (entropy_structure_instance F y).sup_valuation_ratio (T (omega_singleton i)) (fun v a => wt v (a, if v ∈ S then omega_singleton i else m₀)) +
      (F.g fun v : S => y v) * Real.log #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | omega_singleton i = m}} ≤
      n * (entropy_structure_instance F y).sup_valuation_ratio (sum_over_consistent_labelings S m₀ T) wt +
        F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M * Real.log (n + 1) := by
  choose σ h_sigma_exists_2 hσ using fun m => (entropy_structure_instance F y).exists_common_top_time (fun _ a => a)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) (hT m) #{i | omega_singleton i = m}
  let W := {ω : Fin n → M // ∀ m, #{i | ω i = m} = #{i | omega_singleton i = m}}
  let c : V → ℝ := fun v => ∑ m, ∑ l, wt v (l, if v ∈ S then m else m₀) * σ m v l
  have hR := fun ω : W =>
    slice_inequality_with_weights (T := T) (fun m v a => wt v (a, if v ∈ S then m else m₀)) ω.1 ω.2 σ
  have hU : ∀ ω : W, slice T (fun m v a => wt v (a, if v ∈ S then m else m₀)) c ω.1 ≠ 0 :=
    fun ω hω => by
    simp only [c] at hω
    choose x hx using fun m => Function.ne_iff.1 (h_sigma_exists_2 m)
    obtain ⟨A, hA⟩ := hR ω
    exact prod_ne_zero_iff.2 (fun m _ => hx m) ((hA fun v m => x m v).trans (by simp [hω, factor_sum_product]))
  have hchain := F.error_bound_for_injective_evaluation _ y S hS (fun ω => ⟨hU ω, F.lift_zmod_equidistribution_approximation (hR ω) y⟩) ⟨omega_singleton, fun _ => rfl⟩
  have complex_sign_to_zmod2 := phi_bound_with_slice (entropy_structure_instance F y) hS (hT m₀) wt c Subtype.val Subtype.val_injective
    ⟨omega_singleton, fun _ => rfl⟩ (hU _)
  have hc : ∑ v, c v = ∑ m, weighted_sum_indexed_norm_entropy_fiber (fun v a => wt v (a, if v ∈ S then m else m₀)) (σ m) := sum_comm
  have hsum := sum_le_sum fun m (_ : m ∈ univ) => (hσ m).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log (y := n + 1)
      (by positivity) (by gcongr; exact_mod_cast (card_filter_le _ _).trans_eq (card_fin n))) (by
        positivity))
      (F.g_is_nonneg y)))
  rw [F.indexed_mul _ h_sigma_exists_2] at hchain
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  unfold sum_over_consistent_labelings at complex_sign_to_zmod2 ⊢
  rw [fiber_sum_reindex_slice_fiber_entropy_decomposition (fun m => (entropy_structure_instance F y).sup_valuation_ratio (T m) fun v a => wt v (a, if v ∈ S then m else m₀)) omega_singleton,
    Fintype.card_subtype] at *
  simp only [entropy_val_simp, entropy_G_simp, mul_comm (Nat.cast _)] at *
  linarith

theorem entropy_log_sum_inequality (y : V → P) (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v)
    (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((entropy_structure_instance F y).sup_valuation_ratio (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) /
        F.g fun v : S => y v)) ≤
      (entropy_structure_instance F y).sup_valuation_ratio (sum_over_consistent_labelings S m₀ T) wt := by
  have hS := nonempty_from_positive_g F y hg
  set g := F.g fun v : S => y v
  set C := F.g y * (∑ v, (Fintype.card (X v) : ℝ)) * Fintype.card M
  refine asymptotic_linear_inequality_slice_fiber_entropy_decomposition (C := C + g * Fintype.card M) fun n => ?_
  have : Nonempty M := ⟨m₀⟩
  have key := sum_power_bound_slice_fiber_entropy_decomposition (fun m => Real.exp ((entropy_structure_instance F y).sup_valuation_ratio (T m)
    (fun v a => wt v (a, if v ∈ S then m else m₀)) / g)) n (Real.exp_pos _).le
    (B := Real.exp ((n * (entropy_structure_instance F y).sup_valuation_ratio (sum_over_consistent_labelings S m₀ T) wt + C * Real.log (n + 1)) / g))
    fun omega_singleton => by
      have hc := entropy_weighted_sum_bound (m₀ := m₀) F y hS hT wt omega_singleton
      have hpos : (0 : ℝ) < #{ω : Fin n → M | ∀ m, #{i | ω i = m} = #{i | omega_singleton i = m}} := by
        exact_mod_cast card_pos.2 ⟨omega_singleton, mem_filter.2 ⟨mem_univ _, fun _ => rfl⟩⟩
      rw [← Real.exp_sum, ← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp, ← sum_div,
        le_div_iff₀ hg,
        add_mul, div_mul_cancel₀ _ hg.ne']
      linarith
  have h1 := Real.log_le_log (by positivity) key
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hg.le
  rw [mul_add, mul_div_cancel₀ _ hg.ne'] at h2
  nlinarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
