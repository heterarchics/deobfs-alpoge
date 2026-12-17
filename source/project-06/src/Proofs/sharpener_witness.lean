module

public import Proofs.ultrafilter_limit_entropy
import Proofs.entropy_limit_convergence

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open coupling_entropy_bounds
variable {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ}

private theorem approximation_data_indexed_norm_entropy_fiber.exists_sharpener_witness (Φ : approximation_data_indexed_norm_entropy_fiber F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) : ∃ sh w, doubly_stochastic_support s.v sh w ∧ convexity_wrt_functional Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : Φ.q (s.replace_coefficients_basis_system_property_preservation β) = 0 :=
      tendsto_nhds_unique (Φ.limit_tendsto (preservation_of_under_beta hs β)) (by simp only [vanishes_when_rho_empty, tendsto_const_nhds])
    have hs0 : Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h : ∀ᶠ p in ultrafilter_on_pairs, ∃ x : ℕ × (bool_or_finset_sum E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      good_configuration_coupling_entropy_bounds (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ valid_coupling s.v x.2.1 x.2.2 := by
    filter_upwards [filter_le_2 (filter_eventually_first_ge_two_and_second_ge_I (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := existence_of_good_configuration_coupling_entropy_bounds (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := existence_of_coupling ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, h_approx_cond_2, -⟩ := prime_decomposition_existence F hs Φ.Φ Φ.le Φ.q (fun β => Φ.limit_tendsto (preservation_of_under_beta hs β)) hx
  exact ⟨_, w, hw, h_approx_cond_2⟩

private theorem valid_closed_under_join {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : path_x Nat_index_type → Prop}
    {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (hs : s.is_basis_x Q) (hs' : s'.is_basis_x Q) : (s.eval_finset_sum_valuation_height_bounds_5 s').is_basis_x Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, hi]⟩

private theorem sharpener_card_sum_eq_card_rho {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} {sh w} (h : doubly_stochastic_support (s.eval_finset_sum_valuation_height_bounds_5 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r : ρ') (i : κ) : w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r : ρ) (i : κ') : w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r : ρ) : ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]

private theorem approximation_data_indexed_norm_entropy_fiber.q_subadditivity_with_shift (Φ : approximation_data_indexed_norm_entropy_fiber F I E) {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (c : ℝ)
    (hs : s.is_basis_x (modular_action_structure I E)) (hs' : s'.is_basis_x (modular_action_structure I E)) :
    Φ.q (s.eval_finset_sum_valuation_height_bounds_5 s') + Fintype.card ρ * c ≤ Φ.q ((s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c).eval_finset_sum_valuation_height_bounds_5 s') := by
  obtain ⟨sh, w, hw, h_approx_cond_2⟩ := Φ.exists_sharpener_witness (valid_closed_under_join hs hs')
  refine le_of_eq_of_le ?_ (h_approx_cond_2 (Sum.elim (fun i => s.β i + c) s'.β))
  simp [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, ← sum_mul, sharpener_card_sum_eq_card_rho hw]

theorem approximation_data_indexed_norm_entropy_fiber.q_is (Φ : approximation_data_indexed_norm_entropy_fiber F I E) : shift_by_constant I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.q_subadditivity_with_shift c hs hs')
  have h := Φ.q_subadditivity_with_shift (-c) (preservation_of_under_beta hs fun i => s.β i + c) hs'
  have e : ((s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c).replace_coefficients_basis_system_property_preservation fun i => (s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c).β i + -c) = s := by
    simp [zeta_function_structure.replace_coefficients_basis_system_property_preservation]
  rw [e] at h
  linarith

theorem approximation_data_indexed_norm_entropy_fiber.q_satisfies_indexed_norm_entropy_fiber_3 (Φ : approximation_data_indexed_norm_entropy_fiber F I E) (Z : flat_structure_indexed_norm_entropy_fiber F) : f_bounded_by_J I E Φ.q (integrated_step_function Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.limit_tendsto hs) ((Z.link s I E hs).mono_left filter_le_2) ?_
  filter_upwards [filter_le_2 (filter_eventually_first_ge_two_and_second_ge_I (I := I))] with p hp
  exact monotone_in_phi hs hp.2 _ (Φ.le p)

variable (C : minimal_flat_with_liouville_property) {ℓ : ℕ} (hℓ : ℓ.Prime)

def def_indexed_norm_entropy_fiber_3 (E : Finset ℝ) (p : ℕ × ℕ) : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E) :=
  if h : 0 < Flat.eval_subst_valuation (test_vector E p.2 p.1) then C.bounded_lattice_hom_instance hℓ _ h else entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E p.2 p.1)

theorem flat_g_eq_computed (p : ℕ × ℕ) : (def_indexed_norm_entropy_fiber_3 C hℓ E p).G = Flat.eval_subst_valuation (test_vector E p.2 p.1) := by
  unfold def_indexed_norm_entropy_fiber_3; split_ifs
  · rfl
  · exact C.F.f_g_eq _

theorem flat_g_on_finset_indexed_norm_entropy_fiber (p : ℕ × ℕ) (S : Finset (bool_or_finset_sum E)) :
    (def_indexed_norm_entropy_fiber_3 C hℓ E p).g S = C.F.g fun v : S => test_vector E p.2 p.1 v := by
  unfold def_indexed_norm_entropy_fiber_3; split_ifs <;> rfl

theorem flat_val_le_transformed (p : ℕ × ℕ) {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (hT : Integral T)
    (h0 : T ≠ 0) : (def_indexed_norm_entropy_fiber_3 C hℓ E p).val T ≤ C.F.val (mk_valuation_data_entropy_decomposition_determinant T (test_vector E p.2 p.1)) := by
  unfold def_indexed_norm_entropy_fiber_3; split_ifs with h
  · exact sup_le_fval_of_integral hℓ (C.F.f_g_eq _).le h (chain_from_atTop_convergence C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem flat_computed_positive (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) : 0 < Flat.eval_subst_valuation (test_vector E j L) := by
  have h1 : F.g ![(0 : euclidean_plane), !₂[0, L]] ≤ F.g (test_vector E j L) := F.g_monotone_range <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2 : 0 < dist (0 : euclidean_plane) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.dist_eq_2 _ _ ▸ h2).trans_le (h1.trans_eq (F.f_g_eq _))

private theorem flat_val_explicit_formula (p : ℕ × ℕ) (hp : 0 < p.1) {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) : (def_indexed_norm_entropy_fiber_3 C hℓ E p).val T =
      cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ (Flat.eval_subst_valuation (test_vector E p.2 p.1)) T (test_vector E p.2 p.1) := by
  rw [def_indexed_norm_entropy_fiber_3, dite_eq_left (flat_computed_positive C.F p.2 (Nat.cast_pos.2 hp))]
  rfl

theorem flat_val_scalar_decrement (p : ℕ × ℕ) (hp : 0 < p.1) {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (def_indexed_norm_entropy_fiber_3 C hℓ E p).val ((ℓ : ℚ) • T) = (def_indexed_norm_entropy_fiber_3 C hℓ E p).val T - 1 := by
  have h := flat_computed_positive (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [flat_val_explicit_formula C hℓ p hp, flat_val_explicit_formula C hℓ p hp]
  exact sup_smul_l hℓ (C.F.f_g_eq _).le h (chain_from_atTop_convergence C hℓ _ le_rfl h) h0

private theorem prime_sum_log_inequality_indexed_norm_entropy_fiber (Z : flat_structure_indexed_norm_entropy_fiber C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (ψ : ℕ → ℕ × ℕ → valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = def_indexed_norm_entropy_fiber_3 C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in seq_elem, ∃ x : ℕ × (bool_or_finset_sum E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (good_configuration_coupling_entropy_bounds (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧ valid_coupling s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (entropy_like_expression_def (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E p.2 p.1)) s I p.2 p.1 -
          entropy_like_expression_def (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (entropy_like_sum s.v (normalize_coupling x.2.2 x.1) - row_marginal_entropy (normalize_coupling x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := prime_sum_inequality_bound C hs (1 - integrated_step_function Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [filter_eventually_first_ge_two_and_second_ge_I (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ ideal_restriction_norm_bound
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, flat_val_explicit_formula C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]

theorem flat_val_bounded (Z : flat_structure_indexed_norm_entropy_fiber C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure Nat_index_type ρ κ)
    (hs : s.is_basis_x (modular_action_structure I E)) : ∃ K : ℝ, ∀ᶠ p in seq_elem, |entropy_like_expression_def (def_indexed_norm_entropy_fiber_3 C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [vanishes_when_rho_empty]⟩
  obtain ⟨K, hK⟩ := prime_sum_log_inequality_indexed_norm_entropy_fiber C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => def_indexed_norm_entropy_fiber_3 C hℓ E)
    fun mirror_pair_fn h => by obtain rfl := mem_singleton.1 h; rfl
  have nonvanishing_log_representation : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B : ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i : ℝ)|) + 1) + |K|
  refine ⟨|integrated_step_function Z.F s| + 1 + |B / Real.log ℓ|, ?_⟩
  filter_upwards [hK, filter_eventually_first_ge_two_and_second_ge_I (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL, hj⟩ ideal_restriction_norm_bound bound_monotone_exponent
  have h1 := monotone_in_phi (ψ := entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E p.2 p.1)) hs hj p.1 (flat_val_le_transformed C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.normalized_coupling_is_stochastic ht.pos ht.ne).sum_squared_bound (Nat.cast_nonneg (Fintype.card ρ))
  have h3 : K / p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' nonvanishing_log_representation).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B / Real.log ℓ), abs_nonneg (B / Real.log ℓ), le_abs_self (integrated_step_function Z.F s),
      neg_abs_le (integrated_step_function Z.F s)]

def make_flat_instance (Z : flat_structure_indexed_norm_entropy_fiber C.F) (I : Finset Nat_index_type) (E : Finset ℝ) : approximation_data_indexed_norm_entropy_fiber C.F I E where
  Φ := def_indexed_norm_entropy_fiber_3 C hℓ E
  G_expand_sum p _ := flat_g_eq_computed C hℓ p
  E_g_eq_algebraMap := flat_g_on_finset_indexed_norm_entropy_fiber C hℓ
  le := flat_val_le_transformed C hℓ
  bdd := flat_val_bounded C hℓ Z

open Classical in
def prime_indexed_flat_family (Z : flat_structure_indexed_norm_entropy_fiber C.F) (I : Finset Nat_index_type) (E : Finset ℝ) (ℓ : ℕ) : functional_on_states_type Nat_index_type :=
  if h : ℓ.Prime then (make_flat_instance C h Z I E).q else fun _ => 0

theorem prime_flat_q_extraction (Z : flat_structure_indexed_norm_entropy_fiber C.F) : @prime_indexed_flat_family C Z I E ℓ = @approximation_data_indexed_norm_entropy_fiber.q _ _ _ (make_flat_instance C hℓ Z I E) := by
  funext ρ κ s
  simp only [prime_indexed_flat_family, hℓ, dite_true]

theorem prime_family_satisfies_condition (Z : flat_structure_indexed_norm_entropy_fiber C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    approximation_property_with_delta I E (integrated_step_function Z.F) P (prime_indexed_flat_family C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ : ℕ → ℕ × ℕ → valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E) := fun ℓ p =>
    if h : ℓ.Prime then def_indexed_norm_entropy_fiber_3 C h E p else entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E p.2 p.1)
  have hψ (ℓ : ℕ) (h : ℓ ∈ P) : ψ ℓ = def_indexed_norm_entropy_fiber_3 C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have left_kernel_of_one_minus_eps (β : κ → ℝ) := (Z.link _ I E (preservation_of_under_beta hs β)).mono_left filter_le_2
  have hlim : Tendsto (fun p : ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (entropy_like_expression_def (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E p.2 p.1)) s I p.2 p.1 - entropy_like_expression_def (ψ ℓ p) s I p.2 p.1)) ultrafilter_on_pairs
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ * (integrated_step_function Z.F s - prime_indexed_flat_family C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((left_kernel_of_one_minus_eps s.β).sub ?_).const_mul _
    rw [hψ ℓ h, prime_flat_q_extraction C (hP ℓ h)]
    exact (make_flat_instance C (hP ℓ h) Z I E).limit_tendsto hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : integrated_step_function Z.F (s.replace_coefficients_basis_system_property_preservation β) = 0 :=
      tendsto_nhds_unique (left_kernel_of_one_minus_eps β) (by simp only [vanishes_when_rho_empty, tendsto_const_nhds])
    have hs0 : integrated_step_function Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [vanishes_when_rho_empty])]
    simpa [entropy_like_sum] using hε.le
  obtain ⟨K, hK⟩ := prime_sum_log_inequality_indexed_norm_entropy_fiber C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono filter_le_2).choice
  obtain ⟨w, hw, h_approx_cond_2, height_bound_4⟩ := prime_decomposition_existence C.F hs (fun p => entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (integrated_step_function Z.F) left_kernel_of_one_minus_eps (hx.mono fun _ h => h.1)
  refine ⟨_, w, h_approx_cond_2, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (height_bound_4.add (constant_over_first_tendsto_zero K)) (hx.mono fun _ h => h.2)
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
