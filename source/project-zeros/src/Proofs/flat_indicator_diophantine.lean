module

public import Proofs.explicit_formula_smooth_sum
public import Proofs.galois_triple_sum
public import Proofs.galois_orbit_energy_bound
public import Proofs.weighted_sum_log_bound

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def indicator_def (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def galois_indicator_family (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : bounded_measurable_function L := fun τ => indicator_def a₀ (f τ)

namespace main_structure_spectral_character_approximation

variable (E : main_structure_spectral_character_approximation L)

def flat (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : quotient_valid_sections L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j)⌋₊


section Block

variable {E} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

structure flat_structure_diophantine_approximation_main_10 (E : main_structure_spectral_character_approximation L) (a₀ : ℝ) (S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ) (n J : ℕ) : Prop where
  a_pos_2 : 0 < a₀
  nonneg : ∀ k τ u, 0 ≤ S k τ u
  nat : ∀ k τ u, ∃ m : ℕ, S k τ u = m
  sum_le : ∀ τ u, ∑ k, S k τ u ≤ n
  disjoint_spans_preserved : ∀ k k' τ u, k ≠ k' → S k τ u = 0 ∨ S k' τ u = 0
  shift_join : ∀ k, ∃ u₀ : ℝ, ∀ τ u, S k τ u ≠ 0 → u₀ ≤ u ∧ u ≤ u₀ + Real.log 2
  supp : ∀ k τ u, S k τ u ≠ 0 → E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁)
  common_energy_set_of_element : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
    ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u'

theorem flat_le_value {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.union_of_sets_for_block j) : (E.flat a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) :=
  log_integral_indicator_bounds.block_sum_bounded_by_f_value hf τ hμ

theorem flat_eq_constant_value {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (logHeight_nat_bound : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.union_of_sets_for_block j)
    (hc : ∀ μ' ∈ E.union_of_sets_for_block j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (E.flat a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) :=
  log_integral_indicator_bounds.block_sum_eq_f_value logHeight_nat_bound hμ hc

theorem flat_bounded_by_n (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ (S k) τ j ≤ n := by
  have h1 := flat_le_value (a₀ := a₀) (h.nonneg k) τ (log_integral_indicator_bounds.scaled_exp_in_set E j)
  have h2 : S k τ (Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one))) ≤ n :=
    le_trans (Finset.single_le_sum (f := fun k => S k τ (Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one))))
      (fun k _ => h.nonneg k τ _) (Finset.mem_univ k)) (h.sum_le τ _)
  exact_mod_cast h1.trans h2

theorem flat_nonzero_implies_S_nonzero (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) {k : κ} {σ : L ≃ₐ[ℚ] L} {i : ℕ}
    (kernel_nonzero_2 : E.flat a₀ (S k) σ i ≠ 0) :
    S k σ (Real.log a₀ - Real.log E.g.β - i * E.N₁ * E.g.η - E.eta_times_n1_minus_one) ≠ 0 := by
  have h1 := flat_le_value (a₀ := a₀) (h.nonneg k) σ (log_integral_indicator_bounds.scaled_exp_in_set E i)
  rw [log_integral_indicator_bounds.log_ratio_expansion_log_integral_indicator_bounds_2 E h.a_pos_2] at h1
  have h2 : (1 : ℝ) ≤ E.flat a₀ (S k) σ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 kernel_nonzero_2
  intro h0
  rw [h0] at h1
  linarith

theorem flat_index_ordering (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) (k : κ) {σ σ' : L ≃ₐ[ℚ] L} {i i' : ℕ}
    (hx : E.flat a₀ (S k) σ i ≠ 0) (hx' : E.flat a₀ (S k) σ' i' ≠ 0) (hii : i' + E.m₁ ≤ i) : False := by
  obtain ⟨u₀, h_u0_le_u⟩ := h.shift_join k
  have A := h_u0_le_u σ _ (flat_nonzero_implies_S_nonzero h hx)
  have B := h_u0_le_u σ' _ (flat_nonzero_implies_S_nonzero h hx')
  have lam_pow_bound : (5 : ℝ) ≤ E.P := by exact_mod_cast E.lower_bound_on_M
  have hP : Real.log 2 < Real.log E.P := Real.log_lt_log (by norm_num) (by linarith)
  have h_shifted_arg_fin : ((E.N₁ : ℝ) * E.m₁ * E.g.η) = Real.log E.P := E.eta_decay_rate
  have hii' : ((i' : ℝ) + E.m₁) ≤ i := by exact_mod_cast hii
  have hN : (0 : ℝ) ≤ E.N₁ * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.h_eta_pos_4.le
  have : ((i' : ℝ) + E.m₁) * (E.N₁ * E.g.η) ≤ i * (E.N₁ * E.g.η) := mul_le_mul_of_nonneg_right hii' hN
  nlinarith

theorem flat_injectivity (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) (k : κ) {x x' : (L ≃ₐ[ℚ] L) × ℕ} (hx : E.flat a₀ (S k) x.1 x.2 ≠ 0)
    (hx' : E.flat a₀ (S k) x'.1 x'.2 ≠ 0) (ht : E.galois_action_shift x = E.galois_action_shift x') : x = x' := by
  obtain ⟨τ, j⟩ := x
  obtain ⟨τ', j'⟩ := x'
  simp only [galois_action_shift, Prod.mk.injEq] at ht
  obtain ⟨h1, h2⟩ := ht
  generalize hq : (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁ = q at h1 h2
  generalize hq' : (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ = q' at h1 h2
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    exact flat_index_ordering h k hx hx' (by omega)
  · subst heq
    have hj : j = j' := by omega
    subst hj
    rw [mul_left_cancel h1]
  · exfalso
    have := Nat.mul_le_mul_right E.m₁ (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at this
    exact flat_index_ordering h k hx' hx (by omega)

open Classical in
theorem flat_sum_bound (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k, S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (t : (L ≃ₐ[ℚ] L) × ℕ) :
    ∑ k, ∑ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = t),
      (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤ M := by
  set F := (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = t) with hF
  set u := Real.log a₀ - Real.log E.g.β - t.2 * E.N₁ * E.g.η - E.eta_times_n1_minus_one with hu
  let q : (L ≃ₐ[ℚ] L) × ℕ → ℕ := fun x => (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁
  have key : ∀ x ∈ F, x.1 = E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ q x * t.1 ∧ x.2 + q x * E.m₁ = t.2 := by
    intro x hx
    have ht := (Finset.mem_filter.1 hx).2
    simp only [galois_action_shift, Prod.ext_iff] at ht
    refine ⟨?_, ht.2⟩
    rw [← ht.1, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have h_shifted_arg_fin : Real.log E.P = (E.N₁ : ℝ) * E.m₁ * E.g.η := E.eta_decay_rate.symm
  have hb : ∀ k, ∀ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ) ≤
      S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ q x * t.1) (u + q x * Real.log E.P) := by
    intro k x hx
    obtain ⟨h1, h2⟩ := key x hx
    have hm := flat_le_value (a₀ := a₀) (h.nonneg k) x.1 (log_integral_indicator_bounds.scaled_exp_in_set E x.2)
    rw [log_integral_indicator_bounds.log_ratio_expansion_log_integral_indicator_bounds_2 E h.a_pos_2] at hm
    convert hm using 2
    · exact h1.symm
    · rw [hu, h_shifted_arg_fin, ← h2]; push_cast; ring
  have inj : ∀ x ∈ F, ∀ y ∈ F, q x = q y → x = y := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := key x hx
    obtain ⟨hy1, hy2⟩ := key y hy
    refine Prod.ext ?_ ?_
    · rw [hx1, hy1, hxy]
    · rw [hxy] at hx2; omega
  have sub : F.image q ⊆ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1) := by
    intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _) |>.trans
      (Nat.sub_le _ _)))
  calc ∑ k, ∑ x ∈ F, (E.flat a₀ (S k) x.1 x.2 : ℝ)
      ≤ ∑ k, ∑ x ∈ F, S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ q x * t.1) (u + q x * Real.log E.P) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x hx => hb k x hx
    _ = ∑ x ∈ F, ∑ k, S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ q x * t.1) (u + q x * Real.log E.P) := Finset.sum_comm
    _ = ∑ i ∈ F.image q, ∑ k, S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * t.1) (u + i * Real.log E.P) :=
        (Finset.sum_image (f := fun i : ℕ => ∑ k, S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * t.1) (u + i * Real.log E.P)) inj).symm
    _ ≤ ∑ i ∈ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k, S k (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * t.1) (u + i * Real.log E.P) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => Finset.sum_nonneg fun k _ => h.nonneg _ _ _
    _ ≤ M := hM t.1 u

theorem flat_weighted_sum_bound (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) (m : ℕ) :
    ∑ k, energy_form m (galois_indicator_family a₀ (S k)) (E.mk_word (E.flat a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.alg_closure_zmod_p_unitary_approximation_setup * E.g.η + J * (E.eta_times_n1_minus_one + 2 * E.g.η)) :=
  log_integral_indicator_bounds.bound_by_measure E h.a_pos_2 h.nonneg h.nat h.sum_le h.supp h.common_energy_set_of_element m

theorem flat_lower_bound_diophantine_approximation_main_10 (h : flat_structure_diophantine_approximation_main_10 E a₀ S n J) (Z U : ℝ) :
    a₀ * prime_power_integral_sum E.P E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms Z U (∑ k, S k) -
        8 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 2 * E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) / E.P *
          ((J + 1) * E.eta_times_n1_minus_one + 1 / ((E.N₁ : ℝ) - 1)) ≤
      E.galois_averaged_triple_sum (fun τ j => ∑ k, E.flat a₀ (S k) τ j) := by
  classical
  choose s hs quadratic_form_bound_by_rank using h.common_energy_set_of_element
  have h_sum_elim_eq : (∑ k, S k) = fun τ u => ∑ k, S k τ u := by
    funext τ u
    simp only [Finset.sum_apply]
  rw [h_sum_elim_eq]
  refine log_integral_indicator_bounds.bound_under_scaling E h.a_pos_2 (s := s) (fun σ u => Finset.sum_nonneg fun k _ => h.nonneg k σ u)
    (fun σ u => h.sum_le σ u) ?_ hs ?_ ?_ Z U
  · intro σ u kernel_nonzero_2
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero_2
    exact h.supp k σ u hk
  · intro σ u u' boolean_component_weight
    exact Finset.sum_congr rfl fun k _ => quadratic_form_bound_by_rank σ k u u' boolean_component_weight
  · intro σ j _ boolean_component_weight μ hμ
    have hconst : ∀ k, ∀ μ' ∈ E.union_of_sets_for_block j, S k σ (Real.log (a₀ / μ')) = S k σ (Real.log (a₀ / μ)) :=
      fun k => log_integral_indicator_bounds.f_constant_on_log_interval E h.a_pos_2 (quadratic_form_bound_by_rank σ k) boolean_component_weight hμ
    show ∑ k, S k σ (Real.log (a₀ / μ)) = ((∑ k, E.flat a₀ (S k) σ j : ℕ) : ℝ)
    push_cast
    exact Finset.sum_congr rfl fun k _ => (flat_eq_constant_value (h.nat k) hμ (hconst k)).symm

end Block

end main_structure_spectral_character_approximation

end spectral_character_approximation
