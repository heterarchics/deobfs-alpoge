import Proofs.cocycle_artin_hasse
import Proofs.langlands_walk_bounds
import Proofs.permutation_cycle_structure
import Proofs.group_action_permutation_cocycle

open Equiv Equiv.Perm Function Finset bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.stabilizer_of_fixed_point.group_action_permutation_and_cocycle_identities

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms



section Core
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma empty_set_is_one {col : Fin (d + 2) → ℕ} :
    involution_of_finset ({j | col j < 0} : Finset (Fin (d + 2))) = 1 := by
  have h : ({j | col j < 0} : Finset (Fin (d + 2))) = ∅ := by
    ext j
    simp
  rw [h, empty_eq_one_group_action_permutation_and_cocycle_identities]

omit [Fintype V] in
private lemma col_level_reduction {ε : Fin (d + 2) → Sym2 V} {col : Fin (d + 2) → ℕ} {v : V}
    (hno : ∀ n t : ℕ, ¬twisted_all_steps_in_complement ε univ v (involution_of_finset univ ^ n * involution_of_finset ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (n t : ℕ) : ∃ m : ℤ, minimal_poly_product ε v (involution_of_finset univ ^ n * involution_of_finset ({j | col j < t} : Finset (Fin (d + 2)))) =
      minimal_poly_product ε v (involution_of_finset univ ^ m) := by
  rcases t with _ | s
  · refine ⟨n, ?_⟩
    rw [empty_set_is_one, mul_one, zpow_natCast]
  · have h := hno n s
    unfold twisted_all_steps_in_complement at h
    push Not at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    convert hm using 4
    ext j
    simp only [mem_filter, mem_univ, true_and]
    omega

private lemma level_t_reduction (hW : cocycle_action_axioms) {ε : Fin (d + 2) → Sym2 V} (hr : is_transitive_swap_config ε) {col : Fin (d + 2) → ℕ}
    (hcol : Monotone col) {v : V}
    (hno : ∀ n t : ℕ, ¬twisted_all_steps_in_complement ε univ v (involution_of_finset univ ^ n * involution_of_finset ({j | col j ≤ t} : Finset (Fin (d + 2)))))
    (w : V) (t : ℕ) : ∃ m : ℤ, minimal_poly_product ε w (involution_of_finset ({j | col j = t} : Finset (Fin (d + 2)))) =
      minimal_poly_product ε w (involution_of_finset univ ^ m) := by
  obtain ⟨n, hn⟩ := hr.2 v (transport_vertex ε w (involution_of_finset ({j | col j < t} : Finset (Fin (d + 2))))⁻¹)
  obtain ⟨m₀, h₀⟩ := col_level_reduction hno n t
  obtain ⟨m₁, h₁⟩ := col_level_reduction hno n (t + 1)
  have hw : transport_vertex ε v (involution_of_finset univ ^ n * involution_of_finset ({j | col j < t} : Finset (Fin (d + 2)))) = w := by
    rw [mul_composition_group_action_permutation_and_cocycle_identities hW, hn, ← mul_composition_group_action_permutation_and_cocycle_identities hW, inv_mul_cancel, action_identity_fixes_group_action_permutation_and_cocycle_identities hW]
  have hw₀ : transport_vertex ε v (involution_of_finset univ ^ m₀) = w := by
    rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, ← h₀, cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, hw]
  refine ⟨m₁ - m₀, ?_⟩
  have e1 := h₁
  rw [succ_split hcol, ← mul_assoc, action_composition_law_group_action_permutation_and_cocycle_identities hW, h₀, hw] at e1
  have e2 : minimal_poly_product ε v (involution_of_finset univ ^ m₁) =
      minimal_poly_product ε v (involution_of_finset univ ^ m₀) * minimal_poly_product ε w (involution_of_finset univ ^ (m₁ - m₀)) := by
    rw [← hw₀, ← action_composition_law_group_action_permutation_and_cocycle_identities hW, ← zpow_add]
    congr 2
    omega
  rw [e2] at e1
  exact mul_left_cancel e1

private lemma sum_M_equals_card_V (hW : cocycle_action_axioms) (hC : chain_of_boxes) {ε : Fin (d + 2) → Sym2 V} (hr : is_transitive_swap_config ε)
    {v : V} (frame_derivative_formula : ¬ring_like_structure_on_relation ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ} (hT : ∀ j, col j < T)
    (M : V → ℕ → ℤ)
    (hM : ∀ w t, minimal_poly_product ε w (involution_of_finset ({j | col j = t} : Finset (Fin (d + 2)))) = minimal_poly_product ε w (involution_of_finset univ ^ M w t)) :
    ∑ t ∈ range T, ∑ u, M u t = Fintype.card V := by
  have hinj : ∀ w, Function.Injective fun m : ℤ => minimal_poly_product ε w (involution_of_finset univ ^ m) :=
    fun w => ((hC d V ε univ w).1 (no_universal_edge_cover hW hr frame_derivative_formula w)).1
  have h_telescope_result : ∀ w t, minimal_poly_product ε w (involution_of_finset ({j | col j < t} : Finset (Fin (d + 2)))) =
      minimal_poly_product ε w (involution_of_finset univ ^ ∑ s ∈ range t, M (transport_vertex ε w (involution_of_finset ({j | col j < s} : Finset (Fin (d + 2))))) s) := by
    intro w t
    induction t with
    | zero => rw [empty_set_is_one, range_zero, sum_empty, zpow_zero]
    | succ t ih =>
      have hd : transport_vertex ε w (involution_of_finset univ ^ ∑ s ∈ range t,
          M (transport_vertex ε w (involution_of_finset ({j | col j < s} : Finset (Fin (d + 2))))) s) =
          transport_vertex ε w (involution_of_finset ({j | col j < t} : Finset (Fin (d + 2)))) := by
        rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, ← ih, cocycle_idempotent_group_action_permutation_and_cocycle_identities hW]
      rw [succ_split hcol, action_composition_law_group_action_permutation_and_cocycle_identities hW, ih, hM, sum_range_succ, zpow_add,
        action_composition_law_group_action_permutation_and_cocycle_identities hW _ w (involution_of_finset univ ^ _), hd]
  have h1 : ∀ w, ∑ s ∈ range T, M (transport_vertex ε w (involution_of_finset ({j | col j < s} : Finset (Fin (d + 2))))) s = 1 := by
    intro w
    apply hinj w
    simp only
    rw [← h_telescope_result, full_when_bounded hT, zpow_one]
  calc ∑ t ∈ range T, ∑ u, M u t
      = ∑ t ∈ range T, ∑ w, M (transport_vertex ε w (involution_of_finset ({j | col j < t} : Finset (Fin (d + 2))))) t := by
        refine sum_congr rfl fun t _ => ?_
        exact (Equiv.sum_comp (perm_from_group_action hW ε (involution_of_finset ({j | col j < t} : Finset (Fin (d + 2)))))
          (fun u => M u t)).symm
    _ = ∑ w, ∑ t ∈ range T, M (transport_vertex ε w (involution_of_finset ({j | col j < t} : Finset (Fin (d + 2))))) t := sum_comm
    _ = ∑ _w : V, (1 : ℤ) := sum_congr rfl fun w _ => h1 w
    _ = Fintype.card V := by simp

private lemma power_expansion (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, minimal_poly_product ε w (involution_of_finset S) = minimal_poly_product ε w (involution_of_finset univ ^ M w)) (w : V) (n : ℕ) :
    minimal_poly_product ε w (involution_of_finset S ^ n) = minimal_poly_product ε w (involution_of_finset univ ^
      ∑ j ∈ range n, M ((perm_from_group_action hW ε (involution_of_finset S))^[j] w)) := by
  induction n with
  | zero => simp [cocycle_identity_is_one_group_action_permutation_and_cocycle_identities hW]
  | succ n ih =>
    have hx : transport_vertex ε w (involution_of_finset univ ^ ∑ j ∈ range n, M ((perm_from_group_action hW ε (involution_of_finset S))^[j] w)) =
        (perm_from_group_action hW ε (involution_of_finset S))^[n] w := by
      rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW ε w (involution_of_finset univ ^ _), ← ih, cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, perm_iterate_n_eval hW]
    rw [pow_succ, action_composition_law_group_action_permutation_and_cocycle_identities hW, ih, ← perm_iterate_n_eval hW ε (involution_of_finset S) n w, hM, Finset.sum_range_succ,
      zpow_add, action_composition_law_group_action_permutation_and_cocycle_identities hW, hx]

private lemma minimal_period_expansion (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, minimal_poly_product ε w (involution_of_finset S) = minimal_poly_product ε w (involution_of_finset univ ^ M w)) (w : V) :
    minimal_poly_product ε w (involution_of_finset S ^ minimalPeriod (perm_from_group_action hW ε (involution_of_finset S)) w) = minimal_poly_product ε w (involution_of_finset univ ^
      ∑ j ∈ range (minimalPeriod (perm_from_group_action hW ε (involution_of_finset S)) w), M ((perm_from_group_action hW ε (involution_of_finset S))^[j] w)) :=
  power_expansion hW ε S M hM w _

omit [DecidableEq V] in
private lemma minimal_period_positive_group_cocycle_and_valuation_axioms (τ : Perm V) (v : V) : 0 < minimalPeriod τ v := by
  have h : IsPeriodicPt τ (orderOf τ) v := by
    show τ^[orderOf τ] v = v
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  exact h.minimalPeriod_pos (orderOf_pos τ)

private lemma minimal_period_fixes_vertex (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (w : V) : transport_vertex ε w (involution_of_finset S ^ minimalPeriod (perm_from_group_action hW ε (involution_of_finset S)) w) = w := by
  rw [← perm_iterate_n_eval hW]
  exact isPeriodicPt_minimalPeriod _ w

private lemma orbit_sum_zero_iff_fixed (hW : cocycle_action_axioms) (hC : chain_of_boxes) {ε : Fin (d + 2) → Sym2 V} (hr : is_transitive_swap_config ε)
    {v : V} (frame_derivative_formula : ¬ring_like_structure_on_relation ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, minimal_poly_product ε w (involution_of_finset S) = minimal_poly_product ε w (involution_of_finset univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (perm_from_group_action hW ε (involution_of_finset S)) w), M ((perm_from_group_action hW ε (involution_of_finset S))^[j] w) = 0 ↔
      ring_like_structure_on_relation ε S w := by
  set ℓ := minimalPeriod (perm_from_group_action hW ε (involution_of_finset S)) w
  set s := ∑ j ∈ range ℓ, M ((perm_from_group_action hW ε (involution_of_finset S))^[j] w)
  have hℓ : 0 < ℓ := minimal_period_positive_group_cocycle_and_valuation_axioms _ w
  have h_frobenius_prop := minimal_period_fixes_vertex hW ε S w
  have hγ : minimal_poly_product ε w (involution_of_finset S ^ ℓ) = minimal_poly_product ε w (involution_of_finset univ ^ s) := minimal_period_expansion hW ε S M hM w
  have hds : transport_vertex ε w (involution_of_finset univ ^ s) = w := by
    rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW ε w (involution_of_finset univ ^ s), ← hγ, cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, h_frobenius_prop]
  have hinj := ((hC d V ε univ w).1 (no_universal_edge_cover hW hr frame_derivative_formula w)).1
  constructor
  · intro h0
    refine ⟨ℓ, hℓ, ?_⟩
    rw [hγ, h0, zpow_zero, cocycle_identity_is_one_group_action_permutation_and_cocycle_identities hW]
  · rintro ⟨n, hn, h1⟩
    have hdn : transport_vertex ε w (involution_of_finset S ^ n) = w := by rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, h1, action_identity_fixes_group_action_permutation_and_cocycle_identities hW]
    have e1 : minimal_poly_product ε w (involution_of_finset S ^ (ℓ * n)) = (minimal_poly_product ε w (involution_of_finset univ ^ s)) ^ n := by
      rw [pow_mul, cocycle_pow_of_fixed_point hW ε _ w h_frobenius_prop, hγ]
    have e2 : minimal_poly_product ε w (involution_of_finset S ^ (ℓ * n)) = 1 := by
      rw [mul_comm, pow_mul, cocycle_pow_of_fixed_point hW ε _ w hdn, h1, one_pow]
    have eval_one_neg_three_sum_twelve : (minimal_poly_product ε w (involution_of_finset univ ^ s)) ^ n = minimal_poly_product ε w (involution_of_finset univ ^ (s * (n : ℤ))) := by
      rw [← cocycle_pow_of_fixed_point hW ε _ w hds, zpow_mul, zpow_natCast]
    have h3 : minimal_poly_product ε w (involution_of_finset univ ^ (s * (n : ℤ))) = minimal_poly_product ε w (involution_of_finset univ ^ (0 : ℤ)) := by
      rw [← eval_one_neg_three_sum_twelve, ← e1, e2, zpow_zero, cocycle_identity_is_one_group_action_permutation_and_cocycle_identities hW]
    rcases mul_eq_zero.1 (hinj h3) with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hn.ne')

private lemma orbit_sum_zero_or_large (hB : tower_solution) (hW : cocycle_action_axioms) (hC : chain_of_boxes) {ε : Fin (d + 2) → Sym2 V}
    (hr : is_transitive_swap_config ε) {v : V} (frame_derivative_formula : ¬ring_like_structure_on_relation ε univ v) (S : Finset (Fin (d + 2)))
    (M : V → ℤ) (hM : ∀ w, minimal_poly_product ε w (involution_of_finset S) = minimal_poly_product ε w (involution_of_finset univ ^ M w)) (w : V) :
    ∑ j ∈ range (minimalPeriod (perm_from_group_action hW ε (involution_of_finset S)) w), M ((perm_from_group_action hW ε (involution_of_finset S))^[j] w) = 0 ∨
      (Fintype.card V : ℤ) ≤ ∑ j ∈ range (minimalPeriod (perm_from_group_action hW ε (involution_of_finset S)) w),
        M ((perm_from_group_action hW ε (involution_of_finset S))^[j] w) := by
  have hiff := orbit_sum_zero_iff_fixed hW hC hr frame_derivative_formula S M hM w
  set ℓ := minimalPeriod (perm_from_group_action hW ε (involution_of_finset S)) w
  set s := ∑ j ∈ range ℓ, M ((perm_from_group_action hW ε (involution_of_finset S))^[j] w)
  have hℓ : 0 < ℓ := minimal_period_positive_group_cocycle_and_valuation_axioms _ w
  have h_frobenius_prop := minimal_period_fixes_vertex hW ε S w
  have hγ : minimal_poly_product ε w (involution_of_finset S ^ ℓ) = minimal_poly_product ε w (involution_of_finset univ ^ s) := minimal_period_expansion hW ε S M hM w
  have hds : transport_vertex ε w (involution_of_finset univ ^ s) = w := by
    rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW ε w (involution_of_finset univ ^ s), ← hγ, cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, h_frobenius_prop]
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exfalso
    have hnS : ¬ring_like_structure_on_relation ε S w := fun h => hs.ne (hiff.2 h)
    set γ := minimal_poly_product ε w (involution_of_finset univ ^ s) with h_gcd_def
    have hS2 := ((hC d V ε S w).1 hnS).2 (ℓ : ℤ) ((2 * ℓ : ℕ) : ℤ) (by push_cast; omega)
      (Or.inl (by exact_mod_cast hℓ))
    have a1 : minimal_poly_product ε w (involution_of_finset S ^ (ℓ : ℤ)) = γ := by rw [zpow_natCast, hγ]
    have a2 : minimal_poly_product ε w (involution_of_finset S ^ ((2 * ℓ : ℕ) : ℤ)) = γ ^ 2 := by
      rw [zpow_natCast, mul_comm, pow_mul, cocycle_pow_of_fixed_point hW ε _ w h_frobenius_prop, hγ]
    have hU := ((hC d V ε univ w).1 (no_universal_edge_cover hW hr frame_derivative_formula w)).2 (2 * s) s (by omega) (Or.inr hs)
    have exponential_size_bound : minimal_poly_product ε w (involution_of_finset univ ^ (2 * s)) = γ ^ 2 := by
      have : (involution_of_finset univ ^ (2 * s) : Order.involution_group (d + 2)) = (involution_of_finset univ ^ s) ^ 2 := by
        rw [pow_two, ← zpow_add, two_mul]
      rw [this, cocycle_pow_of_fixed_point hW ε _ w hds]
    rw [a1, a2] at hS2
    rw [exponential_size_bound, ← h_gcd_def] at hU
    unfold group_weight_difference at hS2 hU
    have choice_I2_lower_bound : γ⁻¹ * γ ^ 2 = γ := by group
    have choice_alpha_exponential_bound : (γ ^ 2)⁻¹ * γ = γ⁻¹ := by group
    rw [choice_I2_lower_bound] at hS2
    rw [choice_alpha_exponential_bound, (hB (d + 2)).2.2.1] at hU
    omega
  · exact Or.inl hs
  · right
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s = k := ⟨s.toNat, (Int.toNat_of_nonneg hs.le).symm⟩
    rw [hk, zpow_natCast] at hds
    rw [hk]
    exact_mod_cast card_bound_from_fixed_point hW hr w k (by omega) hds

omit [DecidableEq V] in
private lemma same_cycle_iff_orbit_reach (τ : Perm V) (v w : V) :
    SameCycle τ v w ↔ ∃ j < minimalPeriod τ v, τ^[j] v = w := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % minimalPeriod τ v, Nat.mod_lt _ (minimal_period_positive_group_cocycle_and_valuation_axioms τ v), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hn]
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

open scoped Classical in
private lemma sum_decomposition_by_cycles (τ : Perm V) (f : V → ℤ) :
    ∑ v, f v = ∑ q : Quotient (SameCycle.setoid τ), ∑ j ∈ range (minimalPeriod τ q.out), f (τ^[j] q.out) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ))) f]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h_set_eq_singleton : Finset.univ.filter (fun v => (⟦v⟧ : Quotient (SameCycle.setoid τ)) = q) =
      (Finset.range (minimalPeriod τ q.out)).image (τ^[·] q.out) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [← (same_cycle_iff_orbit_reach τ q.out v)]
    conv_lhs => rw [← Quotient.out_eq q]
    rw [Quotient.eq]
    exact ⟨fun frame_derivative_formula => frame_derivative_formula.symm, fun frame_derivative_formula => frame_derivative_formula.symm⟩
  rw [h_set_eq_singleton, Finset.sum_image fun a ha b hb e => iterate_injOn_Iio_minimalPeriod (by simpa using ha)
    (by simpa using hb) e]

private lemma existence_of_special_color_period (hB : tower_solution) (hW : cocycle_action_axioms) (hC : chain_of_boxes) {ε : Fin (d + 2) → Sym2 V}
    (hr : is_transitive_swap_config ε) {v : V} (frame_derivative_formula : ¬ring_like_structure_on_relation ε univ v) {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {T : ℕ}
    (hT : ∀ j, col j < T) (M : V → ℕ → ℤ)
    (hM : ∀ w t, minimal_poly_product ε w (involution_of_finset ({j | col j = t} : Finset (Fin (d + 2)))) = minimal_poly_product ε w (involution_of_finset univ ^ M w t)) :
    ∃ t₀ < T, ∃ u₀, ∑ j ∈ range (minimalPeriod (perm_from_group_action hW ε (involution_of_finset ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀),
        M ((perm_from_group_action hW ε (involution_of_finset ({j | col j = t₀} : Finset (Fin (d + 2)))))^[j] u₀) t₀ = Fintype.card V ∧
      ∀ t < T, ∀ w, ¬ring_like_structure_on_relation ε ({j | col j = t} : Finset (Fin (d + 2))) w →
        t = t₀ ∧ SameCycle (perm_from_group_action hW ε (involution_of_finset ({j | col j = t₀} : Finset (Fin (d + 2))))) u₀ w := by
  classical
  set τ : ℕ → Perm V := fun t => perm_from_group_action hW ε (involution_of_finset ({j | col j = t} : Finset (Fin (d + 2)))) with hτ
  set log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds : ℕ → V → ℤ := fun t w => ∑ j ∈ range (minimalPeriod (τ t) w), M ((τ t)^[j] w) t with hCS
  have hnn : ∀ t w, 0 ≤ log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds t w := fun t w => by
    rcases orbit_sum_zero_or_large hB hW hC hr frame_derivative_formula _ (M · t) (hM · t) w with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have independent_on_Z : ∀ t w, log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds t w ≠ 0 → (Fintype.card V : ℤ) ≤ log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds t w := fun t w h0 =>
    (orbit_sum_zero_or_large hB hW hC hr frame_derivative_formula _ (M · t) (hM · t) w).resolve_left h0
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ t w, log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds t w = 0 ↔ ring_like_structure_on_relation ε ({j | col j = t} : Finset (Fin (d + 2))) w := fun t w =>
    orbit_sum_zero_iff_fixed hW hC hr frame_derivative_formula _ (M · t) (hM · t) w
  have hsum := sum_M_equals_card_V hW hC hr frame_derivative_formula hcol hT M hM
  have hcyc : ∀ t, ∑ u, M u t = ∑ q : Quotient (SameCycle.setoid (τ t)), log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds t q.out := fun t =>
    sum_decomposition_by_cycles (τ t) (M · t)
  simp only [hcyc] at hsum
  have hcard : (0 : ℤ) < Fintype.card V := by
    have : Nonempty V := ⟨v⟩
    exact_mod_cast Fintype.card_pos
  obtain ⟨t₀, ht₀, q₀, hq₀⟩ : ∃ t₀ ∈ range T, ∃ q₀ : Quotient (SameCycle.setoid (τ t₀)), log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds t₀ q₀.out ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun q _ => h t ht q] at hsum
    omega
  have hF : ∀ t, 0 ≤ ∑ q : Quotient (SameCycle.setoid (τ t)), log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds t q.out := fun t =>
    Finset.sum_nonneg fun q _ => hnn t q.out
  rw [← Finset.add_sum_erase _ _ ht₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)] at hsum
  have sum_nonneg_7 := Finset.sum_nonneg fun t (_ : t ∈ (range T).erase t₀) => hF t
  have h_sum_nonneg_4 := Finset.sum_nonneg fun q (_ : q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀) =>
    hnn t₀ q.out
  have indep_on_z := independent_on_Z t₀ q₀.out hq₀
  have hr1 : ∑ t ∈ (range T).erase t₀, ∑ q : Quotient (SameCycle.setoid (τ t)), log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds t q.out = 0 := by linarith
  have norm_inv_two_real_le_one : ∑ q ∈ (Finset.univ : Finset (Quotient (SameCycle.setoid (τ t₀)))).erase q₀, log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds t₀ q.out = 0 := by
    linarith
  have hout : ∀ t (w : V), ring_like_structure_on_relation ε ({j | col j = t} : Finset (Fin (d + 2)))
      (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out → ring_like_structure_on_relation ε ({j | col j = t} : Finset (Fin (d + 2))) w := by
    intro t w h
    have hs : SameCycle (τ t) (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out w := Quotient.mk_out (s := SameCycle.setoid (τ t)) w
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk, ← Equiv.Perm.iterate_eq_pow]
    clear hk hs
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact preserved_under_op hW ε _ _ ih
  refine ⟨t₀, Finset.mem_range.1 ht₀, q₀.out, by linarith, fun t ht w hw => ?_⟩
  have kernel_nonzero : log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds t (⟦w⟧ : Quotient (SameCycle.setoid (τ t))).out ≠ 0 := fun h0 => hw (hout t w ((house_zero_eq_zero_house_function_and_theta_polynomials t _).1 h0))
  have h_norm_sq_nonneg : t = t₀ := by
    by_contra h_norm_sq_nonneg
    have hmem : t ∈ (range T).erase t₀ := Finset.mem_erase.2 ⟨h_norm_sq_nonneg, Finset.mem_range.2 ht⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hF t).1 hr1 t hmem
    exact kernel_nonzero ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 h1 _ (Finset.mem_univ _))
  subst h_norm_sq_nonneg
  refine ⟨rfl, ?_⟩
  have hq : (⟦w⟧ : Quotient (SameCycle.setoid (τ t))) = q₀ := by
    by_contra hq
    exact kernel_nonzero ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn t q.out).1 norm_inv_two_real_le_one _
      (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩))
  rw [← hq]
  exact Quotient.mk_out (s := SameCycle.setoid (τ t)) w

omit [DecidableEq V] in
private lemma orbit_sum_shift_invariance (τ : Perm V) (f : V → ℤ) (w : V) (m : ℕ) :
    ∑ j ∈ range (minimalPeriod τ (τ^[m] w)), f (τ^[j] (τ^[m] w)) =
      ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, Function.iterate_succ_apply']
    generalize τ^[m] w = x
    have hx : x ∈ periodicPts τ := mk_mem_periodicPts (minimal_period_positive_group_cocycle_and_valuation_axioms τ x) (isPeriodicPt_minimalPeriod τ x)
    rw [minimalPeriod_apply hx]
    obtain ⟨k, hk⟩ : ∃ k, minimalPeriod τ x = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (minimal_period_positive_group_cocycle_and_valuation_axioms τ x).ne'
    have h2 : τ^[k + 1] x = x := by rw [← hk]; exact isPeriodicPt_minimalPeriod τ x
    rw [hk]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    have h1 : ∀ j, τ^[j] (τ x) = τ^[j + 1] x := fun j => (Function.iterate_succ_apply τ j x).symm
    simp only [h1, h2, Function.iterate_zero_apply]

private lemma cardinality_plus_defect_equals_dim_plus_three (hN : rigidity_property) (hB : tower_solution) (hW : cocycle_action_axioms) (hBC : length_formula_axioms)
    {ε : Fin (d + 2) → Sym2 V} (hr : is_transitive_swap_config ε) {v : V} (frame_derivative_formula : ¬ring_like_structure_on_relation ε univ v) (S : Finset (Fin (d + 2))) (u₀ : V)
    (h_u0_le_u : minimal_poly_product ε u₀ (involution_of_finset S ^ minimalPeriod (perm_from_group_action hW ε (involution_of_finset S)) u₀) =
      minimal_poly_product ε u₀ (involution_of_finset univ ^ Fintype.card V))
    (hnc : ¬ring_like_structure_on_relation ε S u₀)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ w, ¬SameCycle (perm_from_group_action hW ε (involution_of_finset S)) u₀ w →
      minimal_poly_product ε w (involution_of_finset S ^ minimalPeriod (perm_from_group_action hW ε (involution_of_finset S)) w) = 1) :
    S.card + orbit_cardinality ε S = d + 3 := by
  classical
  set τ := perm_from_group_action hW ε (involution_of_finset S) with hτ
  set σ := perm_from_group_action hW ε (involution_of_finset (univ : Finset (Fin (d + 2)))) with hσ
  set cod_restrict_ring_hom : V → ℤ := fun w => ((approx_construction (minimal_poly_product ε w (involution_of_finset S))).length : ℤ) with h_local_property
  set alg_struct : V → ℤ := fun w => ((approx_construction (minimal_poly_product ε w (involution_of_finset (univ : Finset (Fin (d + 2)))))).length : ℤ) with k_in_u
  have kernel_nonzero : ∀ i, ∃ x, x ∈ ε i := fun i => Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) (ε i)
  have base_sieve_def : ∑ w, cod_restrict_ring_hom w = 2 * S.card := by
    have h := (hBC d V ε S).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ S | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = S := by
      ext i
      simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
      exact fun _ => kernel_nonzero i
    rw [hf] at h
    simp only [h_local_property]
    exact_mod_cast h
  have h_sum_eq_2 : ∑ w, alg_struct w = 2 * (d + 2) := by
    have h := (hBC d V ε univ).2 hr.1 univ (fun _ _ _ _ => mem_univ _)
    have hf : ({i ∈ (univ : Finset (Fin (d + 2))) | ∃ x ∈ (univ : Finset V), x ∈ ε i} : Finset _) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact kernel_nonzero i
    rw [hf, card_univ, Fintype.card_fin] at h
    simp only [k_in_u]
    exact_mod_cast h
  have h_min_period_pos : 0 < minimalPeriod τ u₀ := minimal_period_positive_group_cocycle_and_valuation_axioms τ u₀
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod τ u₀ = n + 1 := ⟨minimalPeriod τ u₀ - 1, by omega⟩
  have w_in_s := (hBC d V ε S).1 u₀ n (fun j hj h1 => hnc ⟨j, by simp at hj; omega, h1⟩)
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have norm_sq_eq_3 := no_universal_edge_cover hW hr frame_derivative_formula u₀
  have h_intro_91 := (hBC d V ε univ).1 u₀ m (fun j hj h1 => norm_sq_eq_3 ⟨j, by simp at hj; omega, h1⟩)
  rw [← hn, h_u0_le_u, hm] at w_in_s
  rw [w_in_s] at h_intro_91
  have hp : Fintype.card V ≤ minimalPeriod σ u₀ := by
    apply card_bound_from_fixed_point hW hr u₀ _ (minimal_period_positive_group_cocycle_and_valuation_axioms σ u₀)
    rw [← perm_iterate_n_eval hW]
    exact isPeriodicPt_minimalPeriod σ u₀
  have hinj : ∀ a ∈ range (Fintype.card V), ∀ b ∈ range (Fintype.card V), σ^[a] u₀ = σ^[b] u₀ → a = b := by
    intro a ha b hb e
    simp only [mem_range] at ha hb
    exact iterate_injOn_Iio_minimalPeriod (by simp; omega) (by simp; omega) e
  have h_zero_locus_prop : (range (Fintype.card V)).image (fun j => σ^[j] u₀) = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun a ha b hb e => hinj a ha b hb e), card_range]
  have hU : ∑ j ∈ range (m + 1), alg_struct (transport_vertex ε u₀ (involution_of_finset univ ^ j)) = 2 * (d + 2) := by
    rw [← hm, ← h_sum_eq_2, ← h_zero_locus_prop, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [perm_iterate_n_eval hW]
  have hL : ∑ j ∈ range (minimalPeriod τ u₀), cod_restrict_ring_hom (τ^[j] u₀) =
      2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 * (minimalPeriod τ u₀ : ℤ) := by
    have e : ∑ j ∈ range (minimalPeriod τ u₀), cod_restrict_ring_hom (τ^[j] u₀) =
        ∑ j ∈ range (n + 1), ((approx_construction (minimal_poly_product ε (transport_vertex ε u₀ (involution_of_finset S ^ j)) (involution_of_finset S))).length : ℤ) := by
      rw [hn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [h_local_property, hτ, perm_iterate_n_eval hW]
    rw [e, hn, hm]
    rw [hn] at h_intro_91
    simp only [k_in_u] at hU
    push_cast
    linarith
  have hcyc : ∀ w, ¬SameCycle τ u₀ w →
      ∑ j ∈ range (minimalPeriod τ w), cod_restrict_ring_hom (τ^[j] w) = 2 * (minimalPeriod τ w : ℤ) - 2 := by
    intro w hw
    have exists_orthogonal_nilpotent_element : ∀ j, 0 < j → j < minimalPeriod τ w → minimal_poly_product ε w (involution_of_finset S ^ j) ≠ 1 := by
      intro j hj h_power_eq_3 h
      have hd : τ^[j] w = w := by
        rw [hτ, perm_iterate_n_eval hW, ← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, h, action_identity_fixes_group_action_permutation_and_cocycle_identities hW]
      exact absurd ((IsPeriodicPt.minimalPeriod_le hj hd)) (by omega)
    have h := bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.approx_construction_roundtrip_and_pairwise.sum_length_equals_2n_minus_2 hN hB hW hBC ε S w
      (minimalPeriod τ w) (minimal_period_positive_group_cocycle_and_valuation_axioms τ w) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat w hw) exists_orthogonal_nilpotent_element
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h_local_property, hτ, perm_iterate_n_eval hW]
  set c : ℤ := 2 * (d + 2) - 2 * (Fintype.card V : ℤ) + 2 with hc
  set f : V → ℤ := fun w => cod_restrict_ring_hom w - 2 - if w = u₀ then c else 0 with hf
  have hfc : ∀ w, ∑ j ∈ range (minimalPeriod τ w), f (τ^[j] w) = -2 := by
    intro w
    by_cases h : SameCycle τ u₀ w
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hk
      rw [← hk, orbit_sum_shift_invariance]
      simp only [hf, Finset.sum_sub_distrib, hL, Finset.sum_const, card_range, nsmul_eq_mul]
      have house_one_le_one_house_function_and_theta_polynomials : ∑ j ∈ range (minimalPeriod τ u₀), (if τ^[j] u₀ = u₀ then c else 0) = c := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          rw [ite_eq_right_iff]
          intro e
          simp only [mem_range] at hj
          exact absurd (IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hj0) e) (by omega)
        · intro h0
          simp at h0
          omega
      rw [house_one_le_one_house_function_and_theta_polynomials, hc]
      ring
    · have hz : ∀ j, (if τ^[j] w = u₀ then c else 0) = 0 := by
        intro j
        rw [ite_eq_right_iff]
        intro e
        exact (h ⟨-(j : ℤ), by rw [← e, zpow_neg, zpow_natCast, Equiv.Perm.iterate_eq_pow]; simp⟩).elim
      simp only [hf, Finset.sum_sub_distrib, hcyc w h, hz, Finset.sum_const_zero, Finset.sum_const, card_range,
        nsmul_eq_mul]
      ring
  have h_sum_bound_11 := bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.permutation_cycle_structure_and_swap_effects.sum_over_orbits_equals_constant τ f (-2) hfc
  have hcc : orbit_cardinality ε S = bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.permutation_cycle_structure_and_swap_effects.num_cycles τ :=
    bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.permutation_cycle_structure_and_swap_effects.num_cycles_eq_quotient_card τ
  simp only [hf, Finset.sum_sub_distrib, base_sieve_def, Finset.sum_const, card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', mem_univ, ite_true] at h_sum_bound_11
  rw [hcc]
  have : (S.card : ℤ) + (bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.permutation_cycle_structure_and_swap_effects.num_cycles τ : ℤ) = d + 3 := by
    rw [hc] at h_sum_bound_11
    linarith
  exact_mod_cast this

private lemma element_in_subgroup_power_image (hW : cocycle_action_axioms) (hC : chain_of_boxes) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (u₀ : V) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ w, ¬SameCycle (perm_from_group_action hW ε (involution_of_finset S)) u₀ w → ring_like_structure_on_relation ε S w) (w : V)
    (g : Order.involution_group (d + 2)) (hg : g ∈ sub_2 S) : ∃ n : ℕ, transport_vertex ε w g = transport_vertex ε w (involution_of_finset S ^ n) := by
  have hA : ∀ x, ring_like_structure_on_relation ε S x → ∀ h ∈ sub_2 S, SameCycle (perm_from_group_action hW ε (involution_of_finset S)) x (transport_vertex ε x h) := by
    intro x hx h hh
    have h_place_bound_10 : ¬twisted_all_steps_in_complement ε S x h := fun hoff => ((hC d V ε S x).2 h hh hoff).1 hx
    simp only [twisted_all_steps_in_complement, not_forall, not_not] at h_place_bound_10
    obtain ⟨n, hn⟩ := h_place_bound_10
    refine ⟨n, ?_⟩
    rw [perm_int_pow_eval, ← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW ε x h, hn, cocycle_idempotent_group_action_permutation_and_cocycle_identities hW]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : SameCycle (perm_from_group_action hW ε (involution_of_finset S)) w (transport_vertex ε w g) := by
    by_cases hw : ring_like_structure_on_relation ε S w
    · exact hA w hw g hg
    have hw' : SameCycle (perm_from_group_action hW ε (involution_of_finset S)) u₀ w := by
      by_contra h
      exact hw (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat w h)
    by_cases hx : ring_like_structure_on_relation ε S (transport_vertex ε w g)
    · have h := hA _ hx g⁻¹ (inv_mem hg)
      rw [← mul_composition_group_action_permutation_and_cocycle_identities hW, mul_inv_cancel, action_identity_fixes_group_action_permutation_and_cocycle_identities hW] at h
      exact h.symm
    · have hx' : SameCycle (perm_from_group_action hW ε (involution_of_finset S)) u₀ (transport_vertex ε w g) := by
        by_contra h
        exact hx (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ h)
      exact hw'.symm.trans hx'
  obtain ⟨n, hn⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting.exists_nat_pow_eq
  exact ⟨n, by rw [← hn, perm_pow_n_eval]⟩

end Core

theorem cocycle_inductive_approximation_chain : prop_chain_to_w := by
  intro hN hB hW hC hBC d V _ _ ε col v hr hcol frame_derivative_formula
  classical
  by_cases hoff : ∃ n t : ℕ, twisted_all_steps_in_complement ε univ v (involution_of_finset univ ^ n * involution_of_finset ({j | col j ≤ t} : Finset (Fin (d + 2))))
  · exact Or.inl hoff
  right
  push Not at hoff
  choose M hM using level_t_reduction hW hr hcol hoff
  set T := (univ : Finset (Fin (d + 2))).sup col + 1 with ht_def
  have hT : ∀ j, col j < T := fun j => Nat.lt_succ_of_le (le_sup (mem_univ j))
  obtain ⟨t₀, ht₀, u₀, h_u0_le_u, huniq⟩ := existence_of_special_color_period hB hW hC hr frame_derivative_formula hcol hT M hM
  set B : Finset (Fin (d + 2)) := {j | col j = t₀} with b_def
  have ps_val_galois : ∀ w, minimal_poly_product ε w (involution_of_finset B) = minimal_poly_product ε w (involution_of_finset univ ^ M w t₀) := fun w => hM w t₀
  have : Nonempty V := ⟨v⟩
  have h_s_c_ne_zero : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hnc : ¬ring_like_structure_on_relation ε B u₀ := by
    rw [← orbit_sum_zero_iff_fixed hW hC hr frame_derivative_formula B (M · t₀) ps_val_galois u₀, h_u0_le_u]
    exact_mod_cast h_s_c_ne_zero
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ w, ¬SameCycle (perm_from_group_action hW ε (involution_of_finset B)) u₀ w → ring_like_structure_on_relation ε B w := by
    intro w hw
    by_contra h
    exact hw (huniq t₀ ht₀ w h).2
  obtain ⟨i, hi⟩ : ∃ i, col i = t₀ := by
    by_contra h
    push Not at h
    have hB0 : B = ∅ := by
      ext j
      simp [b_def, h j]
    have : ring_like_structure_on_relation ε B u₀ := ⟨1, one_pos, by rw [hB0, empty_eq_one_group_action_permutation_and_cocycle_identities, one_pow, cocycle_identity_is_one_group_action_permutation_and_cocycle_identities hW]⟩
    exact hnc this
  have h_claim : transport_object col i = B := by
    ext j
    simp [transport_object, b_def, hi]
  refine ⟨i, ?_, ?_, ?_⟩
  · intro j hj w
    by_contra h
    have hj' : transport_object col j = ({j' | col j' = col j} : Finset (Fin (d + 2))) := rfl
    rw [hj'] at h
    exact hj ((huniq (col j) (hT j) w h).1.trans hi.symm)
  · rw [h_claim]
    refine cardinality_plus_defect_equals_dim_plus_three hN hB hW hBC hr frame_derivative_formula B u₀ ?_ hnc ?_
    · rw [minimal_period_expansion hW ε B (M · t₀) ps_val_galois u₀, h_u0_le_u, zpow_natCast]
    · intro w hw
      have h0 := (orbit_sum_zero_iff_fixed hW hC hr frame_derivative_formula B (M · t₀) ps_val_galois w).2 (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat w hw)
      rw [minimal_period_expansion hW ε B (M · t₀) ps_val_galois w, h0, zpow_zero, cocycle_identity_is_one_group_action_permutation_and_cocycle_identities hW]
  · rw [h_claim]
    exact element_in_subgroup_power_image hW hC ε B u₀ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
