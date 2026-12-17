module
public import Proofs.modified_measure_construction
public import Proofs.convex_sum_pairing_bounds
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.row_update_equidistribution
public import Proofs.additive_combinatorics_sieve_6
public import Proofs.uniform_independence_norm
public import Proofs.cone_integral_sieve_approx
public import Proofs.equidistribution_density
public import Proofs.cone_evaluation_bounds_3
public import Proofs.coboundary_entropy
public import Proofs.additive_combinatorics_sieve_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem zmod_val_decomposition {q ceiling_of_N q' P Ω : ℕ} [NeZero q] [NeZero ceiling_of_N] [NeZero q'] (x₁ : ZMod q) (e : ZMod ceiling_of_N)
    (x' : ZMod q') (hP : P ∣ ceiling_of_N) (sym_implies : Ω ∣ q) (cone_satisfaction : ¬ Ω ≤ x₁.val % Ω + ceiling_of_N * q') :
    (((x₁ + (e.val : ZMod q) + ((ceiling_of_N * x'.val : ℕ) : ZMod q)).val : ZMod P),
        (x₁ + (e.val : ZMod q) + ((ceiling_of_N * x'.val : ℕ) : ZMod q)).val / Ω) =
      ((((x₁.val + e.val : ℕ)) : ZMod P), x₁.val / Ω) := by
  have he : e.val < ceiling_of_N := ZMod.val_lt e
  have hx' : x'.val < q' := ZMod.val_lt x'
  have hx₁ : x₁.val < q := ZMod.val_lt x₁
  have hs : e.val + ceiling_of_N * x'.val < ceiling_of_N * q' := by
    have : ceiling_of_N * x'.val + ceiling_of_N ≤ ceiling_of_N * q' := by
      calc ceiling_of_N * x'.val + ceiling_of_N = ceiling_of_N * (x'.val + 1) := by ring
        _ ≤ ceiling_of_N * q' := Nat.mul_le_mul_left _ hx'
    omega
  have card_pos_2 : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · subst h; simp at cone_satisfaction
    · exact h
  have infimum_related_value := Nat.div_add_mod' x₁.val Ω
  have hr := Nat.mod_lt x₁.val card_pos_2
  have ha : x₁.val / Ω < q / Ω := Nat.div_lt_div_of_lt_of_dvd sym_implies hx₁
  have hq : q / Ω * Ω = q := Nat.div_mul_cancel sym_implies
  have hle : (x₁.val / Ω + 1) * Ω ≤ q := by
    calc (x₁.val / Ω + 1) * Ω ≤ q / Ω * Ω := Nat.mul_le_mul_right _ ha
      _ = q := hq
  have hsum : x₁.val + (e.val + ceiling_of_N * x'.val) < q := by
    have : (x₁.val / Ω + 1) * Ω = x₁.val / Ω * Ω + Ω := by ring
    omega
  have hcast : x₁ + (e.val : ZMod q) + ((ceiling_of_N * x'.val : ℕ) : ZMod q) =
      ((x₁.val + (e.val + ceiling_of_N * x'.val) : ℕ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  have complex_sign_to_zmod2 : (x₁ + (e.val : ZMod q) + ((ceiling_of_N * x'.val : ℕ) : ZMod q)).val = x₁.val + (e.val + ceiling_of_N * x'.val) := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum]
  rw [complex_sign_to_zmod2]
  refine Prod.ext ?_ ?_
  · have h0 : ((ceiling_of_N : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff ceiling_of_N P).2 hP
    simp only
    push_cast
    rw [h0]; ring
  · simp only
    have hx : x₁.val + (e.val + ceiling_of_N * x'.val) = (x₁.val % Ω + (e.val + ceiling_of_N * x'.val)) + Ω * (x₁.val / Ω) := by
      have := Nat.mod_add_div x₁.val Ω
      omega
    rw [hx, Nat.add_mul_div_left _ _ card_pos_2, Nat.div_eq_of_lt (by omega), zero_add]

private theorem product_filter_card_ineq {q Ω L : ℕ} [NeZero q] (sym_implies : Ω ∣ q) (card_pos_2 : 0 < Ω) :
    (((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℕ) : ℝ) / (Fintype.card (ZMod q) : ℝ) ≤
      (L : ℝ) / Ω := by
  classical
  set f : Fin (q / Ω) × Fin L → ZMod q := fun p => ((p.1.val * Ω + (Ω - L) + p.2.val : ℕ) : ZMod q)
  have hsub : (Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L) ⊆ Finset.univ.image f := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hxq : x.val < q := ZMod.val_lt x
    have hr := Nat.mod_lt x.val card_pos_2
    refine ⟨(⟨x.val / Ω, Nat.div_lt_div_of_lt_of_dvd sym_implies hxq⟩, ⟨x.val % Ω - (Ω - L), by omega⟩), ?_⟩
    simp only [f]
    have infimum_related_value := Nat.div_add_mod' x.val Ω
    have : x.val / Ω * Ω + (Ω - L) + (x.val % Ω - (Ω - L)) = x.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [ZMod.card, div_le_div_iff₀ zero_character_bounded_denominator (by exact_mod_cast card_pos_2)]
  have h1 : ((q / Ω : ℕ) : ℝ) * Ω = q := by exact_mod_cast Nat.div_mul_cancel sym_implies
  calc ((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℝ) * Ω
      ≤ ((q / Ω * L : ℕ) : ℝ) * Ω := by gcongr
    _ = L * q := by rw [← h1]; push_cast; ring_nf

private theorem loc_composed_with_map {Γ Δ : Type} {V : product_finite_type → Γ} (hV : Loc V) (f : Γ → Δ) : Loc (fun ω => f (V ω)) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun ω ω' h => congrArg f (hI h)⟩

private theorem filter_measure_monotone_filter_measure_lattice {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B :=
  measureReal_mono (fun ω hω => h ω hω)

private theorem dist_bound_via_proportion {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {P q Ω : ℕ} [NeZero P] [NeZero q]
    {V : product_finite_type → ((ZMod P × ZMod q) × (ZMod P × ZMod q))} (hV : Loc V) {τ T : ℝ}
    (hpr : probability_x (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω) ≠ ((V ω).2.1, (V ω).2.2.val / Ω)) ≤ τ)
    (hτ : τ ≤ 1 / 2) (hT : Real.log ((P : ℝ) * q) ≤ T) :
    dist (kernel_quotient_path_construction W fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) (kernel_quotient_path_construction W fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) ≤
      2 * entropy_growth_bound τ T := by
  let g : ZMod P × ZMod q → ZMod P × Fin q := fun p =>
    (p.1, ⟨p.2.val / Ω, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt p.2)⟩)
  have e1 : kernel_quotient_path_construction W (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) = kernel_quotient_path_construction W (fun ω => g (V ω).1) :=
    row_update_energy_increment.equidistribution_implies_equal_expectation (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  have e2 : kernel_quotient_path_construction W (fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) = kernel_quotient_path_construction W (fun ω => g (V ω).2) :=
    row_update_energy_increment.equidistribution_implies_equal_expectation (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  rw [e1, e2]
  refine local_zeta_distance_bound W (loc_composed_with_map hV (fun v => g v.1)) (loc_composed_with_map hV (fun v => g v.2)) ?_ hτ ?_
  · refine le_trans (filter_measure_monotone_filter_measure_lattice fun ω h => ?_) hpr
    intro h'; apply h
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h' ⊢; exact h'
  · simpa [Fintype.card_prod, ZMod.card] using hT

private theorem loc_pair_of_loc {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Loc Z) (h' : Loc Z') :
    Loc (fun ω => (Z ω, Z' ω)) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨I', hI'⟩ := h'
  refine ⟨I ∪ I', fun ω ω' hh => ?_⟩
  exact Prod.ext (hI fun i hi => hh i (by simp [hi])) (hI' fun i hi => hh i (by simp [hi]))

private theorem transformed_tuple_preserves_property {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' ceiling_of_N : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (ceiling_of_N α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
    (X' : ∀ k : σ × Fin N, product_finite_type → ZMod (q' k.1)) (hU : uniform_random_variable (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    uniform_random_variable (fun ω k => combine_zmod_values ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (ceiling_of_N k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((ceiling_of_N k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.indep_equiv_map hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (combine_zmod_values ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, combine_zmod_values]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact pair_uniformity_implies_first_component h1

private theorem ratio_upper_bound_spectral_character_approximation {T β Ω L Q : ℝ} {c' : ℕ} (hc : 40 ≤ c') (hT : 100 ≤ T) (hβ : 1 ≤ β) (sym_implies : 0 < Ω)
    (hL : 0 ≤ L) (h1 : L * (β * T) ^ (2 * c') ≤ Q) (h2 : Q ≤ 2 * T ^ c' * Ω) :
    L / Ω ≤ ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_continuous_3 : (0 : ℝ) < T ^ c' := by positivity
  have hA : T ^ (2 * c') ≤ (β * T) ^ (2 * c') :=
    pow_le_pow_left₀ valuation_subring_integral.le (by nlinarith) _
  have h_le_smul_symm : L * (T ^ c' * T ^ c') ≤ 2 * T ^ c' * Ω := by
    calc L * (T ^ c' * T ^ c') = L * T ^ (2 * c') := by rw [two_mul, pow_add]
      _ ≤ L * (β * T) ^ (2 * c') := mul_le_mul_of_nonneg_left hA hL
      _ ≤ Q := h1
      _ ≤ 2 * T ^ c' * Ω := h2
  have h_l_t_bound : L * T ^ c' ≤ 2 * Ω := by
    have : T ^ c' * (L * T ^ c') ≤ T ^ c' * (2 * Ω) := by nlinarith
    exact le_of_mul_le_mul_left this h_continuous_3
  have h_sq_le_pow4 : (2 : ℝ) ^ 17 ≤ T ^ 24 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
  have h_det_norm_lower_bound : 2 * (2 * T) ^ 16 ≤ T ^ c' := by
    calc 2 * (2 * T) ^ 16 = 2 ^ 17 * T ^ 16 := by ring
      _ ≤ T ^ 24 * T ^ 16 := by gcongr
      _ = T ^ 40 := by ring
      _ ≤ T ^ c' := pow_le_pow_right₀ analytic_approx hc
  rw [div_le_iff₀ sym_implies, show ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 * Ω = Ω / (2 * T) ^ 16 by field_simp,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h_det_norm_lower_bound hL]

private theorem nested_sqrt_bound {T S z β M : ℝ} (hT : 100 ≤ T) (hS : 1 ≤ S) (hz : 0 ≤ z) (h_witness_3 : z ≤ S)
    (alg_dep_matroid_closure : S ^ 4 ≤ T) (hβ : 0 < β) (omega1_relation : 0 ≤ M) (hM : M ≤ S * T) :
    2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) ≤ M * β / (2 * S ^ 2) := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have hsq : √T ≤ T := by
    rw [Real.sqrt_le_left valuation_subring_integral.le]; nlinarith
  have h_sqrt_pos : 0 ≤ √T := Real.sqrt_nonneg T
  have v_le_bound_expr : √T * M * z * (2 * S ^ 2) ≤ T ^ 4 := by
    calc √T * M * z * (2 * S ^ 2) ≤ T * (S * T) * S * (2 * S ^ 2) := by gcongr
      _ = 2 * S ^ 4 * T ^ 2 := by ring
      _ ≤ 2 * T * T ^ 2 := by gcongr
      _ ≤ T ^ 4 := by nlinarith [pow_pos valuation_subring_integral 2, pow_pos valuation_subring_integral 3]
  have hL : 2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) =
      M * β * (√T * M * z / T ^ 4) := by
    field_simp
  have h1 : √T * M * z / T ^ 4 ≤ 1 / (2 * S ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hL]
  calc M * β * (√T * M * z / T ^ 4) ≤ M * β * (1 / (2 * S ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M * β / (2 * S ^ 2) := by ring

theorem main_frame_inequality (hH : uniform_nonempty_property) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (ch : Finset σ) (q' ceiling_of_N : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (ceiling_of_N α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, ceiling_of_N α = product_primes_containing Q A α) →
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
      (X' : ∀ k : σ × Fin N, product_finite_type → ZMod (q' k.1)), uniform_random_variable (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X'))
        (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω (Q j) (A j) (combine_zmod_values ch X₁ E X')) ≤
      w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X')) (w.modified_measure_construction (scaling_factor_spectral_character_approximation sc g) Ω (Q j) (A j) X₁ E) +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
  refine ⟨40, fun c' hc' w _ sc g S z hM σ _ _ N a q Ω _ hF J ch q' ceiling_of_N _ _ m Q A _ pair_second_component subset_filter h_n_inl hq'
    X₁ E X' hU j => ?_⟩
  have : NeZero ((Q j : ℕ)) := ⟨(Q j).2.ne_zero⟩
  set X := combine_zmod_values ch X₁ E X' with h_ratio_quantity_eq
  set W := w.A.toadmissible_structure_entropy_decomposition_determinant with hW
  set t := scaling_factor_spectral_character_approximation sc g with ht
  set s := Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A j with hs
  set iterated_tower_bounds : ℝ := 2 * sc.T with iterated_tower_bounds_2
  set e0 : ℝ := 1 / iterated_tower_bounds ^ 3 with he0
  set τ₀ : ℝ := (e0 / iterated_tower_bounds) ^ 4 with h_tau0_nonneg
  have h_x_le_u : uniform_random_variable (fun ω k => X k ω) := transformed_tuple_preserves_property ch X₁ E X' hU
  have h_action_data : ∀ k, uniform_random_variable (X₁ k) := fun k => independent_projection_additive_combinatorics_sieve (pair_uniformity_implies_first_component hU) k
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c' := by omega
  have beta_in_t : sc.T ^ c' ≤ g.β := hM.beta_T_bounds.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) beta_in_t
  have hS1 : 1 ≤ S := by linarith [hM.h_z_lower_bound, hM.kappa_z_bound]
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by omega)) hM.s_bound_t
  have alg_dep_matroid_closure : S ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.s_bound_t
  have card_pos_2 : ∀ α, 0 < Ω α := by
    intro α
    rcases Nat.eq_zero_or_pos (Ω α) with h | h
    · have := hF.h_dvd_q α
      rw [h, zero_dvd_iff] at this
      exact absurd this (NeZero.ne (q α))
    · exact h
  have hτ : ∀ α ∈ ch, (ceiling_of_N α * q' α : ℝ) / Ω α ≤ τ₀ := by
    intro α hα
    exact ratio_upper_bound_spectral_character_approximation (Q := (q α : ℝ)) hc' hT one_le_exp_beta (by exact_mod_cast card_pos_2 α) (by positivity) (hq' α hα)
      (hF.omega_bound_5 α)
  have h_tau_bound_9 : τ₀ ≤ 1 / 2 := by
    have hu0 : 0 ≤ e0 / iterated_tower_bounds := by positivity
    have hu : e0 / iterated_tower_bounds ≤ 1 / 2 := by
      rw [he0, iterated_tower_bounds_2, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ 2 * sc.T by linarith) 3]
    calc τ₀ = (e0 / iterated_tower_bounds) ^ 4 := rfl
      _ ≤ e0 / iterated_tower_bounds := pow_le_of_le_one hu0 (by linarith) (by norm_num)
      _ ≤ 1 / 2 := hu
  have nonvanishing_log_representation : ∀ α, Real.log (((Q j : ℕ) : ℝ) * q α) ≤ iterated_tower_bounds := by
    intro α
    have hP0 : (0 : ℝ) < ((Q j : ℕ) : ℝ) := by exact_mod_cast (Q j).2.pos
    have zero_character_bounded_denominator : (0 : ℝ) < (q α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [Real.log_mul hP0.ne' zero_character_bounded_denominator.ne']
    have h1 : Real.log ((Q j : ℕ) : ℝ) ≤ sc.T :=
      (Real.log_le_log hP0 (pair_second_component j).2).trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h2 : Real.log (q α) ≤ sc.T := (hF.log_q_le_t α).trans (hM.kappa_z_bound.trans hST)
    rw [iterated_tower_bounds_2]; linarith
  have hk : ∀ k ∈ s, dist (kernel_quotient_path_construction W fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1))
      (kernel_quotient_path_construction W fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) ≤
      2 * entropy_growth_bound τ₀ iterated_tower_bounds := by
    intro k hk
    have h_mul_le_mul_21 : k.1 ∈ A j := (Finset.mem_filter.1 hk).2
    have h_k_in_ch : k.1 ∈ ch := subset_filter j h_mul_le_mul_21
    have hdvd : (Q j : ℕ) ∣ ceiling_of_N k.1 := by
      rw [h_n_inl _ h_k_in_ch, product_primes_containing]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_mul_le_mul_21⟩)
    refine dist_bound_via_proportion (V := fun ω => ((((X k ω).val : ZMod (Q j : ℕ)), X k ω),
      ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), X₁ k ω))) W ?_ ?_ h_tau_bound_9 (nonvanishing_log_representation k.1)
    · exact loc_composed_with_map (loc_pair_of_loc h_x_le_u.1 hU.1) (fun p => ((((p.1 k).val : ZMod (Q j : ℕ)), p.1 k),
        ((((p.2 k).1.val + (p.2 k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (p.2 k).1)))
    · refine le_trans (filter_measure_monotone_filter_measure_lattice (B := fun ω => X₁ k ω ∈
        (Finset.univ.filter fun x : ZMod (q k.1) => Ω k.1 ≤ x.val % Ω k.1 + ceiling_of_N k.1 * q' k.1)) fun ω kernel_nonzero_2 => ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra cone_satisfaction
        apply kernel_nonzero_2
        have := zmod_val_decomposition (X₁ k ω) (E k ω) (X' k ω) hdvd (hF.h_dvd_q k.1) cone_satisfaction
        simp only [X, combine_zmod_values, h_k_in_ch, ↓reduceIte]
        exact this
      · refine (entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.membership_density_bound (h_action_data k) _).trans ?_
        refine (product_filter_card_ineq (hF.h_dvd_q k.1) (card_pos_2 k.1)).trans ?_
        have := hτ k.1 h_k_in_ch
        push_cast at this ⊢
        exact this
  have h_is_admissible : ∀ k, Loc (fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1)) := fun k =>
    loc_composed_with_map h_x_le_u.1 (fun v => (((v k).val : ZMod (Q j : ℕ)), (v k).val / Ω k.1))
  have locality_condition : ∀ k, Loc (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) :=
    fun k => loc_composed_with_map hU.1 (fun v => ((((v k).1.val + (v k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (v k).1.val / Ω k.1))
  have hx0 : (w.build_mf_scaled_t N t Ω (Q j) (A j) X).step_mean = 0 :=
    w.sum_zero_mean s (fun _ => t.toNNReal) _ (fun k _ => localized_coboundary_vanishes W (h_is_admissible k))
  have h_log_height_nonneg : (w.modified_measure_construction t Ω (Q j) (A j) X₁ E).step_mean = 0 :=
    w.sum_zero_mean s (fun _ => t.toNNReal) _ (fun k _ => localized_coboundary_vanishes W (locality_condition k))
  have hy0 : (w.build_mf_from_j_x N J X).step_mean = 0 := by
    have : w.build_mf_from_j_x N J X = w.weighted_operator_sum (fun k : σ × Fin N => J k.1) (fun _ => 1) X := by
      simp only [main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x, main_construction_data_additive_combinatorics_sieve.weighted_operator_sum, main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, one_smul]
    rw [this]
    exact w.operator_sum_in_cone _ _ h_x_le_u
  have h_witness_43 : norm_from_origin (w.build_mf_from_j_x N J X) ≤ 2 * √sc.T * (Fintype.card (σ × Fin N) : ℝ) :=
    character_sum_bound w sc (fun k : σ × Fin N => J k.1) X h_x_le_u
  have h_sqrt_nonneg : 0 ≤ entropy_growth_bound τ₀ iterated_tower_bounds := Real.sqrt_nonneg _
  have hdist : dist (w.build_mf_scaled_t N t Ω (Q j) (A j) X) (w.modified_measure_construction t Ω (Q j) (A j) X₁ E) ≤
      (Fintype.card (σ × Fin N) : ℝ) * ((t.toNNReal : ℝ) * (2 * entropy_growth_bound τ₀ iterated_tower_bounds)) := by
    unfold main_construction_data_additive_combinatorics_sieve.build_mf_scaled_t main_construction_data_additive_combinatorics_sieve.modified_measure_construction
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ((Finset.sum_le_sum (g := fun _ => (t.toNNReal : ℝ) * (2 * entropy_growth_bound τ₀ iterated_tower_bounds)) fun k homomorphism_lift_via_surjection => ?_).trans ?_)
    · exact (normed_smul_metric_space.dist_smul_nnreal _ _ _).le.trans (mul_le_mul_of_nonneg_left (hk k homomorphism_lift_via_surjection) (by positivity))
    · rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_univ _
  have third_component_4 : entropy_growth_bound τ₀ iterated_tower_bounds ≤ 2 * e0 / iterated_tower_bounds :=
    small_parameter_bound (by rw [iterated_tower_bounds_2]; linarith) (by positivity)
      (by rw [he0]; exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (by rw [iterated_tower_bounds_2]; linarith) (by norm_num))) (by positivity) le_rfl
  have hl := b_joint_lipschitz (w.A.pl (Q j)) hy0 hy0 hx0 h_log_height_nonneg
  rw [dist_self, zero_mul, add_zero] at hl
  have hlt := (abs_le.1 hl).2
  have height_of_finite_family_nonneg : 0 ≤ t := by rw [ht, scaling_factor_spectral_character_approximation]; have := g.beta_pos_x; positivity
  have h_div_le_self_3 : (t.toNNReal : ℝ) ≤ 2 * z * g.β := by
    rw [Real.coe_toNNReal _ height_of_finite_family_nonneg, ht, scaling_factor_spectral_character_approximation]
    have hn : (sc.n : ℝ) ≤ z := hM.n_le_two_en
    have := g.beta_pos_x
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn this.le) hM.exp_neg_keta_le_three_pow (Real.exp_pos _).le
            (mul_nonneg (by linarith [hM.h_z_lower_bound]) this.le)
      _ = 2 * z * g.β := by ring
  have omega1_relation : (Fintype.card (σ × Fin N) : ℝ) = ((Fintype.card σ * N : ℕ) : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have place_log_norm_bound : ((Fintype.card σ * N : ℕ) : ℝ) ≤ S * sc.T := by
    push_cast
    have hN : (N : ℝ) ≤ sc.T := hF.lattice_norm_exp_bound.trans (by
      calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _)
    exact mul_le_mul hF.card_le hN (by positivity) (by linarith)
  have H_product_rule : norm_from_origin (w.build_mf_from_j_x N J X) * dist (w.build_mf_scaled_t N t Ω (Q j) (A j) X) (w.modified_measure_construction t Ω (Q j) (A j) X₁ E) ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
    rw [omega1_relation] at h_witness_43 hdist
    refine (mul_le_mul h_witness_43 hdist dist_nonneg (by positivity)).trans ?_
    refine le_trans ?_ (nested_sqrt_bound hT hS1 (by linarith [hM.h_z_lower_bound]) hM.kappa_z_bound alg_dep_matroid_closure g.beta_pos_x (by positivity) place_log_norm_bound)
    have hf2 : 2 * entropy_growth_bound τ₀ iterated_tower_bounds ≤ 2 * (2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T)) := by
      have : 2 * e0 / iterated_tower_bounds = 2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T) := by rw [he0, iterated_tower_bounds_2]
      linarith
    gcongr
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hM.h_z_lower_bound])) g.beta_pos_x.le
  unfold main_construction_data_additive_combinatorics_sieve.apply_pl_b_to_v at hlt ⊢
  linarith

end spectral_character_approximation
