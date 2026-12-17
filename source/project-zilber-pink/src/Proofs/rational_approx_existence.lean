module
public import Proofs.field_sieve_approximation_2
public import Proofs.bounded_coefficient_cond
public import Proofs.ne_zero_sum_elim
import Proofs.cone_approximation_bound
import Proofs.large_sieve_local
import Proofs.galois_approximation_bounds_5
import Proofs.field_ext_decoding_bound
import Proofs.cone_evaluation_decay
import Proofs.fiber_counting_variance
import Proofs.crt_decomposition_fibers
import Proofs.rational_approximation_sieve
import Proofs.independent_rename_partition
import Proofs.coordinate_dependence_reindex
import Proofs.convex_projection_geometry_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.drop {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L}
    {V' : σ' → saturation_set → 𝓞 L} (ht : w.chain_and_tails_property ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V'))
    (ha : w.chain_and_tails_property ω S n a V)
    (hind : ∀ P ∈ ω.S, ∃ (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) (E' : σ' → saturation_set → ZMod ((P : ℕ) ^ n)),
      w.valid_modular_assignment P n (delta_i S) (Sum.elim E E') (Sum.elim V V') ∧
        Indep (fun o α => E' α o) (pair_height_add (fun o α => V α o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : w.approximation_with_fixed_radius ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') B e) :
    w.approximation_with_fixed_radius ω S n a V (B + S ^ 30) (e + 1 / S) := by
  classical
  obtain ⟨hS0, wronskian_valuation_bounds, h_scale_lower, delta_eq_pderiv, det_diophantine, h_constraint, three_n_le_gn, term_ewgtxn⟩ := parameter_constraints_from hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.supported_by_K_only ≤ S := le_trans (le_self_pow₀ (by linarith [w.entropy_admissible.hundred]) (by norm_num)) hreg.2.2
  have power_series_homogenized_eval : w.supported_by_K_only ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hfy⟩ := h
  have loc_instance_2 : Loc (fun o α => V α o) := Loc.iInf_mem_x ha.1
  have n_at_least_20 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have valuation_bound_submodule_2 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have t_neg_pow_eq : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, -, h_ae_nonsingular⟩ := w.approximation_with_core_bound ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) h_scale_lower power_series_homogenized_eval delta_eq_pderiv
    (by linarith) (R := S ^ 3) (B := B) det_diophantine (by linarith) loc_instance_2 hy valuation_bound_submodule_2 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) term_ewgtxn
  choose! E E' h_idempotent using hind
  have hu' : w.IsRat u (S ^ 3 + S⁻¹ ^ 9 / 2) (B + S ^ 30) :=
    hu.mono le_rfl (by have := additive_combinatorics_sieve.Field.field_galois_approximation.polynomial_log_inequality w hS hc wronskian_valuation_bounds hreg.1.2.2.1 hN2; linarith)
  have g_nonzero_tau : 0 ≤ delta_i S := by unfold delta_i; positivity
  have h_sum_bound_26 : S ^ 3 + S⁻¹ ^ 9 / 2 ≤ S ^ 7 := by
    have h1 : S ^ 3 * 2 ≤ S ^ 7 := by
      have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
      rw [this]
      have : (2 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ S by linarith) 4]
      nlinarith [pow_pos hS0 3]
    have h2 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
    linarith
  refine w.main_counting_simplified hreg ha hu' h_sum_bound_26 E (fun P hP => ?_) rational_in_zmultiples_implies_zero (by linarith) hfe ?_
  · obtain ⟨hH, -⟩ := h_idempotent P hP
    exact ⟨(sum_elim_implies_component_uniformity_and_independence hH.1).1, fun α => (hH.2 (Sum.inl α)).trans (by linarith)⟩
  · have hε : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2 ≤ S⁻¹ ^ 9 := by ring_nf; exact le_rfl
    refine prime_weight_structure.weight_exception_sum_bound.mono ω h_ae_nonsingular hε fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
    obtain ⟨hH, hi⟩ := h_idempotent P hP
    obtain ⟨hst, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hnl, -⟩ := ha.2.2 P hP
    have hst' : ∀ α, decreasing_truncated_sequence_prop n (a' P α) := fun α => (ht.2.2 P hP).1 (Sum.inr α)
    have h_analytic_on_nhd : w.valid_modular_assignment P n (delta_i S) (E P) V := ⟨(sum_elim_implies_component_uniformity_and_independence hH.1).1, fun α => hH.2 (Sum.inl α)⟩
    have h_kernel_cond : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
      (Real.le_toNNReal_iff_coe_le (by linarith)).2 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α i μ)
    have hτ1 : delta_i S ≤ 1 / 4 := by
      have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have : delta_i S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      linarith
    have unitary_inverse_product : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (m : τ → ℕ → ℝ → ℝ≥0) (F : τ → saturation_set → ZMod ((P : ℕ) ^ n)),
        w.omega_is_good.cone_module_from_family P n m F = (w.core P).core_morphism_map (Cone.cone_module_from_family (w.sys P h7) n m fun o α => F α o) :=
      fun m F => w.omega_is_good.evaluation_decomposition_via_core h7 n m F
    set algebraic_closure_rationals : saturation_set → σ → 𝓞 L := fun o α => V α o with h_pullback_ideal
    set xa := Cone.cone_module_from_family (w.sys P h7) n (a P) fun o α => E P α o with hxa
    set xj := Cone.cone_module_from_family (w.sys P h7) n (Sum.elim (a P) (a' P)) fun o α => Sum.elim (E P) (E' P) α o with hxj
    have h2 : preserves_truncation algebraic_closure_rationals xj = preserves_truncation algebraic_closure_rationals xa := cone_evaluation_invariance_under_independent_component (w.sys P h7) hst hst' hH.1 hi
    have h3 : dist xa (preserves_truncation algebraic_closure_rationals xa) ≤
        4 * (S.toNNReal : ℝ) * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * delta_i S) (n * Real.log ((P : ℕ) : ℝ)) :=
      additive_combinatorics_sieve.Field.field_galois_approximation.cone_evaluation_distance_bound (w.sys P h7) w hst h_kernel_cond ha.1 g_nonzero_tau hτ1 h_analytic_on_nhd
    have h1 := hQ xj
    have h4 := hfy P hP (Sum.elim (E P) (E' P)) hH
    beta_reduce at h4
    rw [unitary_inverse_product] at h4
    have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * delta_i S) (n * Real.log ((P : ℕ) : ℝ)) ≤
        S⁻¹ ^ 4 := by
      rw [Real.coe_toNNReal _ (by linarith)]
      have h_nonneg_expression : 0 ≤ sqrt_three_tau_power_plus_tau_h (2 * delta_i S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
      have quadratic_form_real_part_nonnegativity : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      calc 4 * S * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * delta_i S) (n * Real.log ((P : ℕ) : ℝ))
          ≤ 4 * S * S * sqrt_three_tau_power_plus_tau_h (2 * delta_i S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
        _ ≤ S⁻¹ ^ 4 := cubic_quartic_inequality hS (by positivity) (by linarith) quadratic_form_real_part_nonnegativity hnl
    have hE := algebraic_inequality_with_large_S hS n_at_least_20 hk
    rw [unitary_inverse_product]
    calc dist (w.truncated_composition_in_kernel P u) ((w.core P).core_morphism_map xa)
        ≤ dist (w.truncated_composition_in_kernel P u) ((w.core P).core_morphism_map (preserves_truncation algebraic_closure_rationals xa)) +
            dist ((w.core P).core_morphism_map (preserves_truncation algebraic_closure_rationals xa)) ((w.core P).core_morphism_map xa) := dist_triangle _ _ _
      _ = dist (w.truncated_composition_in_kernel P u) ((w.core P).core_morphism_map (preserves_truncation algebraic_closure_rationals xj)) + dist xa (preserves_truncation algebraic_closure_rationals xa) := by
          rw [h2, (w.core P).core_map_is_isometry.dist_eq, dist_comm xa]
      _ ≤ f P + S⁻¹ ^ 2 := by linarith

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.single_component_sieve_yields_rational_approximant {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} (ha : w.chain_and_tails_property ω S n a V) {B e : ℝ}
    (hB : B ≤ 4 * G) (he : e ≤ 3) (h : w.approximation_with_fixed_radius ω S n a V B e) :
    ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y (S ^ 3 + 1) (B + S ^ 30) ∧
      dist y (preserves_truncation (fun o α => V α o) y) ≤ 1 / S ∧ (∀ P, 0 ≤ f P) ∧ ∑ P ∈ ω.S, ω.w P * f P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), w.valid_modular_assignment P n (delta_i S) E V →
        dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n (a P) E) ≤ f P := by
  classical
  obtain ⟨hS0, wronskian_valuation_bounds, h_scale_lower, delta_eq_pderiv, det_diophantine, h_constraint, three_n_le_gn, term_ewgtxn⟩ := parameter_constraints_from hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hc : w.supported_by_K_only ≤ S := le_trans (le_self_pow₀ (by linarith [w.entropy_admissible.hundred]) (by norm_num)) hreg.2.2
  have power_series_homogenized_eval : w.supported_by_K_only ≤ G ^ 2 := by
    have : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hfy⟩ := h
  have loc_instance_2 : Loc (fun o α => V α o) := Loc.iInf_mem_x ha.1
  have n_at_least_20 : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ S ^ 20 by positivity)
    have h2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    linarith
  have valuation_bound_submodule_2 : 0 < ⌈S ^ 20⌉₊ := Nat.ceil_pos.2 (by positivity)
  have t_neg_pow_eq : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, hu, hdu, h_ae_nonsingular⟩ := w.approximation_with_core_bound ω hreg.2.1 (S := G ^ 2) (δ := S⁻¹ ^ 9 / 2) h_scale_lower power_series_homogenized_eval delta_eq_pderiv
    (by linarith) (R := S ^ 3) (B := B) det_diophantine (by linarith) loc_instance_2 hy valuation_bound_submodule_2 (by linarith)
    (σ := S⁻¹ ^ 9 / 2) (by positivity) (by linarith) term_ewgtxn
  set algebraic_closure_rationals : saturation_set → σ → 𝓞 L := fun o α => V α o with h_pullback_ideal
  set Q : Nat.Primes → Prop := fun P => ∀ x : (w.core P).W'.M.F,
    dist (w.truncated_composition_in_kernel P u) ((w.core P).core_morphism_map (preserves_truncation algebraic_closure_rationals x)) ≤
      dist (w.truncated_composition_in_kernel P y) ((w.core P).core_morphism_map x) + (S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (⌈S ^ 20⌉₊ * (S⁻¹ ^ 9 / 2)))
    with q_zero_eq
  have hC : 0 ≤ S ^ 3 + 1 + S ^ 2 := by positivity
  refine ⟨u, fun P => f P + S⁻¹ ^ 2 + (if Q P then 0 else S ^ 3 + 1 + S ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.mono (by linarith)
      (by have := additive_combinatorics_sieve.Field.field_galois_approximation.polynomial_log_inequality w hS hc wronskian_valuation_bounds hreg.1.2.2.1 hN2; linarith)
  · have hK := fixed_set_of_cocycle_nonempty_closed (X := w.W.M.F) algebraic_closure_rationals
    calc dist u (preserves_truncation algebraic_closure_rationals u) ≤ dist u (preserves_truncation algebraic_closure_rationals y) :=
          katet_metric_space.proj_minimizes_distance_convex_geometry_busemann (hK.1.closed_convex_cone_implies_closed_convex_nonempty hK.2) u (projection_properties_probabilistic_independence_bounds_3 hK.1 hK.2 y).1
      _ ≤ 1 / S := le_trans hdu (decay_bound_for_large_S hS n_at_least_20)
  · intro P
    have := rational_in_zmultiples_implies_zero P
    beta_reduce
    split_ifs <;> positivity
  · beta_reduce
    have hm := weighted_sum_inequality_with_indicator ω (f := f) (c := S⁻¹ ^ 2) hC h_ae_nonsingular
    have ht_result : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 ≤ 1 / S := by
      have e : (S ^ 3 + 1 + S ^ 2) * (S⁻¹ ^ 9 / 2 + S⁻¹ ^ 9 / 2) + S⁻¹ ^ 2 =
          S⁻¹ ^ 6 + S⁻¹ ^ 9 + S⁻¹ ^ 7 + S⁻¹ ^ 2 := by field_simp; ring
      rw [e]
      have height_of_finite_family_nonneg : 0 < S⁻¹ := inv_pos.2 hS0
      have main_hypothesis_bundle_instance : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
      have p2 : S⁻¹ ^ 2 ≤ S⁻¹ * (1 / 100) := by rw [pow_two]; exact mul_le_mul_of_nonneg_left main_hypothesis_bundle_instance height_of_finite_family_nonneg.le
      have hecke_Hv_satisfies_condition : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)
      have prime_bound_3 : S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)
      have lower_bound_9 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)
      rw [one_div]; linarith
    linarith
  · intro P hP E hE
    beta_reduce
    have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
    have hSp : P ∈ w.multiplicative_submultiplicative := hreg.2.1 hP
    obtain ⟨hst, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hnl, -⟩ := ha.2.2 P hP
    have h4 := hfy P hP E hE
    have unitary_inverse_product : w.omega_is_good.cone_module_from_family P n (a P) E = (w.core P).core_morphism_map (Cone.cone_module_from_family (w.sys P h7) n (a P) fun o α => E α o) :=
      w.omega_is_good.evaluation_decomposition_via_core h7 n (a P) E
    by_cases hq : Q P
    · rw [if_pos hq, add_zero]
      have h_kernel_cond : ∀ α i μ, a P α i μ ≤ S.toNNReal := fun α i μ =>
        (Real.le_toNNReal_iff_coe_le (by linarith)).2 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure α i μ)
      have g_nonzero_tau : 0 ≤ delta_i S := by unfold delta_i; positivity
      have hτ1 : delta_i S ≤ 1 / 4 := by
        have : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
        have : delta_i S ≤ S⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
        linarith
      set xa := Cone.cone_module_from_family (w.sys P h7) n (a P) fun o α => E α o with hxa
      have h3 : dist xa (preserves_truncation algebraic_closure_rationals xa) ≤
          4 * (S.toNNReal : ℝ) * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * delta_i S) (n * Real.log ((P : ℕ) : ℝ)) :=
        additive_combinatorics_sieve.Field.field_galois_approximation.cone_evaluation_distance_bound (w.sys P h7) w hst h_kernel_cond ha.1 g_nonzero_tau hτ1 hE
      have h1 := hq xa
      rw [unitary_inverse_product] at h4
      have hk : 4 * (S.toNNReal : ℝ) * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * delta_i S) (n * Real.log ((P : ℕ) : ℝ)) ≤
          S⁻¹ ^ 4 := by
        rw [Real.coe_toNNReal _ (by linarith)]
        have h_nonneg_expression : 0 ≤ sqrt_three_tau_power_plus_tau_h (2 * delta_i S) (n * Real.log ((P : ℕ) : ℝ)) := Real.sqrt_nonneg _
        have quadratic_form_real_part_nonnegativity : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
        calc 4 * S * Fintype.card σ * sqrt_three_tau_power_plus_tau_h (2 * delta_i S) (n * Real.log ((P : ℕ) : ℝ))
            ≤ 4 * S * S * sqrt_three_tau_power_plus_tau_h (2 * delta_i S) (n * Real.log ((P : ℕ) : ℝ)) := by gcongr; exact ha.2.1
          _ ≤ S⁻¹ ^ 4 := cubic_quartic_inequality hS (by positivity) (by linarith) quadratic_form_real_part_nonnegativity hnl
      have implies_euclidean_plane := algebraic_inequality_with_large_S hS n_at_least_20 hk
      rw [unitary_inverse_product]
      calc dist (w.truncated_composition_in_kernel P u) ((w.core P).core_morphism_map xa)
          ≤ dist (w.truncated_composition_in_kernel P u) ((w.core P).core_morphism_map (preserves_truncation algebraic_closure_rationals xa)) +
              dist ((w.core P).core_morphism_map (preserves_truncation algebraic_closure_rationals xa)) ((w.core P).core_morphism_map xa) := dist_triangle _ _ _
        _ = dist (w.truncated_composition_in_kernel P u) ((w.core P).core_morphism_map (preserves_truncation algebraic_closure_rationals xa)) + dist xa (preserves_truncation algebraic_closure_rationals xa) := by
            rw [(w.core P).core_map_is_isometry.dist_eq, dist_comm xa]
        _ ≤ f P + S⁻¹ ^ 2 := by linarith
    · rw [if_neg hq]
      have hu1 : p_adic_norm_formula (w.truncated_composition_in_kernel P u) ≤ S ^ 3 + 1 := by
        unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
        rw [dif_pos hSp, (w.tomasking_structure.map_preserves_lattice_configuration_box_element_3 _ u).2]
        exact le_trans (hu.range.ball_bounds w.W.mass).1 (by linarith)
      have hm := w.fiber_size_bound ha hP hE.1
      have hd : dist (w.truncated_composition_in_kernel P u) (w.omega_is_good.cone_module_from_family P n (a P) E) ≤ p_adic_norm_formula (w.truncated_composition_in_kernel P u) + p_adic_norm_formula (w.omega_is_good.cone_module_from_family P n (a P) E) := by
        have key : ∀ x z : (w.A.res P).M.F, dist x z ≤ p_adic_norm_formula x + p_adic_norm_formula z := fun x z => by
          unfold p_adic_norm_formula
          exact le_trans (dist_triangle _ 0 _) (by rw [dist_comm (0 : (w.A.res P).M.F) z])
        exact key _ _
      have := rational_in_zmultiples_implies_zero P
      have : 0 ≤ S⁻¹ ^ 2 := by positivity
      linarith

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.drop {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hs : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.parameter_size_constraints_complexity_degree_bounds ω S n (Sum.elim q q')) {B e : ℝ} (hB : B ≤ 4 * G)
    (he : e ≤ 3) (h : w.compatibility_condition_extension_data_boundedness ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.compatibility_condition_extension_data_boundedness ω S n a β q (B + S ^ 30) (e + 1 / S) := by
  classical
  intro X hX
  have hS : 100 ≤ S := hreg.1.1
  obtain ⟨hst, hcard, hnl⟩ := hs
  have h_card_pos : (Fintype.card σ : ℝ) ≤ S := by
    refine le_trans ?_ hcard
    rw [Fintype.card_sum]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
  have h_bdd_coeff_cond : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a :=
    ⟨fun P hP => ⟨fun α => (hst P hP).1 (Sum.inl α), fun α m μ => (hst P hP).2 (Sum.inl α) m μ⟩, h_card_pos, hnl⟩
  have h_coeff_bounded : w.parameter_size_constraints_complexity_degree_bounds ω S n q := fun α => hq (Sum.inl α)
  obtain ⟨Y, hY, hYX⟩ := integer_module_rank_bound ((α : σ') → uniform_ball w.D (q' α)) hX.1
  set witt_vec_fn : (γ : σ ⊕ σ') → saturation_set → uniform_ball w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => saturation_set → uniform_ball w.D (Sum.elim q q' γ)) (fun α => X α) (fun α o => Y o α) γ with witt_vector_exists
  have hU : proper_analytic_action_data fun o γ => witt_vec_fn γ o := by
    have := independent_family_measure.equiv_preserves_valid_config (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => uniform_ball w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have left_kernel_of_one_minus_eps := h witt_vec_fn hU
  set V : σ → saturation_set → 𝓞 L := fun α o => inv_apply_2 (w.ext_galois_basis β) (X α o) with hV
  set V' : σ' → saturation_set → 𝓞 L := fun α o => inv_apply_2 (w.ext_galois_basis β) (Y o α) with hV'
  have h_exp_v_ge_one : (fun γ o => inv_apply_2 (w.ext_galois_basis β) (witt_vec_fn γ o)) = Sum.elim V V' := by
    funext γ
    cases γ <;> rfl
  have submodule_setup : (fun γ => w.twisted_module_map β (witt_vec_fn γ)) = Sum.elim V V' := h_exp_v_ge_one
  rw [h_exp_v_ge_one] at left_kernel_of_one_minus_eps
  have htJ : w.chain_and_tails_property ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim V V') := by
    have := additive_combinatorics_sieve.Field.field_galois_approximation.field_ext_transfer_bound w (β := β) (by linarith) hreg.2.1 ⟨hst, hcard, hnl⟩ hq hU
    rwa [submodule_setup] at this
  have htA : w.chain_and_tails_property ω S n a V := additive_combinatorics_sieve.Field.field_galois_approximation.field_ext_transfer_bound w (β := β) (by linarith) hreg.2.1 h_bdd_coeff_cond h_coeff_bounded hX
  refine main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.drop hreg htJ htA ?_ hB he left_kernel_of_one_minus_eps
  intro P hP
  have hSp : P ∈ w.multiplicative_submultiplicative := hreg.2.1 hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_good_regime : ∀ γ, 4 * ((((P : ℕ) ^ n : ℕ)) : ℝ) * S ^ 20 ≤ Sum.elim q q' γ := fun γ => by
    push_cast; exact (hq γ).2 P hP
  have hm : ∀ γ, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ => by
    have h1 := h_good_regime γ
    have h_pow_le_pow_30 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have h0 : (0 : ℝ) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show ((((P : ℕ) ^ n : ℕ)) : ℝ) ≤ Sum.elim q q' γ by nlinarith)
  obtain ⟨Θ, h_theta_factorization, mul_le_mul_right_3, h_n_le_theta, E, Q, dec, -, h_frobenius_defect_eq, h_adjoin_le_q, h_indep_set, h_pr_eq⟩ :=
    additive_combinatorics_sieve.Field.field_galois_approximation.field_ext_pigeonhole_decoding w (β := β) hX hY.1 hYX.symm hSp (n := n) fun α => hm (Sum.inl α)
  letI := h_theta_factorization
  letI := mul_le_mul_right_3
  letI := h_n_le_theta
  have den_inverse : proper_analytic_action_data fun o α => E α o := pair_uniformity_implies_first_component h_adjoin_le_q
  have y_independent : Indep (fun o α => Y o α) (pair_height_add (fun o α => X α o) (fun o α => E α o)) :=
    h_indep_set.symm.mono (fun o o' h => h) fun o o' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  obtain ⟨tiling_type, h_eigenvalue_decomp, h_eigenvalue_cond, h_eigenvalue_component, E', Q', eigenvalue_2_decomposition_partial, -, residue_map_decomp, eigenvalue_bound, h_indep_9, pr_eq_all⟩ :=
    additive_combinatorics_sieve.Field.field_galois_approximation.field_ext_pigeonhole_decoding w (β := β) (X := fun α o => Y o α) hY (hX.1.pair_height_add den_inverse.1) y_independent hSp (n := n)
      fun α => hm (Sum.inr α)
  letI := h_eigenvalue_decomp
  letI := h_eigenvalue_cond
  letI := h_eigenvalue_component
  have h_proper_action : proper_analytic_action_data fun o α => E' α o := pair_uniformity_implies_first_component eigenvalue_bound
  have h_measurable_18 : measurable_wrt (fun o α => E' α o)
      (fun o => ((fun α => Y o α), (fun α => E' α o), (fun α => Q' α o))) := fun o o' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  have h_mem_span_2 : Indep (fun o α => E α o) (fun o α => E' α o) :=
    (h_indep_9.mono h_measurable_18 fun o o' h => congrArg Prod.snd h).symm
  refine ⟨E, E', ⟨sum_elim_of_independent_uniform_families den_inverse h_proper_action h_mem_span_2, ?_⟩, ?_⟩
  · rintro (α | α)
    · refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 (B := fun o => X α o ≠ dec α (E α o, Q α o)) fun o ho heq => ho ?_)
        ((h_pr_eq α).trans (ratio_bound_by_density_function hS (h_good_regime (Sum.inl α))))
      show E α o = w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (X α o))
      rw [heq, h_frobenius_defect_eq]
    · refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 (B := fun o => Y o α ≠ eigenvalue_2_decomposition_partial α (E' α o, Q' α o)) fun o ho heq => ho ?_)
        ((pr_eq_all α).trans (ratio_bound_by_density_function hS (h_good_regime (Sum.inr α))))
      show E' α o = w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (Y o α))
      rw [heq, residue_map_decomp]
  · refine h_indep_9.mono h_measurable_18 fun o o' h => ?_
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    funext α
    show inv_apply_2 (w.ext_galois_basis β) (X α o) = inv_apply_2 (w.ext_galois_basis β) (X α o')
    rw [congrFun h.1 α]

end additive_combinatorics_sieve.Field.field_galois_approximation
