module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidim_sieve_data
public import Proofs.sieve_reindex_partition
public import Proofs.partition_equidistribution
public import Proofs.box_projection_surjective
public import Proofs.outer_measure_shift
public import Proofs.modular_decay_bound
public import Proofs.entropy_bound_transform
public import Proofs.additive_sieve_properties
public import Proofs.pairwise_independence_sum
public import Proofs.coboundary_entropy
public import Proofs.measurable_partition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_measure_decay_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

private theorem shifted_pairing_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (e : root_continuity_and_factorization Unit Empty (Fin 2)) (P : Nat.Primes) (n : ℕ)
    (st : Fin 2 → ℕ → ℝ → ℝ≥0) (s : ℕ → ℝ → ℝ≥0) (hst : ∀ α, decreasing_truncated_sequence_prop n (st α)) (hs : decreasing_truncated_sequence_prop n s)
    (hle : ∀ α j μ, st α j μ ≤ s j μ) (u : ℤ) (E : Fin 2 → product_finite_type → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable fun ω α => E α ω) {Γ : Type} (V : product_finite_type → Γ) (hV : Loc V) :
    inner_product_form (w.parallel_set P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
                        w.parallel_set P n (st (e.lo ())) (E (e.lo ()))) (kernel_quotient_path_construction (w.A.res P) V) ≤
      inner_product_form (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P n s (E α)) (kernel_quotient_path_construction (w.A.res P) V) := by
  have kernel_nonzero_2 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset (Fin 2)) = {e.up (), e.lo ()} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with ⟨⟨⟩, i⟩ | y
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact y.elim
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, h7, ↓reduceDIte]
    rw [← entropy_decomposition_determinant.probabilistic_independence_bounds.Core.additive_probabilistic_independence_bounds, ← additive_combinatorics_sieve.Core.core_linear_map, ← entropy_decomposition_determinant.probabilistic_independence_bounds.Core.localized_construction (w.core P) hV,
      ((w.core P).embedding_preserves_gram_and_norm _ _).1, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
    have key := spectral_character_approximation.jacobian_chart_compatibility_lifting.matrix_transform_entropy_bound (w.sys P h7) (n := n) hst hs hle
      (Matrix.transvection (e.up ()) (e.lo ()) u)
      (by rw [Matrix.det_transvection_of_ne _ _ kernel_nonzero_2]; simp) hE hV
    refine le_of_eq_of_le ?_ key
    congr 1
    simp only [additive_combinatorics_sieve.Cone.cone_module_from_family]
    rw [huniv, entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.finset_sum_pair kernel_nonzero_2]
    congr 2
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at kernel_nonzero_2 ⊢
      generalize e.lo () = b at kernel_nonzero_2 ⊢
      fin_cases a <;> fin_cases b <;> simp at kernel_nonzero_2 ⊢ <;> ring
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at kernel_nonzero_2 ⊢
      generalize e.lo () = b at kernel_nonzero_2 ⊢
      fin_cases a <;> fin_cases b <;> simp at kernel_nonzero_2 ⊢
  · simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, h7, ↓reduceDIte]
    rw [huniv, entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.finset_sum_pair kernel_nonzero_2]

private theorem satisfies_sieve_measure_decay_bounds (g : Parameters) {m n : ℕ} (hm : m ≤ n) (l L : ℕ) :
    decreasing_truncated_sequence_prop n (partition_equidistribution.neighborhood_measure_from_union g m l L) := by
  have hI : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.pairing_map i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold partition_equidistribution.neighborhood_measure_from_union additive_combinatorics_sieve.sigma_reindexed_sum
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold partition_equidistribution.neighborhood_measure_from_union additive_combinatorics_sieve.sigma_reindexed_sum
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    · simp
  · unfold partition_equidistribution.neighborhood_measure_from_union additive_combinatorics_sieve.sigma_reindexed_sum
    by_cases h : j + 1 < m
    · simp only [h, (by omega : j < m), ↓reduceIte]
      exact le_rfl
    · simp only [h, ↓reduceIte]
      exact zero_le
  · have hjm : ¬ j < m := by omega
    unfold partition_equidistribution.neighborhood_measure_from_union    additive_combinatorics_sieve.sigma_reindexed_sum
    simp [hjm]

private theorem st_bounded_by {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {Pl h_pl_type σ : Type} [Fintype σ]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ}
    (hC : sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H) (α : σ) (j : ℕ) (μ : ℝ) :
    st α j μ ≤ partition_equidistribution.neighborhood_measure_from_union g m l L j μ := by
  by_cases h0 : st α j μ = 0
  · rw [h0]
    exact zero_le
  obtain ⟨i, hi, hμ⟩ := hC.supp α j μ h0
  have hj : j < m := by
    by_contra hj
    exact h0 (by rw [(hC.iterative_join α).2.2.2 j (by omega)]; rfl)
  unfold partition_equidistribution.neighborhood_measure_from_union additive_combinatorics_sieve.sigma_reindexed_sum
  have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.pairing_map i := Set.mem_biUnion (s := (Finset.Ico l (l + L) : Set ℕ)) hi hμ
  simp only [hj, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply]
  exact hC.le_one α j μ

private theorem main_decay_estimate_sieve_measure_decay_bounds (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (e : root_continuity_and_factorization Unit Empty (Fin 2))
      (st : Fin 2 → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : Fin 2 → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
        inner_product_form ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)))
          (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨large_bound_formula, hK⟩ := partition_equidistribution.main_approximation_bound_partition_equidistribution hS (c₁ + 1)
  obtain ⟨nat_matrix_to_real, h_nonvanishing_frame⟩ := outer_measure_and_shift_bounds.main_approximation_existence_outer_measure_and_shift_bounds (c₁ + 4)
  refine ⟨max large_bound_formula nat_matrix_to_real, ?_⟩
  intro c hc w sc g hR hG e st m l L q₀ N Q _ _ H hC J u hu B' Z h_omega_bound_2
  have h_alg_map_in_e : large_bound_formula ≤ c := le_trans (le_max_left _ _) hc
  have hcR : nat_matrix_to_real ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hβ
  have hV : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (box_pair_to_product_map (Q := Q) (N := N)) _ h_omega_bound_2
  have sieve_nonzero_cond : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.j_n_bound ()
    have h1 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ valuation_subring_integral.le (by nlinarith) c
    have h_alg_indep_apply : 0 ≤ H := le_trans zero_le_one hC.H_at_least_one
    have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h_alg_indep_apply) h_log_height_nonneg_2
      _ ≤ Q (e.up ()) := h
  have hcard : (Fintype.card (Fin 2) : ℝ) ≤ 2 := by simp
  obtain ⟨-, h_intro_56⟩ := h_nonvanishing_frame c hcR e J hC.H_at_least_one hu sieve_nonzero_cond hR.1.1 _ hV
  have hB' : uniform_random_variable B' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_omega_bound_2).1
  have h_red : ∀ P : Nat.Primes, norm_from_origin (kernel_quotient_path_construction (w.A.res P) B') ≤ sc.T := by
    intro P
    have hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H B' ≤ sc.T ^ 2 := by
      rw [entropy_eq_log_card_uniform hB', Fintype.card_pi]
      simp only [ZMod.card]
      rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
      calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Fin 2, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_q_bound_4 α
        _ = 2 * (sc.T / 100) := by simp
        _ ≤ sc.T ^ 2 := by nlinarith
    have h2 := norm_sq_W_eq_H (W := w.A.res P) hB'.1
    nlinarith [norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction (w.A.res P) B')]
  refine (hK c h_alg_map_in_e w sc g hR hG m l L q₀ N Q hC.prime hC.prime_norm_leq_threshold hC.weight_formula_mid_range hC.exp_ceil_log_over_eta_bound hC.depth hC.n_at_least_eight
    hC.q_lower_bound hC.log_q_bound_4 hC.q_lower_bound_4 hcard B' Z h_omega_bound_2 _ ((sc.T ^ (c₁ + 1))⁻¹) (by positivity) ?_).trans ?_
  · refine additive_combinatorics_sieve.prime_weight_structure.weight_exception_sum_bound.mono sc.ω h_intro_56 ?_ ?_
    · have h4 : (4 : ℝ) ≤ sc.T ^ (c₁ + 4) := le_trans (by linarith) (le_self_pow₀ analytic_approx (by omega))
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    · intro P _ hP E hE hpr
      obtain ⟨hd, -⟩ := hP E ⟨hE, hpr⟩
      have hmono := shifted_pairing_bound w e P sc.n st (partition_equidistribution.neighborhood_measure_from_union g m l L) (fun α => (J α).iterative_join)
        (satisfies_sieve_measure_decay_bounds g hC.depth l L) (st_bounded_by hC) u E hE B' hB'.1
      set F := kernel_quotient_path_construction (w.A.res P) B'
      set y := w.parallel_set P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
        E (e.lo ()) ω) ⊞₂ w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ()))
      set x := w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y fun o => zmod_shift_add (B' o) (Z o))
      have hlip : inner_product_form x F ≤ inner_product_form y F + norm_from_origin F * dist x y := by
        have h := cross_inner_product_approx F x y
        rw [inner_symm_normed_cone_structure F x, inner_symm_normed_cone_structure F y] at h
        linarith [(abs_le.1 h).2]
      have H_product_rule : norm_from_origin F * dist x y ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
        mul_le_mul (h_red P) hd dist_nonneg valuation_subring_integral.le
      have hnum : sc.T * (sc.T ^ (c₁ + 4))⁻¹ ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
        have hp : sc.T ^ (c₁ + 4) = sc.T ^ (c₁ + 1) * sc.T * sc.T ^ 2 := by ring
        have iterated_tower_bounds_2 : 1 ≤ sc.T ^ 2 := one_le_pow₀ analytic_approx
        have hA : 0 < sc.T ^ (c₁ + 1) := by positivity
        rw [hp, mul_inv, mul_inv, ← mul_assoc]
        calc sc.T * ((sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹) * (sc.T ^ 2)⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * (sc.T ^ 2)⁻¹ := by
              field_simp
          _ ≤ (sc.T ^ (c₁ + 1))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ iterated_tower_bounds_2) (inv_nonneg.2 hA.le)
          _ = (sc.T ^ (c₁ + 1))⁻¹ := mul_one _
      linarith
  · have hp : sc.T ^ (c₁ + 1) = sc.T ^ c₁ * sc.T := pow_succ _ _
    have hA : 0 < sc.T ^ c₁ := by positivity
    rw [hp, mul_inv]
    have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ valuation_subring_integral]; linarith
    nlinarith [inv_pos.2 hA]

theorem small_Y_bound (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) →
        inner_product_form ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)))
          (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, h₂⟩ := main_decay_estimate_sieve_measure_decay_bounds hS (c₁ + 2)
  obtain ⟨c₃, h₃⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.modular_decay_bound hS (c₁ + 2)
  refine ⟨max (max c₂ c₃) 10, ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z h_omega_bound_2
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have c1_nonneg : 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  rw [spectral_character_approximation.measurable_counting_partition.counting_expansion_by_partition e _ u B' Z h_omega_bound_2]
  have hP : ∀ π : Pl, inner_product_form ((lift_zmod_to_box partition_equidistribution.unit_empty_equiv_fin_two (fun i => (J (partition_equidistribution.index_pair_from_pi e π i)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y
          (fun o => zmod_shift_add (fun i => B' o (partition_equidistribution.index_pair_from_pi e π i)) (fun i => Z o (partition_equidistribution.index_pair_from_pi e π i))))
          (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o i => B' o (partition_equidistribution.index_pair_from_pi e π i)) ≤ (sc.T ^ (c₁ + 2))⁻¹ := fun π =>
    h₂ c hc₂ w sc g hR hG partition_equidistribution.unit_empty_equiv_fin_two (fun i => st (partition_equidistribution.index_pair_from_pi e π i)) m l L q₀
      (fun i => N (partition_equidistribution.index_pair_from_pi e π i)) (fun i => Q (partition_equidistribution.index_pair_from_pi e π i)) H
      (partition_equidistribution.reindex_sieve_property e hC π) (fun i => J (partition_equidistribution.index_pair_from_pi e π i)) u hu _ _
      (partition_equidistribution.partition_preserves_property e h_omega_bound_2 π)
  have hI : ∀ i : h_pl_type, inner_product_form ((J (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => zmod_shift_add (B' o) (Z o) (e (Sum.inr i))))
          (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B' o (e (Sum.inr i))) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    set α := e (Sum.inr i) with hα
    have h_lift_preserves_pair : uniform_random_variable (shifted_pair (fun o => B' o α) (fun o => Z o α)) := by
      let φ : (Box Q × Box N) →+ ZMod (Q α) × ZMod (N α) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α).prodMap (Pi.evalAddMonoidHom (fun β => ZMod (N β)) α)
      have hφ : Function.Surjective φ := fun y =>
        ⟨(Pi.single α y.1, Pi.single α y.2), by simp [φ]⟩
      exact matrix_word_data.composition_preserves_property_predicate_height_bounds (partition_equidistribution.surjective_product_map_surjective φ hφ) _ h_omega_bound_2
    have aeval_ne_zero_2 : (N α : ℝ) * sc.T ^ 10 ≤ Q α := by
      refine le_trans ?_ (hC.q_lower_bound α)
      gcongr
    have h_log_eq : Real.log (Q α) ≤ sc.T / 2 := by
      have := hC.log_q_bound_4 α
      linarith
    have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hR.2.2.2.1
    have g3_exists : (g.β * sc.T) ^ c₃ ≤ sc.G :=
      le_trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ analytic_approx) hc₃) hG
    have hN₃ : (q₀ : ℝ) ^ m * sc.T ^ c₃ ≤ N α :=
      le_trans (by gcongr) (hC.n_at_least_eight α)
    have h := h₃ w sc g (main_hypothesis_bundle_main_sieve_estimate.mono hc₃ hR) g3_exists q₀ hC.prime hC.prime_norm_leq_threshold l L hC.weight_formula_mid_range hC.exp_ceil_log_over_eta_bound (st α) m
      hC.depth (hC.iterative_join α) (hC.le_one α) (hC.tiles α) (hC.supp α) (N α) hN₃ (Q α) aeval_ne_zero_2 h_log_eq (J α)
      (fun o => B' o α) (fun o => Z o α) h_lift_preserves_pair
    have hY : (fun o => zmod_shift_add (B' o) (Z o) α) = shift_label (fun o => B' o α) (lift_vec_to_O fun o => Z o α) := by
      funext o
      simp [zmod_shift_add, shift_label, lift_vec_to_O]
    rw [hY]
    exact h
  have h_conj_apply : (Fintype.card Pl : ℝ) * 2 + Fintype.card h_pl_type = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have threshold_x : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hsP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hP π
  have h_sym_in_implies := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hI i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsP h_sym_in_implies
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e2] at hsP h_sym_in_implies
  have hPl : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
  have card_nonneg : (0 : ℝ) ≤ Fintype.card h_pl_type := Nat.cast_nonneg _
  have hsum : ((Fintype.card Pl : ℝ) + Fintype.card h_pl_type) ≤ sc.T := by linarith
  have h_indep_family_2 : ((Fintype.card Pl : ℝ) + Fintype.card h_pl_type) * (a * sc.T⁻¹ * sc.T⁻¹) ≤ a * sc.T⁻¹ := by
    calc ((Fintype.card Pl : ℝ) + Fintype.card h_pl_type) * (a * sc.T⁻¹ * sc.T⁻¹)
        ≤ sc.T * (a * sc.T⁻¹ * sc.T⁻¹) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have hTi : a * sc.T⁻¹ ≤ a := by
    have : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ analytic_approx
    nlinarith
  nlinarith

end spectral_character_approximation.global_zeta_properties.sieve_measure_decay_bounds
