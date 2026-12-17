module

public import Proofs.spectral_frame_parameters
public import Proofs.sieve_entropy_bound
public import Proofs.large_sieve_inequality_3
public import Proofs.orthogonal_update_property
public import Proofs.finite_sum_convex_fubini
public import Proofs.pl_preserves_distance
public import Proofs.additive_sieve_properties
public import Proofs.fiber_cardinality_sieve
public import Proofs.coboundary_entropy
public import Proofs.pairwise_independence_sum
public import Proofs.integral_element_isometry
public import Proofs.weighted_sum_bounds
public import Proofs.continuous_lub_embedding_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_error_bounds.triple_map_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def prod_forall_equiv_forall_prod_triple_map_approximation {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

def zmod_fin_to_triple {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

theorem triple_map_preserves_property_triple_map_approximation (Ω : σ → ℕ) (P : ℕ) {E : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : uniform_random_variable E) : mutually_independent fun α ω => zmod_fin_to_triple Ω P α (E ω) := by
  have h1 : uniform_random_variable fun ω α => ((E ω).1 α, (E ω).2 α) := independent_family_measure.indep_equiv_map hE (prod_forall_equiv_forall_prod_triple_map_approximation _ _)
  have h2 : mutually_independent fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((indep_pi_iff (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact injective_map_composition h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

theorem measure_bound_triple_map (A : matroid_structure_entropy_decomposition_determinant_3) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    eqv_and_measurable_structure (fun E : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      additive_combinatorics_sieve.matrix_patch A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => zmod_fin_to_triple Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => zmod_fin_to_triple Ω P α (E ω) := fun α => hE.1.comp (zmod_fin_to_triple Ω P α)
    unfold additive_combinatorics_sieve.matrix_patch
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [smul_comm g (s α), W_equivariance g (hL α)]
    rfl
  · exact zero_implies_vanishing_under_hypothesis A.prod (loc_construction_vanishes (fun α => hE.1.comp (zmod_fin_to_triple Ω P α)) s)

theorem entropy_bound_triple_map (A : matroid_structure_entropy_decomposition_determinant_3) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : product_finite_type → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : uniform_random_variable E) :
    field_surj_onto A (additive_combinatorics_sieve.matrix_patch A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => zmod_fin_to_triple Ω P α (E ω)) s) :=
  weighted_sum_pair_decomposition.weighted_sum_property_preservation _ (triple_map_preserves_property_triple_map_approximation Ω P hE) s

theorem sum_swap_sigma_finite (w : main_construction_data_additive_combinatorics_sieve) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, product_finite_type → Γ k} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).step_mean = 0 ∧ stabilizer_of_coloring (Z k) (u k)) :
    span_of_finset_pairwise Finset.univ u = span_of_finset_pairwise Finset.univ fun i => span_of_finset_pairwise Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family one_point_weighted_sum_probabilistic_independence_bounds (x := u) fun k => ⟨zero_implies_vanishing_under_hypothesis w.A.prod (hu k).1, (hu k).2⟩
  exact finite_sum_fubini hK u hmem


theorem main_approximation_theorem_triple_map_approximation (hH : uniform_nonempty_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → CoefficientData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).morphism_structure (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join) (R D ε' ζ : ℝ), 1 ≤ R →
      (∀ X : ∀ α, product_finite_type → ZMod (q α), uniform_random_variable (fun ω α => X α ω) →
        ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (w.multi_sieve_apply J X) ≤ ε') →
      (∀ X : ∀ α, product_finite_type → ZMod (q α), uniform_random_variable (fun ω α => X α ω) → norm_from_origin (w.multi_sieve_apply J X) ≤ ζ) →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (minkowski_construction : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ minkowski_construction P) →
      (∀ P, 0 ≤ minkowski_construction P) → (∀ P, minkowski_construction P ≤ g.β * sc.T) →
    ∀ (N : ℕ), 1 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
    ∀ ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).base_point (span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)))) →
    ∃ y : w.A.M.F, IsRat w.d y (2 * (N * (R + 2)))
        (N * D + N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)) ∧
      dist y (w.multi_sieve_apply (fun k : σ × Fin N => J k.1) X) ≤ √N * ε' + 4 * N * δ ∧
      w.d.corrected_integral_def ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (∑ α, ((S α).defect_term (hi α) (s α P) P - g.β / (2 * sc.T)) -
            ε' * (10 * minkowski_construction P * √(Fintype.card σ * z))) -
          (√N * (ζ + ε') + 16 * N ^ 2 * δ) * (10 * minkowski_construction P * √(Fintype.card σ * z))) +
        N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) := by
  obtain ⟨c₀, h_intro_4⟩ := main_existence_theorem_additive_combinatorics_sieve_2 hH (rel_update hH)
  refine ⟨c₀, ?_⟩
  intro w hI sc g sieve_card_bound σ _ _ threshold_x S h_finite_4 hi h_remaining_16 q _ z hq hqz hypothesis_z J R D ε' ζ hR1 h_final_bound_6 hζ Ω witt_map_in_graded_ideal hypothesis_var h_aeval_zero_3
    Ps p_condition s minkowski_construction hs b_mem_m h_sqrt_nonneg_10 h_sm_le_beta_sct N hN1 δ hδ hδ1 X hU ν hνs h_pos_pow
  have h_val_bound_4 : ∀ α, Real.log (((fun _ : σ => (1 : ℕ)) α : ℕ) : ℝ) ≤ z := by
    intro α
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    simp only [Nat.cast_one, Real.log_one]
    exact le_trans (Real.log_nonneg integral_valued_implies_bounded_denominator) (hqz α)
  let param_index_for_constant : (product_finite_type → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.multi_sieve_apply J fun α ω => E ω α
  let tt : Nat.Primes → (product_finite_type → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) → w.A.M.F := fun P E =>
    additive_combinatorics_sieve.matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => zmod_fin_to_triple (v := fun _ => 1) Ω (P : ℕ) α (E ω))
      fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).defect_term (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * minkowski_construction P * Real.sqrt (Fintype.card σ * z)
  have v_le_bound_expr : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (product_finite_type → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, uniform_random_variable G → (r G).step_mean = 0) ∧ (P ∈ Ps → ∀ (E : product_finite_type → ∀ α, ZMod (q α))
        (E' : product_finite_type → ∀ _ : σ, Fin 1) (G : product_finite_type → Θ), uniform_random_variable (shifted_pair (shifted_pair E E') G) →
        γ P ≤ (w.A.pl P).b (param_index_for_constant E) ((w.A.pl P).base_point (tt P (shifted_pair E E') ⊞₂ r G)) ∧
        norm_from_origin (tt P (shifted_pair E E') ⊞₂ r G) ≤ ϱ P ∧ norm_from_origin (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, r, hr, hr0, hm⟩ := h_intro_4 w sc g sieve_card_bound σ threshold_x S h_finite_4 hi h_remaining_16 q z hq hqz hypothesis_z J Ω witt_map_in_graded_ideal
        hypothesis_var h_aeval_zero_3 P (p_condition P hP) (fun α => s α P) (minkowski_construction P) (fun α => hs α P) (fun α => b_mem_m α P) (h_sqrt_nonneg_10 P)
        (h_sm_le_beta_sct P) (fun _ => 1) h_val_bound_4
      exact ⟨Θ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith [sc.sc_T_lower_bound]
      obtain ⟨Θ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, r, hr, hr0, -⟩ := h_intro_4 w sc g sieve_card_bound σ threshold_x S h_finite_4 hi h_remaining_16 q z hq hqz hypothesis_z J Ω witt_map_in_graded_ideal
        hypothesis_var h_aeval_zero_3 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (minkowski_construction P) (fun α => hs α P) (fun α => b_mem_m α P)
        (h_sqrt_nonneg_10 P) (h_sm_le_beta_sct P) (fun _ => 1) h_val_bound_4
      exact ⟨Θ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ residue_field_alg_inst iN r hr hr0 hm using v_le_bound_expr
  let _ : ∀ P, Fintype (Θ P) := residue_field_alg_inst
  have _ : ∀ P, Nonempty (Θ P) := iN
  let is_bounded_element_bounded_integer_matrix_constructions : Fin N → product_finite_type → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let h_matrix_map : Fin N → product_finite_type → ∀ _ : σ, Fin 1 := fun _ _ _ => 0
  let denominator_bound_bound_expression_positivity : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) :=
    { toFun := fun f i => (fun α => f (α, i), fun _ => 0)
      invFun := fun F k => (F k.2).1 k.1
      left_inv := fun _ => rfl
      right_inv := fun F => funext fun i => Prod.ext rfl (funext fun _ => Subsingleton.elim _ _) }
  have hUs : uniform_random_variable fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω) := independent_family_measure.indep_equiv_map hU denominator_bound_bound_expression_positivity
  have h_upper_bound_7 := (indep_pi_iff (E := fun k ω => X k ω)).mp hU
  have four_k_eq : ∀ k, uniform_random_variable (X k) := h_upper_bound_7.1
  have norm_sq_eq_3 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).base_point (span_of_finset_pairwise Finset.univ fun i => tt P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i))) := by
    intro P hP
    have hreg := sum_swap_sigma_finite w h_upper_bound_7.2 (fun k : σ × Fin N => (s k.1 P).toNNReal •
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) fun k =>
        ⟨((to_is_integral (A := w.A) ((h_upper_bound_7.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).smul _).F_map_mean_zero,
        (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((W_Z_satisfies_predicate ((h_upper_bound_7.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).mono fun ω ω' e =>
            congrArg (fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1)) e)⟩
    have opaque_X_property_from_group_data : ∀ i, (span_of_finset_pairwise Finset.univ fun α => (s α P).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => (((X (α, i) ω).val : ZMod (P : ℕ)), (X (α, i) ω).val / Ω α))) =
        tt P (shifted_pair (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) := by
      intro i
      show _ = span_of_finset_pairwise Finset.univ fun α => (s α P).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => zmod_fin_to_triple (v := fun _ => 1) Ω (P : ℕ) α (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω))
      congr 1
      funext α
      congr 1
      apply W_eq_of_mutual_equiv
      all_goals intro ω ω' e
      all_goals first
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.2.1) e
           exact Prod.ext e1 e2)
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.2) e
           exact Prod.ext e1 (Prod.ext e2 (Subsingleton.elim _ _)))
    rw [h_pos_pow P hP, hreg]
    congr 1
    exact congrArg (span_of_finset_pairwise Finset.univ) (funext opaque_X_property_from_group_data)
  have h_build_mf_eq : w.multi_sieve_apply (fun k : σ × Fin N => J k.1) X = span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i) :=
    sum_swap_sigma_finite w h_upper_bound_7.2 _ fun k => ⟨(J k.1).mean (X k) (four_k_eq k), (J k.1).fix (X k) (four_k_eq k)⟩
  have h_diag_eq_pow : Eqv param_index_for_constant := by
    intro g' E hE
    show g' • span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((indep_pi_iff (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have h_ring_int_ne_zero : ∀ E, uniform_random_variable E → (param_index_for_constant E).step_mean = 0 := fun E hE =>
    w.sum_vanishes Finset.univ _ fun α _ => (J α).mean _ ((indep_pi_iff (E := fun α ω => E ω α)).mp hE |>.1 α)
  obtain ⟨y, hy1, hy2, h_recursion_snd⟩ := per_vertex_budget w hI Θ Ps param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero (R := R) (D := D) (ε' := ε') (ζ := ζ) (δ := δ)
    hR1 hδ hδ1 (fun E hE => h_final_bound_6 (fun α ω => E ω α) hE) (fun E hE => hζ (fun α ω => E ω α) hE) tt
    (fun P => measure_bound_triple_map w.A Ω P _) (fun P E hE => entropy_bound_triple_map w.A Ω P _ hE) r hr hr0 γ ϱ
    (fun P hP E E' G hG => (hm P hP E E' G hG).1) (fun P hP E E' G hG => (hm P hP E E' G hG).2) hN1 is_bounded_element_bounded_integer_matrix_constructions h_matrix_map
    hUs ν hνs norm_sq_eq_3
  refine ⟨y, hy1, ?_, h_recursion_snd⟩
  rw [h_build_mf_eq]
  exact hy2

end spectral_character_approximation.sieve_error_bounds.triple_map_approximation
