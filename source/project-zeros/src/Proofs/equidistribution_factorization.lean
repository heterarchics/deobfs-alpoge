module

public import Proofs.base_p_digit_decomp
public import Proofs.modular_correction_bijections
public import Proofs.modular_correction_bounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.equidistribution_and_measure_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

theorem card_eq_of_equivalence_relation {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (hZ' : uniform_random_variable Z') (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') [Nonempty Γ] : Fintype.card Γ = Fintype.card Δ := by
  obtain ⟨omega_singleton, -⟩ := one_point_weighted_sum_probabilistic_independence_bounds.surjective (Classical.arbitrary Γ)
  have e1 := one_point_weighted_sum_probabilistic_independence_bounds.2 (Z omega_singleton)
  have e2 := hZ'.2 (Z' omega_singleton)
  have ev : (fun ω => Z ω = Z omega_singleton) = fun ω => Z' ω = Z' omega_singleton := funext fun ω => propext (h ω omega_singleton)
  rw [ev, e2] at e1
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hΔ : (0 : ℝ) < Fintype.card Δ := by
    have : Nonempty Δ := ⟨Z' omega_singleton⟩
    exact_mod_cast Fintype.card_pos
  have := e1
  rw [one_div, one_div, inv_inj] at this
  exact_mod_cast this.symm

theorem equidistribution_from_cardinality {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : uniform_random_variable Z' := by
  classical
  let e := Fintype.equivOfCardEq hc
  refine uniform_random_variable.indep_respects_indistinguishability (independent_family_measure.indep_equiv_map one_point_weighted_sum_probabilistic_independence_bounds e) fun ω ω' => ?_
  rw [e.injective.eq_iff]
  exact h ω ω'

theorem product_measure_factorization {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L} {Γ : ℕ → Type}
    [∀ i, Fintype (Γ i)] (Y : ∀ i, product_finite_type → Γ i) {n : ℕ} (hU : uniform_random_variable fun ω (i : Fin n) => Y i ω)
    {𝒦 : Set E.w.W.M.F} (h : convex_hull_like_set 𝒦) (hm : ∀ i < n, kernel_quotient_path_construction E.w.W (Y i) ∈ 𝒦) :
    ∀ k ≤ n, kernel_quotient_path_construction E.w.W (fun ω (i : Fin k) => Y i ω) = span_of_finset_pairwise (Finset.range k) fun i => kernel_quotient_path_construction E.w.W (Y i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.range_zero, convex_finset_sum_and_digit_independence.finsum_empty_is_zero, ← W_const_eq_zero (W := E.w.W) ()]
    exact W_eq_of_mutual_equiv (fun _ _ _ => funext fun i => i.elim0) fun _ _ _ => rfl
  | succ k ih =>
    intro hk
    have main_result_q_submodule_and_formal_series : k < n := hk
    let a : Fin n := ⟨k, main_result_q_submodule_and_formal_series⟩
    have hs := independent_family_measure.indep_equiv_map hU (Equiv.piSplitAt a fun i : Fin n => Γ i)
    obtain ⟨-, -, hI⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := Y k) (E' := fun ω (j : {j : Fin n // j ≠ a}) => Y j ω)).1 hs
    have hI' : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (Y k) (fun ω (i : Fin k) => Y i ω) := by
      refine hI.mono (fun ω ω' e => e) fun ω ω' e => funext fun i => ?_
      have := congrFun e ⟨⟨i, by omega⟩, fun h' => by
        have := congrArg Fin.val h'
        simp [a] at this
        omega⟩
      exact this
    have nonvanishing_product_lambda_action_and_filtration : kernel_quotient_path_construction E.w.W (fun ω (i : Fin (k + 1)) => Y i ω) =
        kernel_quotient_path_construction E.w.W (shifted_pair (Y k) (fun ω (i : Fin k) => Y i ω)) := by
      refine W_eq_of_mutual_equiv (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · have e' : (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω') := e
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
        funext i
        obtain ⟨i, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := i
        rcases Nat.lt_succ_iff_lt_or_eq.1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi with hi | hi
        · exact congrFun e2 ⟨i, hi⟩
        · subst hi
          exact e1
      · show (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω')
        refine Prod.ext ?_ (funext fun i => ?_)
        · exact congrFun e ⟨k, by omega⟩
        · exact congrFun e ⟨i, by omega⟩
    rw [nonvanishing_product_lambda_action_and_filtration, (indep_pair_map_add_and_orthogonal hI').1, Finset.range_add_one, cone_weighted_sum_algebra.independent_sum_insert h Finset.notMem_range_self
      fun i hi => hm i (by simp at hi; omega), ih (by omega)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

theorem joint_measure_decomposition (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m)
    (hU : uniform_random_variable (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : measurable_wrt C (fun ω => (F.X.V ω, F.X.A ω)))
    (dvr_unique : measurable_wrt (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, convex_hull_like_set 𝒦 ∧ (∀ i < F.S.r, kernel_quotient_path_construction E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, kernel_quotient_path_construction E.w.W (F.X.H i) ∈ 𝒦) ∧ kernel_quotient_path_construction E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, kernel_quotient_path_construction E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = kernel_quotient_path_construction E.w.W (F.X.δ j) ⊞₂ kernel_quotient_path_construction E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, kernel_quotient_path_construction E.w.W (fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))) =
        span_of_finset_pairwise (Finset.range (j + 1)) (fun i => kernel_quotient_path_construction E.w.W (F.X.δ i)) ⊞₂
          (span_of_finset_pairwise (Finset.range F.S.r) (fun i => kernel_quotient_path_construction E.w.W (F.X.H i)) ⊞₂ kernel_quotient_path_construction E.w.W C) := by
  classical
  obtain ⟨ring_int_embedding, hr⟩ : ∃ ring_int_embedding, F.S.r = ring_int_embedding + 1 := ⟨F.S.r - 1, by have := F.S.h_r_ge_one_2; omega⟩
  have hj0 : ring_int_embedding < F.S.r := by omega
  have u1 : uniform_random_variable (fun ω => (F.X.lift_to_power (ring_int_embedding + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine equidistribution_from_cardinality (modular_action_structure.modular_frame_parameters.approximation_data_structure_inner_product_convergence.full_measurable F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [base_p_digit_decomposition.v_equiv_iff_divisibility, base_p_digit_decomposition.v_equiv_iff_divisibility]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have primrec_snd_unpair : uniform_random_variable (fun ω => ((fun i : Fin (ring_int_embedding + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine equidistribution_from_cardinality u1 (fun ω ω' => ⟨fun e => modular_action_structure.modular_frame_parameters.dense_data_structure.delta_to_v_bijection F.X ring_int_embedding hj0 ω ω' e,
      fun e => modular_action_structure.modular_frame_parameters.dense_data_structure.v_to_delta_bijection F.X ring_int_embedding hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have proper_analytic_data_23 : uniform_random_variable (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((indep_pair_iff_probabilistic_independence_bounds_3 (E := F.X.lift_to_power (ring_int_embedding + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have existence_of_differentiable_determinant_function : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.h_measurable_wrt_va F.X ω ω' e) (hC ω ω' e),
      fun e => dvr_unique ω ω' e⟩
  have hcard := card_eq_of_equivalence_relation proper_analytic_data_23 hU existence_of_differentiable_determinant_function
  have witt_vector_generator_root_height_bounds_3_2 : uniform_random_variable (fun ω => ((fun i : Fin (ring_int_embedding + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
    refine equidistribution_from_cardinality primrec_snd_unpair (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((existence_of_differentiable_determinant_function ω ω').1 e2)
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((existence_of_differentiable_determinant_function ω ω').2 e2)
    · simp only [Fintype.card_prod] at hcard ⊢
      rw [hcard]
  let Γ : Option (Fin (ring_int_embedding + 1) ⊕ Fin F.S.r) → Type := fun o => match o with
    | none => Fin m
    | some (Sum.inl _) => vec_mod_q E.w.D F.S.P
    | some (Sum.inr j) => vec_mod_q E.w.D (F.S.scaled_N_def j)
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (Fin m))
    | some (Sum.inl _) => inferInstanceAs (Fintype (vec_mod_q E.w.D F.S.P))
    | some (Sum.inr j) => inferInstanceAs (Fintype (vec_mod_q E.w.D (F.S.scaled_N_def j)))
  let X : ∀ o, product_finite_type → Γ o := fun o => match o with
    | none => C
    | some (Sum.inl i) => F.X.δ i
    | some (Sum.inr j) => F.X.H j
  let e2 : ((Fin (ring_int_embedding + 1) → vec_mod_q E.w.D F.S.P) × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.scaled_N_def j)) × Fin m) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.2
        | some (Sum.inl i) => t.1 i
        | some (Sum.inr j) => t.2.1 j
      invFun := fun g => (fun i => g (some (Sum.inl i)), fun j => g (some (Sum.inr j)), g none)
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | i | j <;> rfl }
  have hX : uniform_random_variable (fun ω o => X o ω) := by
    have h2 := independent_family_measure.indep_equiv_map witt_vector_generator_root_height_bounds_3_2 e2
    convert h2 using 1
    funext ω o
    rcases o with _ | i | j <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := span_decomposition_of_composed_maps.existence_of_compact_family_containing_spans (E := E) hX
  have h_triple_bound : ∀ i < ring_int_embedding + 1, kernel_quotient_path_construction E.w.W (F.X.δ i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inl ⟨i, hi⟩))
  have h_log_height_bound_3 : ∀ i < F.S.r, kernel_quotient_path_construction E.w.W (F.X.H i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inr ⟨i, hi⟩))
  have index_membership : kernel_quotient_path_construction E.w.W C ∈ 𝒦 := hmem none
  obtain ⟨h_degree_bound_30, -, hI⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun ω (i : Fin (ring_int_embedding + 1)) => F.X.δ i ω)
    (E' := fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))).1 witt_vector_generator_root_height_bounds_3_2
  obtain ⟨h_h_le_u, -, h_indep_bound_6⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun ω (j : Fin F.S.r) => F.X.H j ω) (E' := C)).1 hU
  have prod_measure_fact := product_measure_factorization (E := E) (fun i => F.X.δ i) h_degree_bound_30 h h_triple_bound
  have power_membership := product_measure_factorization (E := E) (fun i => F.X.H i) h_h_le_u h h_log_height_bound_3
  refine ⟨𝒦, h, fun i hi => h_triple_bound i (by omega), h_log_height_bound_3, index_membership, fun j hj => ?_, fun j hj => ?_⟩
  · have hI1 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (F.X.δ j) (F.X.H j) :=
      hI.mono (fun ω ω' e => congrFun e ⟨j, by omega⟩) (fun ω ω' e => congrFun (Prod.ext_iff.1 e).1 ⟨j, hj⟩)
    exact (indep_pair_map_add_and_orthogonal hI1).1
  · have hI2 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (fun ω (i : Fin (j + 1)) => F.X.δ i ω)
        (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) :=
      hI.mono (fun ω ω' e => funext fun i => congrFun e ⟨i, by omega⟩) (fun ω ω' e => e)
    refine ((indep_pair_map_add_and_orthogonal hI2).1).trans ?_
    rw [prod_measure_fact (j + 1) (by omega)]
    congr 1
    refine ((indep_pair_map_add_and_orthogonal h_indep_bound_6).1).trans ?_
    rw [power_membership F.S.r le_rfl]

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.equidistribution_and_measure_decomposition

end
