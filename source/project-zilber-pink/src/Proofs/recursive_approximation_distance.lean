module
public import Proofs.index_split_bijection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : Parameters} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

section h_section
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

def conditional_sequence_update_recursive_approximation (v : ℕ → saturation_set → 𝓞 L) (h j : ℕ) : saturation_set → 𝓞 L := if j < h then fun o => inv_apply_2 b (G.X j o) else v j

def optional_shift (v : ℕ → saturation_set → 𝓞 L) (r : ℕ) (x : saturation_set → 𝓞 L) : Option (Fin r ⊕ Fin (G.n - r)) → saturation_set → 𝓞 L :=
  fun α => α.elim x fun β => G.conditional_sequence_update_recursive_approximation v r (G.option_sum_elim_to_nat r (some β))

theorem option_elim_roundtrip (v : ℕ → saturation_set → 𝓞 L) {r : ℕ} (hr : r < G.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ G.n) : G.optional_shift v r (G.conditional_sequence_update_recursive_approximation v h r) (G.trace_JAJA r hr j) = G.conditional_sequence_update_recursive_approximation v h j := by
  unfold trace_JAJA
  split_ifs with a1 a2 a3
  · simp only [optional_shift, Option.elim, option_sum_elim_to_nat, conditional_sequence_update_recursive_approximation, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show G.conditional_sequence_update_recursive_approximation v r (r + 1 + (j - r - 1)) = G.conditional_sequence_update_recursive_approximation v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold conditional_sequence_update_recursive_approximation
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

end h_section

theorem dist_trunc_approximation_bound (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only)
    (C : chain_of_boxes g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : transcendental_witness L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (v : ℕ → saturation_set → 𝓞 L) (option_elim_nat : ℕ → ℕ) [∀ j, NeZero (option_elim_nat j)]
    (extended_configuration_data : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (G.modulus_exponent_shifted k) sc.n (C.S r τ').iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (upper_to_real_block : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω τ' (option_elim_nat k) sc.n (C.S r τ').iterative_join G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < G.n, proper_analytic_action_data fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (option_elim_nat j) (v j o))
    (hiv : ∀ j < G.n, w.twisted_module_map 1 (fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (option_elim_nat j) (v j o)) = v j)
    (h_morphism : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.good_reduction_element sc (G.truncation_index_map C k) (G.optional_shift v k (w.twisted_module_map 1 (G.X k))) x →
      w.good_reduction_element sc (G.truncation_index_map C k) (G.optional_shift v k (v k)) x' →
      dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x')) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau =>
        (upper_to_real_block (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (option_elim_nat computable_tau.1) (v computable_tau.1 o)))
      ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) ≤
      G.n * g.β / sc.T := by
  classical
  have hD : (1 : ℝ) ≤ Fintype.card w.D := by
    haveI := (w.ext_galois_basis 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hcard := hF.card_le
  have h_nonneg_cast : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T := by
    have := Real.add_one_le_exp sc.T
    nlinarith
  have analytic_approx_3 : 1 ≤ sc.T := by nlinarith
  have hc : w.supported_by_K_only ≤ sc.T := by
    by_cases h1 : w.supported_by_K_only ≤ 1
    · linarith
    · exact (le_self_pow₀ (le_of_lt (not_le.1 h1)) (by norm_num : (10 : ℕ) ≠ 0)).trans hF.jacobian_u_bound_exp.2.2.2
  have hω : w.monotone_predicate_le sc.ω := hF.jacobian_u_bound_exp.2.2.1.2.1
  rcases Nat.eq_zero_or_pos G.n with quadratic_form_real_part_nonnegativity | hnpos
  · simp [family_from_indexed_data, quadratic_form_real_part_nonnegativity, span_of_finset_pairwise]
  let q : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim (fun p => G.modulus_exponent_shifted p.1) (fun p => option_elim_nat p.1)
  haveI : ∀ i, NeZero (q i) := fun i => by
    cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let cd : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim Prod.fst Prod.fst
  let lb : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → L ≃ₐ[ℚ] L := Sum.elim Prod.snd Prod.snd
  let multiplicative_map_structure : ∀ i, w.approximation_structure_field_sieve_construction sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).iterative_join G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl p => extended_configuration_data (G.n - p.1) p.1 p.2
    | .inr p => upper_to_real_block (G.n - p.1) p.1 p.2
  let modular_family_torsion : ∀ i, saturation_set → uniform_ball w.D (q i) := fun i =>
    match i with
    | .inl p => G.X p.1
    | .inr p => fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (option_elim_nat p.1) (v p.1 o)
  let sh : ℕ → Finset ((ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L))) := fun h =>
    (Finset.range h ×ˢ Finset.univ).disjSum (Finset.Ico h G.n ×ˢ Finset.univ)
  let Q : ℕ → w.W.M.F := fun h => span_of_finset_pairwise (sh h) fun i => (multiplicative_map_structure i).Y (modular_family_torsion i)
  have index_bound_prop : ∀ r (hr : r < G.n) h, r ≤ h → h ≤ r + 1 →
      w.good_reduction_element sc (G.truncation_index_map C r) (G.optional_shift v r (G.conditional_sequence_update_recursive_approximation v h r)) (Q h) := by
    intro r hr h h1 h2
    refine main_covering_conclusion w G C hr hF.discriminant_n_bound (sh h) cd lb ?_ ?_ ?_ q multiplicative_map_structure hc hω modular_family_torsion ?_ _ ?_ hF.e_positive hF.share
      hF.cubic_bound_7 hF.g0_lower_bound hF.log_ratio_bound hN hF.cubic_bound_2
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, cd, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (⟨i, σ⟩ | ⟨i, σ⟩) hi (⟨j, τ⟩ | ⟨j, τ⟩) hj hij hl <;>
        simp [sh, cd, lb, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij hl ⊢ <;>
        first | exact ⟨hij, hl⟩ | omega
    · intro j hj τ'
      by_cases h_intro_121 : j < h
      · exact ⟨.inl (j, τ'), by simp [sh, Finset.inl_mem_disjSum, h_intro_121], rfl, rfl⟩
      · exact ⟨.inr (j, τ'), by simp [sh, Finset.inr_mem_disjSum]; omega, rfl, rfl⟩
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact G.X_k_is_valid_element (by omega)
      · exact hu j (by omega)
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show cd (Sum.inl (j, τ)) = j from rfl, G.option_elim_roundtrip v hr h1 h2 (by omega)]
        simp only [conditional_sequence_update_recursive_approximation, if_pos (show j < h by omega)]
        rfl
      · rw [show cd (Sum.inr (j, τ)) = j from rfl, G.option_elim_roundtrip v hr h1 h2 (by omega)]
        simp only [conditional_sequence_update_recursive_approximation, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have ratio_function_in : w.good_reduction_element sc (G.truncation_index_map C (G.n - 1)) (G.optional_shift v (G.n - 1) (G.conditional_sequence_update_recursive_approximation v G.n (G.n - 1)))
      (G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data) := by
    have hr : G.n - 1 < G.n := by omega
    exact main_covering_conclusion w G C hr hF.discriminant_n_bound (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => G.modulus_exponent_shifted p.1) (fun p => extended_configuration_data (G.n - p.1) p.1 p.2) hc hω (fun p => G.X p.1)
      (fun p hp => G.X_k_is_valid_element (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.optional_shift v (G.n - 1) (G.conditional_sequence_update_recursive_approximation v G.n (G.n - 1)))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.option_elim_roundtrip v hr (by omega) (by omega) hj.le]
        simp only [conditional_sequence_update_recursive_approximation, if_pos hj])
      hF.e_positive hF.share hF.cubic_bound_7 hF.g0_lower_bound hF.log_ratio_bound hN hF.cubic_bound_2
  let B : w.W.M.F := span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau =>
    (upper_to_real_block (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y fun o => basis_repr_to_zmod (w.ext_galois_basis 1) (option_elim_nat computable_tau.1) (v computable_tau.1 o)
  have h_good_reduction_2 : w.good_reduction_element sc (G.truncation_index_map C 0) (G.optional_shift v 0 (G.conditional_sequence_update_recursive_approximation v 0 0)) B := by
    have hr : 0 < G.n := hnpos
    exact main_covering_conclusion w G C hr hF.discriminant_n_bound (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => option_elim_nat p.1) (fun p => upper_to_real_block (G.n - p.1) p.1 p.2) hc hω
      (fun p o => basis_repr_to_zmod (w.ext_galois_basis 1) (option_elim_nat p.1) (v p.1 o))
      (fun p hp => hu p.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.optional_shift v 0 (G.conditional_sequence_update_recursive_approximation v 0 0))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.option_elim_roundtrip v hr le_rfl (by omega) hj.le]
        simp only [conditional_sequence_update_recursive_approximation, if_neg (Nat.not_lt_zero _)]
        exact (hiv p.1 hj).symm)
      hF.e_positive hF.share hF.cubic_bound_7 hF.g0_lower_bound hF.log_ratio_bound hN hF.cubic_bound_2
  let P : ℕ → w.W.M.F := fun h =>
    if h = 0 then B else if h = G.n then G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data else Q h
  let f := fun h => (w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • P h)
  have step : ∀ k < G.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.good_reduction_element sc (G.truncation_index_map C k) (G.optional_shift v k (w.twisted_module_map 1 (G.X k))) (P (k + 1)) := by
      have e1 : w.twisted_module_map 1 (G.X k) = G.conditional_sequence_update_recursive_approximation v (k + 1) k := by
        unfold conditional_sequence_update_recursive_approximation
        rw [if_pos (Nat.lt_succ_self k)]
      rw [e1]
      by_cases main_result_q_submodule_and_formal_series : k + 1 = G.n
      · have hP : P (k + 1) = G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data := by
          simp only [P]
          rw [if_neg (Nat.succ_ne_zero k), if_pos main_result_q_submodule_and_formal_series]
        rw [hP]
        have hk' : k = G.n - 1 := by omega
        subst hk'
        rw [main_result_q_submodule_and_formal_series]
        exact ratio_function_in
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, main_result_q_submodule_and_formal_series]
        rw [hP]
        exact index_bound_prop k hk (k + 1) (by omega) le_rfl
    have hx' : w.good_reduction_element sc (G.truncation_index_map C k) (G.optional_shift v k (v k)) (P k) := by
      have e1 : v k = G.conditional_sequence_update_recursive_approximation v k k := by simp [conditional_sequence_update_recursive_approximation]
      rw [e1]
      by_cases transition_matrix_existence : k = 0
      · subst transition_matrix_existence
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact h_good_reduction_2
      · have hP : P k = Q k := by simp [P, transition_matrix_existence, show k ≠ G.n by omega]
        rw [hP]
        exact index_bound_prop k hk k le_rfl (by omega)
    exact h_morphism k hk (P (k + 1)) (P k) hx hx'
  have telescoping_valuation_bound := dist_le_range_sum_dist f G.n
  have hsum : ∑ i ∈ Finset.range G.n, dist (f i) (f (i + 1)) ≤ G.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range G.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = G.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • B) := by simp [f, P]
  have hn : f G.n = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data) := by
    simp [f, P, show G.n ≠ 0 by omega]
  show dist ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact telescoping_valuation_bound.trans hsum

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
