module

public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem interval_integrable_exp_product_spectral_character_approximation (η : ℝ) (ψ : ℕ → ℕ) (s n : ℕ) (hψ : ∀ j, ψ j ≤ n) (a b : ℝ) :
    IntervalIntegrable (fun u => stepped_function_value η (fun j => (ψ j : ℝ)) s u * Real.exp (-u)) MeasureTheory.volume a b := by
  have hm : Measurable (stepped_function_value η (fun j => (ψ j : ℝ)) s) := by
    unfold stepped_function_value
    have hfl : Measurable (fun u : ℝ => ⌊(u - s * η) / η⌋₊) :=
      ((measurable_id.sub_const _).div_const _).nat_floor
    exact Measurable.ite measurableSet_Ici ((measurable_from_nat (f := fun j : ℕ => (ψ j : ℝ))).comp hfl) measurable_const
  have hc : IntervalIntegrable (stepped_function_value η (fun j => (ψ j : ℝ)) s) MeasureTheory.volume a b := by
    refine (intervalIntegrable_const (c := (n : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [stepped_function_value]
    split_ifs
    · simp only [Real.norm_eq_abs, Nat.abs_cast]
      exact_mod_cast hψ _
    · simp
  exact hc.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem full_sieve_construction.prime_sum_equals_log_q {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
    (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) : ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p = Real.log Q := by
  obtain ⟨rational_pauli_element, hQp⟩ : ∃ rational_pauli_element : Nat.Primes, (rational_pauli_element : ℕ) = Q := ⟨⟨Q, R.prime_q⟩, rfl⟩
  subst hQp
  have : Fact (rational_pauli_element : ℕ).Prime := ⟨rational_pauli_element.2⟩
  have cone_satisfaction : good_function_structure_probabilistic_independence_bounds L rational_pauli_element := R.q_not_div_discr
  have hfin : Finite (𝓞 L →+* algebraic_closure_zmod rational_pauli_element) := by
    apply Nat.finite_of_card_ne_zero
    rw [card_all_embeddings_equals_degree (L := L) (rational_pauli_element : ℕ) R.q_not_div_discr]
    exact Module.finrank_pos.ne'
  let _ : Fintype (𝓞 L →+* algebraic_closure_zmod rational_pauli_element) := Fintype.ofFinite _
  have hD : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≠ 0 := by
    rw [← Module.finrank_eq_card_basis tendsto_to_zero_transverse_tendsto.w.b]
    exact_mod_cast Module.finrank_pos.ne'
  have hcard : R.special_primes_in_support.card = Fintype.card tendsto_to_zero_transverse_tendsto.w.D := by
    rw [← Module.finrank_eq_card_basis tendsto_to_zero_transverse_tendsto.w.b, ← card_all_embeddings_equals_degree (L := L) (rational_pauli_element : ℕ) R.q_not_div_discr,
      Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun ι _ => (⟨⟨rational_pauli_element, ι⟩, cone_satisfaction⟩ : place_type_measure_minkowski_constructions L)) ?_ ?_ ?_
    · intro ι _
      exact Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inr rfl), rfl⟩
    · intro ι _ ι' _ h
      exact eq_of_heq (Pair.mk.inj (Subtype.mk.inj h)).2
    · intro p hp
      obtain ⟨⟨P, ι⟩, g⟩ := p
      have hP : P = rational_pauli_element := Subtype.ext (Finset.mem_filter.1 hp).2
      subst hP
      exact ⟨ι, Finset.mem_univ _, rfl⟩
  have log_height_bound : ∀ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p = Real.log (rational_pauli_element : ℕ) / Fintype.card tendsto_to_zero_transverse_tendsto.w.D := by
    intro p hp
    simp only [Ext.normalized_log_norm_field_ext_galois_submodule, (Finset.mem_filter.1 hp).2]
  rw [Finset.sum_congr rfl log_height_bound, Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp

theorem full_sieve_construction.fin_sum_equality {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B}
    {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ} (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) :
    ∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (R.S (.inl ν)) = ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b) := by
  have hI : ∀ ν τ, IntervalIntegrable
      (fun u => stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u * Real.exp (-u))
      MeasureTheory.volume 0 (Real.log tendsto_to_zero_transverse_tendsto.x) := fun ν τ =>
    interval_integrable_exp_product_spectral_character_approximation tendsto_to_zero_transverse_tendsto.η (tendsto_to_zero_transverse_tendsto.ψ ν τ) (tendsto_to_zero_transverse_tendsto.start ν) (tendsto_to_zero_transverse_tendsto.num ν) (tendsto_to_zero_transverse_tendsto.psi_upper_bound ν τ) _ _
  have hb : ∀ b, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b) =
      ∑ τ, ∑ ν ∈ Finset.univ.filter (fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b),
        ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u * Real.exp (-u) := by
    intro b
    unfold weighted_integral_sum_spectral_character_approximation
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun ν _ => hI ν τ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [sieve_data_spectral_character_approximation.field_access, fiber_sum_of_weighted_function, Finset.sum_mul]
  calc ∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (R.S (.inl ν))
      = ∑ τ, ∑ ν : Fin tendsto_to_zero_transverse_tendsto.N,
          ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u * Real.exp (-u) := by
        simp only [weighted_integral_sum_spectral_character_approximation, full_sieve_construction.S]
        exact Finset.sum_comm
    _ = ∑ τ, ∑ b, ∑ ν ∈ Finset.univ.filter (fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b),
          ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u * Real.exp (-u) :=
        Finset.sum_congr rfl fun τ _ => (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (hb b).symm

theorem full_sieve_construction.existence_of_pair_satisfying_property {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
    (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) :
    ∃ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle := by
  have := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  obtain ⟨E, J, -, hE, -⟩ := exists_power_r_divisors ((R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) × (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q')) ∅
  exact ⟨fun k o => (E o).1 k, fun b o => (E o).2 b, hE⟩

end spectral_character_approximation
