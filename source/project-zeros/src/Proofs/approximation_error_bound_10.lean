module

public import Proofs.diophantine_approximation_stability
public import Proofs.zmod_galois_cardinality_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_error_bound_approximation_error_bound_4 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → bounded_measurable_function L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (E.P ^ r))
      (H : ∀ i, product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) → (∀ i, E.good_norm_condition m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      dist (E.product_construction_diophantine_approximation_main_10 b q X ⊞₂ kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω))
        (E.product_construction_diophantine_approximation_main_10 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂
          kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 6, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr unit_factorization_2 h_domain h_cover_3 hU
  obtain ⟨hcR, hZc, -⟩ := hE
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega)) hZc
  have hc : 1 ≤ E.nat_matrix_to_real := by omega
  have hXD : uniform_random_variable (shifted_pair (fun o (i : ι) => X i o) (fun o (i : ι) => D i o)) := by
    have h2 := independent_family_measure.indep_equiv_map hU (Equiv.prodAssoc _ _ _).symm
    exact independent_family_measure.indep_fst (E' := fun o (i : ι) => H i o) h2
  have h_proper_analytic_5 : ∀ i, uniform_random_variable (shifted_pair (X i) (D i)) := fun i => by
    have hb := surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun i => vec_mod_q E.w.D (q i)) i).prodMap
      (Pi.evalAddMonoidHom (fun _ : ι => vec_mod_q E.w.D (E.P ^ r)) i))
      (fun p => ⟨(Pi.single i p.1, Pi.single i p.2), by simp⟩)
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.comp hXD hb
  have hX' : ∀ i, uniform_random_variable (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) := fun i =>
    zmod_pair_equivalence_and_subtraction.distribution_of_negated_shift (h_proper_analytic_5 i)
  have hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H (fun o (i : ι) => D i o) ≤ E.sc.T ^ 2 := by
    rw [uniform_random_variable.H (independent_family_measure.pair_independent_snd hXD)]
    have hcard : (Fintype.card (ι → vec_mod_q E.w.D (E.P ^ r)) : ℝ) =
        (((E.P : ℝ) ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [ZMod.card, additive_combinatorics_sieve.Field.vec_mod_q]
    rw [hcard, Real.log_pow, Real.log_pow, Real.log_pow]
    have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by
      have : 1 ≤ E.P := le_trans (by norm_num) E.lower_bound_on_M
      exact_mod_cast this
    have log_witness_bound : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    have h_d_bound_2 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
      have h_submodule_pow_le : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := by simpa [main_structure_spectral_character_approximation.P] using E.pow_le
      have h2 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
        Real.log_le_log (by positivity) h_submodule_pow_le
      rw [Real.log_pow] at h2
      exact h2.trans (Real.log_le_self (by linarith))
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log (E.P : ℝ)))
        = (Fintype.card ι : ℝ) * r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ κ * E.Z ^ 3 * E.Z := by
          have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
          have h1 : (Fintype.card ι : ℝ) * r ≤ E.Z ^ κ * E.Z ^ 3 :=
            mul_le_mul hι hr (by positivity) (by positivity)
          exact mul_le_mul h1 h_d_bound_2 h0 (by positivity)
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + k + 6) := pow_le_pow_right₀ jac_det_field (by omega)
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have h_discrepancy_bound : ∀ i, probability_x (fun o => E.w.twisted_module_map 1 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) o ≠
      (1 : 𝓞 L) * E.w.twisted_module_map 1 (X i) o + (fun (i : ι) (z : ι → vec_mod_q E.w.D (E.P ^ r)) =>
        -(additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (z i))) i ((fun o (i : ι) => D i o) o)) ≤ E.sc.τ / 8 := by
    intro i
    have hind : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (X i) (fun ω => -(additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (D i ω))) :=
      (indep_pair_iff_probabilistic_independence_bounds_3.1 (h_proper_analytic_5 i)).2.2.mono (fun ω ω' h => h) (fun ω ω' h => by rw [h])
    have hB : ∀ ω j, |(((E.w.basis_poly_term 1).repr (-(additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (D i ω))) j : ℤ) : ℝ)| ≤
        ((E.P ^ r : ℕ) : ℝ) := by
      intro ω j
      rw [map_neg, Finsupp.neg_apply, zmod_pair_equivalence_and_subtraction.basis_repr_val_eq]
      have := (D i ω j).val_lt
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast this.le
    have hp := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence.lift_carry_failure_bound (E.w.basis_poly_term 1)
      (independent_family_measure.indep_fst (h_proper_analytic_5 i)) hind hB
    refine le_trans (le_of_eq ?_) (hp.trans (zmod_pair_equivalence_and_subtraction.cardinality_bound_galois E (h_domain i) hc hZT))
    congr 1
    funext ω
    simp only [additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, one_mul, zmod_pair_equivalence_and_subtraction.zmod_subtraction_as_field_map (E.w.basis_poly_term 1), ← sub_eq_add_neg]
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    le_trans hι (le_trans (pow_le_pow_right₀ jac_det_field (by omega : κ ≤ κ + k + 6)) hZc)
  have key := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.product_dist_bound_over_index_type E.ℛ hν hc
    (fun i => ⟨(unit_factorization_2 i).1, (unit_factorization_2 i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (unit_factorization_2 i).2.2.2.1⟩)
    (fun i => (unit_factorization_2 i).2.2.2.2) (fun i => (unit_factorization_2 i).2.2.2.2) (X := X)
    (X' := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) hXD hX' hH (fun _ => 1)
    (fun _ => Or.inl rfl) (fun i z => -(additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (z i))) h_discrepancy_bound
  unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
  rw [dist_comm]
  refine key.trans ?_
  obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.beta_T_bounds
  have h_z_nonneg : 0 ≤ E.Z := by linarith
  have factorial_degree_bound : E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ E.nat_matrix_to_real := by
    calc E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ k * E.sc.T ^ 2 := by gcongr
      _ = E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx (by omega)
  have h_set_eq_2 : 0 < E.Z ^ k := by positivity
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ ≤ (E.Z ^ k * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ = (E.Z ^ k)⁻¹ := by field_simp

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_bound

end
