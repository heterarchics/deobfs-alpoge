module

public import Proofs.diophantine_approximation_stability
public import Proofs.product_pairwise_distance
public import Proofs.independent_sum_decompose
public import Proofs.operator_norm_and_concentration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.multilinear_decomposition_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem height_decomposition_two_indices (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → bounded_measurable_function L)
    (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) (left_kernel_of_one_minus_eps : E.family_independence X)
    (ha : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (a z) (q z)) (x : ι) :
    E.product_construction_diophantine_approximation_main_10 a q X = E.ℛ.sieve_map_definition (a x) (q x) (X x) ⊞₂
      E.product_construction_diophantine_approximation_main_10 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1) := by
  have h_not_in_ideal_3 : ∀ z, uniform_random_variable (X z) := fun z => ((indep_pi_iff (E := X)).1 left_kernel_of_one_minus_eps).1 z
  have hT : ∀ z, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a z) :=
    fun z => ⟨(ha z).1, (ha z).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (ha z).2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun z => E.ℛ.sieve_map_definition (a z) (q z) (X z) with hy
  have hN : ∀ z, is_nonpositive_on_special_set (y z) := fun z => E.ℛ.apply_satisfies (X z) (hT z) (ha z).2.2.2.2 (h_not_in_ideal_3 z)
  have hF : ∀ z, stabilizer_of_coloring (X z) (y z) := fun z => E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (h_not_in_ideal_3 z)
  let e : Option {z // z ≠ x} ≃ ι := Equiv.optionSubtypeNe x
  have j_le_exp_t : uniform_random_variable (fun o (i : Option {z // z ≠ x}) => X (e i) o) :=
    independent_family_measure.indep_equiv_map left_kernel_of_one_minus_eps (Equiv.piCongrLeft (fun z => vec_mod_q E.w.D (q z)) e).symm
  have h1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.product_invariant_under_equiv left_kernel_of_one_minus_eps y hN hF e
  have h2 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.option_indexed_sum_decomposition j_le_exp_t (y ∘ e) (fun i => hN (e i)) (fun i => hF (e i))
  unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
  rw [← h1, h2]
  rfl

theorem low_degree_approximation_error_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ) (z : E.w.W.M.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      uniform_random_variable (fun ω => ((fun i => X i ω), V ω)) → E.stewart_theorem_identity z → stabilizer_of_coloring V z →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (E.S.residual_map z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := main_structure_spectral_character_approximation.single_step (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ν _ _ m a q _ X Γ _ V z hν unit_factorization_2 h_sieve_params hz hzV
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_max_right _ _)
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
  have h_le_self_pow_2 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg h_z_nonneg.le κ
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  suffices H : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → bounded_measurable_function L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X' : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a' i) (q' i)) →
      uniform_random_variable (fun ω => ((fun i => X' i ω), V ω)) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a' q' X')) (E.S.residual_map z) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := H _ a q X le_rfl hν unit_factorization_2 h_sieve_params
    have h2 : (Fintype.card ν : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hν hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h_z_nonneg.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X' hc _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hc
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.product_construction_diophantine_approximation_main_10 a' q' X' = 0 := by
      unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
      simp [span_of_finset_pairwise]
    have hr : E.S.residual_map (0 : E.w.W.M.F) = 0 := by
      have h := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm (S := E.S) (0 : E.w.W.M.F)
      simp only [norm_from_origin, dist_self] at h
      exact dist_eq_zero.mp h
    rw [hs, hr, h0, Nat.cast_zero, zero_mul]
    simp only [inner_product_form, norm_from_origin, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X' hc hν' hF hU
    rcases isEmpty_or_nonempty ν' with hem | kernel_nonzero_2
    · exact ih a' q' X' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hU
    obtain ⟨x⟩ := kernel_nonzero_2
    have left_kernel_of_one_minus_eps : E.family_independence X' := independent_family_measure.indep_fst (E := fun ω i => X' i ω) (E' := V) hU
    have lin_diff_eq := height_decomposition_two_indices E m a' q' X' left_kernel_of_one_minus_eps hF x
    let T' : product_finite_type → ∀ z : {z // z ≠ x}, vec_mod_q E.w.D (q' z.1) := fun ω z => X' z.1 ω
    have hP : uniform_random_variable (fun ω => (X' x ω, (T' ω, V ω))) :=
      independent_family_measure.indep_equiv_map hU ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => vec_mod_q E.w.D (q' z)))
        (Equiv.refl Γ)).trans (Equiv.prodAssoc _ _ _))
    have hU' : uniform_random_variable (fun ω => ((fun z : {z // z ≠ x} => X' z.1 ω), V ω)) :=
      independent_family_measure.pair_independent_snd (E := X' x) (E' := fun ω => (T' ω, V ω)) hP
    have hJs : E.family_independence (fun z : {z // z ≠ x} => X' z.1) := independent_family_measure.indep_fst (E := T') (E' := V) hU'
    have hXs : ∀ z : {z // z ≠ x}, uniform_random_variable (X' z.1) :=
      fun z => ((indep_pi_iff (E := fun z : {z // z ≠ x} => X' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have h_bounded_growth_2 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1) (by omega) hcs
      (fun z => hF z.1) hU'
    have hT : ∀ z, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hF z).2.2.2.1⟩
    have h_galois_action : stabilizer_of_coloring (fun ω => (T' ω, V ω))
        (E.product_construction_diophantine_approximation_main_10 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) :=
      (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.measurable_product_map hJs _
        (fun z => E.ℛ.apply_satisfies (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have h_stabilizer_27 : stabilizer_of_coloring (fun ω => (T' ω, V ω)) z := hzV.mono (fun o o' h => congrArg Prod.snd h)
    have htS : E.stewart_theorem_identity (E.product_construction_diophantine_approximation_main_10 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) := by
      have ht := hTS E h_prob_indep_bound_5 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs
        (by simpa using h_le_self_pow_2) (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl)
        (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, span_of_finset_pairwise Finset.univ u = 0 := fun u => by simp [span_of_finset_pairwise]
      simp only [one_smul, h0, normed_smul_metric_space.op_zero_right] at ht
      exact ht
    have hs := hST E h_approx_condition m (q' x) (a' x) (X' x) (fun ω => (T' ω, V ω)) _ z (hF x) hP h_galois_action h_stabilizer_27 htS hz
    rw [lin_diff_eq]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.multilinear_decomposition_approximation

end
