module

public import Proofs.diophantine_approximation_stability
public import Proofs.product_pairwise_distance
public import Proofs.independent_sum_decompose
public import Proofs.operator_norm_and_concentration
public import Proofs.finset_sum_pairing_identities

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_error_and_function_space_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem product_decomposition_split (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → bounded_measurable_function L)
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

theorem log_card_function_space_bound (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (κ r : ℕ)
    (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    Real.log (Fintype.card (ι → vec_mod_q E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hD : Nonempty E.w.D := E.w.ω.index_nonempty
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have h_divides_2 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP : (E.P : ℝ) ≤ E.Z := (le_self_pow₀ (by linarith) Fintype.card_ne_zero).trans h_divides_2
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP2 _
    linarith
  have log_witness_bound : Real.log E.P ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcard : (Fintype.card (ι → vec_mod_q E.w.D (E.P ^ r)) : ℝ) =
      ((E.P : ℝ) ^ r) ^ (Fintype.card E.w.D * Fintype.card ι) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    push_cast
    ring
  rw [hcard, Real.log_pow, Real.log_pow]
  have h_log_nonneg_59 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h_z_nonneg : 0 ≤ E.Z := by linarith
  calc ((Fintype.card E.w.D * Fintype.card ι : ℕ) : ℝ) * (r * Real.log E.P)
      = (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log E.P)) := by push_cast; ring
    _ ≤ E.Z ^ κ * (E.Z * (E.Z ^ 3 * E.Z)) := by
        gcongr
    _ = E.Z ^ (κ + 5) := by ring

theorem sieve_error_small_for_large_c : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → bounded_measurable_function L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (E.P ^ r))
      (H : ∀ i, product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) → (∀ i, E.good_norm_condition m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q X)) (E.S.residual_map (kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := main_structure_spectral_character_approximation.single_step (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) (κ + 5)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr hb _ _ hU
  haveI : E.w.W.IsDense := Ext.is_dense_field_ext E.w.toExt
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_max_right _ _)
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, span_of_finset_pairwise Finset.univ u = 0 := fun u => by simp [span_of_finset_pairwise]
  have h_transfer_zero : E.S.residual_map (0 : E.w.W.M.F) = 0 := by
    have h := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm (S := E.S) (0 : E.w.W.M.F)
    simp only [norm_from_origin, dist_self] at h
    exact dist_eq_zero.mp h
  set d_h_eq_zero : product_finite_type → (ι → vec_mod_q E.w.D (E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_divisor_exists
  obtain ⟨-, proper_analytic_data_8, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨h_dual_deriv_2, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 proper_analytic_data_8
  set block_matrix_decomposition := kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω) with h_finite_dim
  have h_stabilizer_2 : stabilizer_of_coloring d_h_eq_zero block_matrix_decomposition := (W_Z_satisfies_predicate h_dual_deriv_2.1).mono (fun o o' h => congrArg Prod.fst h)
  have stewart_identity : E.stewart_theorem_identity block_matrix_decomposition := by
    have ht := hTS E h_prob_indep_bound_5 (ν := Empty) (μ := Unit) m (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (fun _ => ι → vec_mod_q E.w.D (E.P ^ r)) (fun _ ω i => D i ω) (fun _ => 0) (fun _ => 1)
      (by simp; positivity) (by simp; exact one_le_pow₀ jac_det_field) (fun j => j.elim) (fun j => j.elim)
      (fun _ => h_dual_deriv_2) (fun _ => log_card_function_space_bound E κ r hι hr) (fun j => j.elim) (fun _ => le_rfl)
    simp only [one_smul, h0, normed_smul_metric_space.midpoint_zero_left, probabilistic_independence_bounds.finsum_const, Finset.card_univ, Fintype.card_unit,
      Nat.cast_one] at ht
    rw [h_finite_dim]
    exact ht
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → bounded_measurable_function L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a' i) (q' i)) →
      uniform_random_variable (fun ω => ((fun i => X'' i ω), d_h_eq_zero ω)) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a' q' X'')) (E.S.residual_map block_matrix_decomposition) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ b q X le_rfl hι hb hU
    have h2 : (Fintype.card ι : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hι hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h_z_nonneg.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X'' hcd _ _ _
    have hc0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp hc0
    have hs : E.product_construction_diophantine_approximation_main_10 a' q' X'' = 0 := by
      unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
      simp [span_of_finset_pairwise]
    rw [hs, h_transfer_zero, hc0, Nat.cast_zero, zero_mul]
    simp only [inner_product_form, norm_from_origin, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_u_nonempty
    rcases isEmpty_or_nonempty ν' with hem | kernel_nonzero_2
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_u_nonempty
    obtain ⟨x⟩ := kernel_nonzero_2
    have left_kernel_of_one_minus_eps : E.family_independence X'' := independent_family_measure.indep_fst (E := fun ω i => X'' i ω) (E' := d_h_eq_zero) h_u_nonempty
    have lin_diff_eq := product_decomposition_split E m a' q' X'' left_kernel_of_one_minus_eps hF x
    let T' : product_finite_type → (∀ z : {z // z ≠ x}, vec_mod_q E.w.D (q' z.1)) × _ := fun ω => ((fun z => X'' z.1 ω), d_h_eq_zero ω)
    have hP : uniform_random_variable (fun ω => (X'' x ω, T' ω)) :=
      independent_family_measure.indep_equiv_map h_u_nonempty ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => vec_mod_q E.w.D (q' z)))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    have threshold_bound_indexing_construction : uniform_random_variable (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), d_h_eq_zero ω)) :=
      independent_family_measure.pair_independent_snd (E := X'' x) (E' := T') hP
    have hJs : E.family_independence (fun z : {z // z ≠ x} => X'' z.1) :=
      independent_family_measure.indep_fst (E := fun ω (z : {z // z ≠ x}) => X'' z.1 ω) (E' := d_h_eq_zero) threshold_bound_indexing_construction
    have hXs : ∀ z : {z // z ≠ x}, uniform_random_variable (X'' z.1) :=
      fun z => ((indep_pi_iff (E := fun z : {z // z ≠ x} => X'' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have h_bounded_growth_2 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) (by omega) hcs
      (fun z => hF z.1) threshold_bound_indexing_construction
    have hT : ∀ z, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hF z).2.2.2.1⟩
    set shift_erase := E.product_construction_diophantine_approximation_main_10 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) with h_prod_bound
    have h_galois_action : stabilizer_of_coloring T' shift_erase :=
      (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.measurable_product_map hJs _
        (fun z => E.ℛ.apply_satisfies (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have h_rho_fixes_j : stabilizer_of_coloring T' block_matrix_decomposition := h_stabilizer_2.mono (fun o o' h => congrArg Prod.snd h)
    have h_height_pair_u_one : E.stewart_theorem_identity shift_erase := by
      have ht := hTS E h_prob_indep_bound_5 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X'' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        (hcs.trans (pow_le_pow_right₀ jac_det_field (by omega))) (by simp; positivity)
        (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      simp only [one_smul, h0, normed_smul_metric_space.op_zero_right] at ht
      rw [h_prod_bound]
      unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
      exact ht
    have hs := hST E h_approx_condition m (q' x) (a' x) (X'' x) T' shift_erase block_matrix_decomposition (hF x) hP h_galois_action h_rho_fixes_j h_height_pair_u_one stewart_identity
    rw [lin_diff_eq]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_error_and_function_space_bounds

end
