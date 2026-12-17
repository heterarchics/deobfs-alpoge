module

public import Proofs.diophantine_approximation_stability
public import Proofs.product_pairwise_distance
public import Proofs.independent_sum_decompose
public import Proofs.spectral_approximation_bounds_2
public import Proofs.crt_gauss_sum_equiv
public import Proofs.conditional_expectation
public import Proofs.finset_sum_pairing_identities

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.entropy_sieve_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finite_set_preserves_vanishing (E : main_structure_spectral_character_approximation L) {Γ : Type} {Z : product_finite_type → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, stabilizer_of_coloring Z (u i)) : stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  suffices h : ∀ l : List σ, stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact sieve_projection_bounds.indep_add_mem (hu x) ih

theorem multi_index_decomposition_entropy_sieve_approximation (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → bounded_measurable_function L)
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

theorem log_card_fiber_bound (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (κ r : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hr : (r : ℝ) ≤ E.Z ^ 3) : Real.log (Fintype.card (ι → vec_mod_q E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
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

theorem main_approximation_error_bound_entropy_sieve_approximation : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → bounded_measurable_function L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (E.P ^ r))
      (H : ∀ i, product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (fun i => E.lift_mod_n r (D i) (H i) E.top))) ≤ inner_product_form (E.S.residual_map (kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (fun i => E.lift_mod_n r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := main_structure_spectral_character_approximation.single_step (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) (κ + 5)
  obtain ⟨c₃, analytic_bound⟩ := approximation_extension_fiber_decomposition.good_norm_gives_coverage (L := L)
  obtain ⟨c₄, h_subset_closure⟩ := crt_combining_and_approximation_framework.preservation_pair (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc depth_bound_hypothesis htop hU
  haveI : E.w.W.IsDense := Ext.is_dense_field_ext E.w.toExt
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_e4_ne_zero : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have h_le_self_pow_2 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 5) :=
    hι.trans (pow_le_pow_right₀ jac_det_field (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set d_h_eq_zero : product_finite_type → (ι → vec_mod_q E.w.D (E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_divisor_exists
  obtain ⟨h_det_unit, proper_analytic_data_8, h_prob_indep_bound_4⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨h_dual_deriv_2, h_h_le_u, prob_indep_bound_8⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 proper_analytic_data_8
  have hU' : uniform_random_variable (fun ω => ((fun i => fun j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))), d_h_eq_zero ω)) := by
    let e : ((∀ i, vec_mod_q E.w.D (q i)) × (ι → vec_mod_q E.w.D (E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r))) ≃
        ((∀ i, vec_mod_q E.w.D (q i)) × (ι → vec_mod_q E.w.D (E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact independent_family_measure.indep_equiv_map hU e
  have h_lin_indep_3 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ jac_det_field (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have h_galois_scaling : ∀ i, uniform_random_variable (E.lift_mod_n r (D i) (H i) E.top) := by
    intro i
    refine h_subset_closure E h_e4_ne_zero r (D i) (H i) hr (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨((indep_pi_iff (E := D)).1 h_dual_deriv_2).1 i,
      ((indep_pi_iff (E := H)).1 h_h_le_u).1 i, ?_⟩)
    exact prob_indep_bound_8.mono (fun o o' h => congrFun h i) (fun o o' h => congrFun h i)
  have param_size_bounds_6 : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) E.top := by
    intro i
    obtain ⟨h1, h2, h3, h_main_implication_2, -⟩ := hc i
    have lo_sq_bound : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h_rat_between : q i ≤ E.top :=
      (Nat.le_mul_of_pos_right (q i) (Nat.pos_of_ne_zero (NeZero.ne E.Υ))).trans (htop i)
    have hq : (q i : ℝ) ≤ E.top := by exact_mod_cast h_rat_between
    obtain ⟨s1, s2, -⟩ := depth_bound_hypothesis i
    have h_mul_le_26 : E.good_norm_condition m r E.top := ⟨s1.trans hq, s2.trans h_rat_between, Or.inr rfl⟩
    exact ⟨h1, h2, h3, h_main_implication_2, analytic_bound E w_unipotent m r E.top h1 h3 h2 hr h_mul_le_26⟩
  have h_case : ∀ i, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hc i).2.2.2.1⟩
  set v := E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (fun i => E.lift_mod_n r (D i) (H i) E.top) with boolean_component_weight
  have h_stabilizer_24 : stabilizer_of_coloring d_h_eq_zero v := by
    refine finite_set_preserves_vanishing E _ _ fun i => ?_
    refine (E.ℛ.fix _ (h_case i) (param_size_bounds_6 i).2.2.2.2 (h_galois_scaling i)).mono ?_
    intro o o' h
    have hD : D i o = D i o' := congrFun (congrArg Prod.fst h) i
    have hH : H i o = H i o' := congrFun (congrArg Prod.snd h) i
    show E.lift_mod_n r (D i) (H i) E.top o = E.lift_mod_n r (D i) (H i) E.top o'
    unfold main_structure_spectral_character_approximation.lift_mod_n main_structure_spectral_character_approximation.lift_to_power
    simp only [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, hD, hH]
  have h_intro_37 : E.stewart_theorem_identity v := by
    have ht := hTS E h_prob_indep_bound_5 (μ := Empty) m c (fun _ => E.top) (fun i => E.lift_mod_n r (D i) (H i) E.top)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) h_le_self_pow_2 (by simp; positivity) param_size_bounds_6 h_galois_scaling
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, span_of_finset_pairwise Finset.univ u = 0 := fun u => by simp [span_of_finset_pairwise]
    simp only [one_smul, h0, normed_smul_metric_space.op_zero_right] at ht
    exact ht
  set block_matrix_decomposition := kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω) with h_finite_dim
  have h_stabilizer_2 : stabilizer_of_coloring d_h_eq_zero block_matrix_decomposition := (W_Z_satisfies_predicate h_dual_deriv_2.1).mono (fun o o' h => congrArg Prod.fst h)
  have nonpos_on_special : is_nonpositive_on_special_set block_matrix_decomposition := loc_implies_of_construction h_dual_deriv_2.1
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → bounded_measurable_function L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a' i) (q' i)) →
      uniform_random_variable (fun ω => ((fun i => X'' i ω), d_h_eq_zero ω)) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a' q' X'' ⊞₂ block_matrix_decomposition)) (E.S.residual_map v) ≤
        inner_product_form (E.S.residual_map block_matrix_decomposition) (E.S.residual_map v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) le_rfl hι hb hU'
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
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.product_construction_diophantine_approximation_main_10 a' q' X'' = 0 := by
      unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
      simp [span_of_finset_pairwise]
    rw [hs, normed_smul_metric_space.midpoint_zero_left, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_u_nonempty
    rcases isEmpty_or_nonempty ν' with hem | kernel_nonzero_2
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_u_nonempty
    obtain ⟨x⟩ := kernel_nonzero_2
    have left_kernel_of_one_minus_eps : E.family_independence X'' := independent_family_measure.indep_fst (E := fun ω i => X'' i ω) (E' := d_h_eq_zero) h_u_nonempty
    have lin_diff_eq := multi_index_decomposition_entropy_sieve_approximation E m a' q' X'' left_kernel_of_one_minus_eps hF x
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
    have stab_fixed_pt_mono : stabilizer_of_coloring T' v := h_stabilizer_24.mono (fun o o' h => congrArg Prod.snd h)
    have exponent_bound_2 : uniform_random_variable (X'' x) := ((indep_pi_iff (E := X'')).1 left_kernel_of_one_minus_eps).1 x
    have h_descent_approx : is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (a' x) (q' x) (X'' x)) := E.ℛ.apply_satisfies (X'' x) (hT x) (hF x).2.2.2.2 exponent_bound_2
    have h_nonzero_3 : stabilizer_of_coloring (X'' x) (E.ℛ.sieve_map_definition (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 exponent_bound_2
    have h_final_property_2 := (dist_add_indep_eq (indep_pair_iff_probabilistic_independence_bounds_3.1 hP).2.2 h_descent_approx h_nonzero_3 h_galois_action h_rho_fixes_j).2
    have h_height_pair_u_one : E.stewart_theorem_identity (shift_erase ⊞₂ block_matrix_decomposition) := by
      have ht := hTS E h_prob_indep_bound_5 (μ := Unit) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X'' z.1) (fun _ => ι → vec_mod_q E.w.D (E.P ^ r)) (fun _ ω i => D i ω) (fun _ => 1) (fun _ => 1)
        (hcs.trans (pow_le_pow_right₀ jac_det_field (by omega))) (by simp; exact one_le_pow₀ jac_det_field)
        (fun z => hF z.1) hXs (fun _ => h_dual_deriv_2) (fun _ => log_card_fiber_bound E κ r hι hr) (fun _ => le_rfl)
        (fun _ => le_rfl)
      simp only [one_smul, probabilistic_independence_bounds.finsum_const, Finset.card_univ, Fintype.card_unit, Nat.cast_one] at ht
      rw [h_prod_bound, h_finite_dim]
      unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
      exact ht
    have hs := hST E h_approx_condition m (q' x) (a' x) (X'' x) T' (shift_erase ⊞₂ block_matrix_decomposition) v (hF x) hP (sieve_projection_bounds.indep_add_mem h_galois_action h_rho_fixes_j)
      stab_fixed_pt_mono h_height_pair_u_one h_intro_37
    rw [lin_diff_eq, ← h_final_property_2]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.entropy_sieve_approximation

end
