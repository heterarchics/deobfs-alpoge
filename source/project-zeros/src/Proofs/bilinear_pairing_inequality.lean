module
public import Proofs.modular_gauss_sum_operations
public import Proofs.siegel_lemma_core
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
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace finite_set_vanishing_and_decomposition

theorem finite_set_preserves_vanishing (E : main_structure_spectral_character_approximation L) {Γ : Type} {Z : product_finite_type → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, stabilizer_of_coloring Z (u i)) : stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  suffices h : ∀ l : List σ, stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact sieve_projection_bounds.indep_add_mem (hu x) ih

end finite_set_vanishing_and_decomposition

namespace finite_set_vanishing_and_decomposition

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

end finite_set_vanishing_and_decomposition

namespace modular_reduction_counting_independence

theorem main_inequality_with_error : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → bounded_measurable_function L) (s : bounded_measurable_function L) (G : Matrix ι ι ℤ)
      (le_self_pow_one bounded_rat_expr : ι → ℕ) [∀ i, NeZero (le_self_pow_one i)] [∀ i, NeZero (bounded_rat_expr i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)) (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (le_self_pow_one i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (bounded_rat_expr i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) E.top) →
      (∀ i, E.P ^ r ∣ le_self_pow_one i) → (∀ i, E.P ^ r ∣ bounded_rat_expr i) → (∀ i, bounded_rat_expr i * E.Υ ≤ le_self_pow_one i) → (∀ i, le_self_pow_one i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one (fun i => modular_subtraction (X i) (D i)) ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r D H))) ≤
        inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r D H))) +
          (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := main_structure_spectral_character_approximation.single_step (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) (κ + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r a c s G le_self_pow_one bounded_rat_expr _ _ X D H hι hr _ det_bound_divisibility ha hs hc _ h_product_bound_6 _ _ hU
  haveI : E.w.W.IsDense := Ext.is_dense_field_ext E.w.toExt
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_max_right _ _)
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have h_le_self_pow_2 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 1) :=
    hι.trans (pow_le_pow_right₀ jac_det_field (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set d_h_eq_zero : product_finite_type → (∀ i, vec_mod_q E.w.D (bounded_rat_expr i)) × (ι → vec_mod_q E.w.D (E.complement_power r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_divisor_exists
  obtain ⟨_, proper_analytic_data_8, _⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨h_dual_deriv_2, _, _⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 proper_analytic_data_8
  have d_is_integral : ∀ i, uniform_random_variable (D i) := fun i => ((indep_pi_iff (E := D)).1 h_dual_deriv_2).1 i
  have hU' : uniform_random_variable (fun ω => ((fun i => modular_subtraction (X i) (D i) ω), d_h_eq_zero ω)) := by
    let e : ((∀ i, vec_mod_q E.w.D (le_self_pow_one i)) × (∀ i, vec_mod_q E.w.D (bounded_rat_expr i)) × (ι → vec_mod_q E.w.D (E.complement_power r))) ≃
        ((∀ i, vec_mod_q E.w.D (le_self_pow_one i)) × (∀ i, vec_mod_q E.w.D (bounded_rat_expr i)) × (ι → vec_mod_q E.w.D (E.complement_power r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (le_self_pow_one i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (le_self_pow_one i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact independent_family_measure.indep_equiv_map hU e
  have h_lin_indep_3 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ jac_det_field (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have h_lo : E.family_independence (modular_linear_combination E G r D H) := siegel_lemma_core.siegel_lemma_main_conclusion E G r D H h_lin_indep_3 h_product_bound_6 det_bound_divisibility proper_analytic_data_8
  have h_galois_scaling : ∀ i, uniform_random_variable (modular_linear_combination E G r D H i) := fun i => ((indep_pi_iff (E := modular_linear_combination E G r D H)).1 h_lo).1 i
  have h_case : ∀ i, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hc i).2.2.2.1⟩
  have h_mul_le_26 : ∀ i, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m s :=
    fun i => ⟨(hs i).1, (hs i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hs i).2.2.2.1⟩
  set v := E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r D H) with boolean_component_weight
  have h_stabilizer_24 : stabilizer_of_coloring d_h_eq_zero v := by
    refine finite_set_vanishing_and_decomposition.finite_set_preserves_vanishing E _ _ fun i => ?_
    refine (E.ℛ.fix _ (h_case i) (hc i).2.2.2.2 (h_galois_scaling i)).mono ?_
    intro o o' h
    have hD : ∀ j, D j o = D j o' := fun j => congrFun (congrArg Prod.fst h) j
    have hH : ∀ j, H j o = H j o' := fun j => congrFun (congrArg Prod.snd h) j
    show modular_linear_combination E G r D H i o = modular_linear_combination E G r D H i o'
    unfold modular_linear_combination main_structure_spectral_character_approximation.matrix_transformed_family main_structure_spectral_character_approximation.lift_to_power
    simp only [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, hD, hH]
  have h_intro_37 : E.stewart_theorem_identity v := by
    have ht := hTS E h_prob_indep_bound_5 (μ := Empty) m c (fun _ => E.top) (modular_linear_combination E G r D H)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) h_le_self_pow_2 (by simp; positivity) hc h_galois_scaling
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, span_of_finset_pairwise Finset.univ u = 0 := fun u => by simp [span_of_finset_pairwise]
    simp only [one_smul, h0, normed_smul_metric_space.op_zero_right] at ht
    exact ht
  set B := E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D with hB
  have stabilizer_fixed_pt2 : stabilizer_of_coloring d_h_eq_zero B :=
    finite_set_vanishing_and_decomposition.finite_set_preserves_vanishing E _ _ fun i =>
      (E.ℛ.fix (D i) (h_mul_le_26 i) (hs i).2.2.2.2 (d_is_integral i)).mono (fun o o' h => congrFun (congrArg Prod.fst h) i)
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → bounded_measurable_function L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a' i) (q' i)) →
      uniform_random_variable (fun ω => ((fun i => X'' i ω), d_h_eq_zero ω)) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a' q' X'' ⊞₂ B)) (E.S.residual_map v) ≤
        inner_product_form (E.S.residual_map B) (E.S.residual_map v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ a le_self_pow_one (fun i => modular_subtraction (X i) (D i)) le_rfl hι ha hU'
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
    have hs0 : E.product_construction_diophantine_approximation_main_10 a' q' X'' = 0 := by
      unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
      simp [span_of_finset_pairwise]
    rw [hs0, normed_smul_metric_space.midpoint_zero_left, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_u_nonempty
    rcases isEmpty_or_nonempty ν' with hem | kernel_nonzero_2
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_u_nonempty
    obtain ⟨x⟩ := kernel_nonzero_2
    have left_kernel_of_one_minus_eps : E.family_independence X'' := independent_family_measure.indep_fst (E := fun ω i => X'' i ω) (E' := d_h_eq_zero) h_u_nonempty
    have lin_diff_eq := finite_set_vanishing_and_decomposition.product_decomposition_split E m a' q' X'' left_kernel_of_one_minus_eps hF x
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
    have stabilizer_fixed_pt_11 : stabilizer_of_coloring T' B := stabilizer_fixed_pt2.mono (fun o o' h => congrArg Prod.snd h)
    have stab_fixed_pt_mono : stabilizer_of_coloring T' v := h_stabilizer_24.mono (fun o o' h => congrArg Prod.snd h)
    have exponent_bound_2 : uniform_random_variable (X'' x) := ((indep_pi_iff (E := X'')).1 left_kernel_of_one_minus_eps).1 x
    have h_descent_approx : is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (a' x) (q' x) (X'' x)) := E.ℛ.apply_satisfies (X'' x) (hT x) (hF x).2.2.2.2 exponent_bound_2
    have h_nonzero_3 : stabilizer_of_coloring (X'' x) (E.ℛ.sieve_map_definition (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 exponent_bound_2
    have h_final_property_2 := (dist_add_indep_eq (indep_pair_iff_probabilistic_independence_bounds_3.1 hP).2.2 h_descent_approx h_nonzero_3 h_galois_action stabilizer_fixed_pt_11).2
    have h_height_pair_u_one : E.stewart_theorem_identity (shift_erase ⊞₂ B) := by
      let Q : {z // z ≠ x} ⊕ ι → ℕ := Sum.elim (fun z => q' z.1) bounded_rat_expr
      let A : {z // z ≠ x} ⊕ ι → bounded_measurable_function L := Sum.elim (fun z => a' z.1) (fun _ => s)
      haveI hQ : ∀ i, NeZero (Q i) := fun i => match i with
        | .inl z => (inferInstance : NeZero (q' z.1))
        | .inr i => (inferInstance : NeZero (bounded_rat_expr i))
      let is_bounded_element_bounded_integer_matrix_constructions : ∀ i, product_finite_type → vec_mod_q E.w.D (Q i) := fun i =>
        Sum.rec (motive := fun i => product_finite_type → vec_mod_q E.w.D (Q i)) (fun z => X'' z.1) (fun i => D i) i
      have hAD : uniform_random_variable (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω))) := by
        have h1 := independent_family_measure.indep_equiv_map threshold_bound_indexing_construction (Equiv.prodAssoc _ _ _).symm
        exact independent_family_measure.indep_fst (E := fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω)))
          (E' := fun ω (i : ι) => H i ω) h1
      have term_fwmjwm : uniform_random_variable (fun o i => is_bounded_element_bounded_integer_matrix_constructions i o) := by
        have h := independent_family_measure.indep_equiv_map hAD (Equiv.sumPiEquivProdPi (fun i => vec_mod_q E.w.D (Q i))).symm
        convert h using 1
        funext o i
        cases i <;> rfl
      have h_proper_analytic_53 : ∀ i, uniform_random_variable (is_bounded_element_bounded_integer_matrix_constructions i) := fun i => ((indep_pi_iff (E := is_bounded_element_bounded_integer_matrix_constructions)).1 term_fwmjwm).1 i
      have hFs : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (A i) (Q i) := by
        rintro (z | i)
        · exact hF z.1
        · exact hs i
      have hTs : ∀ i, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (A i) :=
        fun i => ⟨(hFs i).1, (hFs i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hFs i).2.2.2.1⟩
      have h_13 : ∀ i, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (A i) (Q i) (is_bounded_element_bounded_integer_matrix_constructions i)) :=
        fun i => E.ℛ.apply_satisfies (is_bounded_element_bounded_integer_matrix_constructions i) (hTs i) (hFs i).2.2.2.2 (h_proper_analytic_53 i)
      have primitive_recursive_primitive_recursive_approximation_3 : ∀ i, stabilizer_of_coloring (is_bounded_element_bounded_integer_matrix_constructions i) (E.ℛ.sieve_map_definition (A i) (Q i) (is_bounded_element_bounded_integer_matrix_constructions i)) :=
        fun i => E.ℛ.fix (is_bounded_element_bounded_integer_matrix_constructions i) (hTs i) (hFs i).2.2.2.2 (h_proper_analytic_53 i)
      have hsplit := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_sum_sum_type_decompose term_fwmjwm (fun i => E.ℛ.sieve_map_definition (A i) (Q i) (is_bounded_element_bounded_integer_matrix_constructions i)) h_13 primitive_recursive_primitive_recursive_approximation_3
      have norm_inv_two_complex_le_one : (Fintype.card ({z // z ≠ x} ⊕ ι) : ℝ) ≤ E.Z ^ (κ + 1) := by
        rw [Fintype.card_sum, Nat.cast_add, pow_succ]
        have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
        have h2 : 2 * E.Z ^ κ ≤ E.Z ^ κ * E.Z := by nlinarith [pow_pos h_z_nonneg κ]
        linarith
      have ht := hTS E h_prob_indep_bound_5 (μ := Empty) m A Q is_bounded_element_bounded_integer_matrix_constructions (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        norm_inv_two_complex_le_one (by simp; positivity) hFs h_proper_analytic_53 (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, span_of_finset_pairwise Finset.univ u = 0 := fun u => by simp [span_of_finset_pairwise]
      have ht' : E.stewart_theorem_identity (span_of_finset_pairwise Finset.univ fun i => E.ℛ.sieve_map_definition (A i) (Q i) (is_bounded_element_bounded_integer_matrix_constructions i)) := by
        simpa only [one_smul, h0, normed_smul_metric_space.op_zero_right] using ht
      rw [hsplit] at ht'
      rw [h_prod_bound, hB]
      unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
      exact ht'
    have hs1 := hST E h_approx_condition m (q' x) (a' x) (X'' x) T' (shift_erase ⊞₂ B) v (hF x) hP (sieve_projection_bounds.indep_add_mem h_galois_action stabilizer_fixed_pt_11)
      stab_fixed_pt_mono h_height_pair_u_one h_intro_37
    rw [lin_diff_eq, ← h_final_property_2]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
