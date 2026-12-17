module

public import Proofs.index_pair_compatibility
public import Proofs.indexed_set_disjointness
public import Proofs.product_pairwise_distance
public import Proofs.independent_sum_decompose

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distance_symmetry_approximation_extension_fiber_decomposition {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) : inner_product_form x y = inner_product_form y x := by
  unfold inner_product_form
  rw [dist_comm]
  ring

theorem evaluation_at_zero_is_zero_approximation_extension_fiber_decomposition (E : main_structure_spectral_character_approximation L) : E.mk_word 0 = 0 := by
  funext τ k μ
  simp [main_structure_spectral_character_approximation.mk_word]

theorem prefix_property (E : main_structure_spectral_character_approximation L) {m r i : ℕ} {G : ℕ → quotient_valid_sections L} (hG : E.bounded_increment_path m r G) (hi : i ≤ r) :
    E.filtration_data_field_galois_approximation m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (lt_of_lt_of_le hj hi), fun j hj => hG.2.2 j (le_trans hj hi)⟩, rfl⟩

theorem fiber_decomposition_single_point (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → bounded_measurable_function L)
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

theorem existence_of_good_constant_approximation_extension_fiber_decomposition : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      (∀ i, uniform_random_variable (X i)) → E.stewart_theorem_identity (E.product_construction_diophantine_approximation_main_10 a q X) := by
  intro κ
  obtain ⟨c, h⟩ := main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) κ
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν ha hX
  have one_point_weighted_sum_probabilistic_independence_bounds : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.lower_bound_z) κ
  have ht := h E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hν
    (by simpa using one_point_weighted_sum_probabilistic_independence_bounds) ha hX (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have h0 : ∀ u : Empty → E.w.W.M.F, span_of_finset_pairwise Finset.univ u = 0 := fun u => by simp [span_of_finset_pairwise]
  simp only [one_smul, h0, normed_smul_metric_space.op_zero_right] at ht
  exact ht

theorem approximate_fiber_decomposition_error (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ)
      (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) (x : ι),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → diophantine_approximation_triple E m r₁ r₂ F F' → valuation_transfer_main E m r₁ r₂ t q → E.family_independence X →
      ((t x).1 = 0 ∨ (t x).2 = 0) →
      E.pairwise_inner_product F F' t q X ≤
        E.pairwise_inner_product F F' (fun z : {z // z ≠ x} => t z.1) (fun z => q z.1) (fun z => X z.1) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h_norm_bound_13⟩ := main_structure_spectral_character_approximation.single_step (L := L) k
  obtain ⟨c₂, lin_form_lower_bnd⟩ := existence_of_good_constant_approximation_extension_fiber_decomposition (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X x hcard hS hP left_kernel_of_one_minus_eps hx
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_max_right _ _)
  have h_good_regime : ∀ {G : ℕ → quotient_valid_sections L} {r i : ℕ}, E.bounded_increment_path m r G → i ≤ r → ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (G i)) (q z) :=
    fun hG hi z => ⟨hS.1, hS.2.2.1, hS.2.1, indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E (prefix_property E hG hi), hP.2.2 z⟩
  have ha : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F (t z).1)) (q z) := fun z => h_good_regime hS.2.2.2.2.1 (hP.1 z).1 z
  have hb : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F' (t z).2)) (q z) := fun z => h_good_regime hS.2.2.2.2.2.1 (hP.1 z).2 z
  let T' : product_finite_type → ∀ z : {z // z ≠ x}, vec_mod_q E.w.D (q z.1) := fun ω z => X z.1 ω
  have h_intro_15 : uniform_random_variable (fun ω => (X x ω, T' ω)) :=
    independent_family_measure.indep_equiv_map left_kernel_of_one_minus_eps (Equiv.piSplitAt x (fun z => vec_mod_q E.w.D (q z)))
  have hJs : E.family_independence (fun z : {z // z ≠ x} => X z.1) := independent_family_measure.pair_independent_snd (E := X x) (E' := T') h_intro_15
  have hXs : ∀ z : {z // z ≠ x}, uniform_random_variable (X z.1) :=
    fun z => ((indep_pi_iff (E := fun z : {z // z ≠ x} => X z.1)).1 hJs).1 z
  have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hcard
  have hfix : ∀ a : ι → bounded_measurable_function L, (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (a z) (q z)) →
      stabilizer_of_coloring T' (E.product_construction_diophantine_approximation_main_10 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) := fun a ha' =>
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.measurable_product_map hJs _
      (fun z => E.ℛ.apply_satisfies (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
      (fun z => E.ℛ.fix (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
  have divisibility_property_for_object : ∀ a : ι → bounded_measurable_function L, (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (a z) (q z)) →
      E.stewart_theorem_identity (E.product_construction_diophantine_approximation_main_10 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) :=
    fun a ha' => lin_form_lower_bnd E h_prob_indep_bound_5 m _ _ _ hcs (fun z => ha' z.1) hXs
  let a₁ : ι → bounded_measurable_function L := fun z => E.mk_word (F (t z).1)
  let b₁ : ι → bounded_measurable_function L := fun z => E.mk_word (F' (t z).2)
  unfold main_structure_spectral_character_approximation.pairwise_inner_product
  rw [fiber_decomposition_single_point E m a₁ q X left_kernel_of_one_minus_eps ha x, fiber_decomposition_single_point E m b₁ q X left_kernel_of_one_minus_eps hb x]
  rcases hx with h1 | h2
  · have h0 : E.ℛ.sieve_map_definition (E.mk_word (F (t x).1)) (q x) (X x) = 0 := by
      rw [h1, hS.2.2.2.2.1.1, evaluation_at_zero_is_zero_approximation_extension_fiber_decomposition, E.ℛ.zero]
    rw [h0, normed_smul_metric_space.midpoint_zero_left, distance_symmetry_approximation_extension_fiber_decomposition]
    refine (h_norm_bound_13 E h_approx_condition m (q x) (E.mk_word (F' (t x).2)) (X x) T' _ _ (hb x) h_intro_15 (hfix b₁ hb) (hfix a₁ ha)
      (divisibility_property_for_object b₁ hb) (divisibility_property_for_object a₁ ha)).trans (le_of_eq ?_)
    rw [distance_symmetry_approximation_extension_fiber_decomposition]
  · have h0 : E.ℛ.sieve_map_definition (E.mk_word (F' (t x).2)) (q x) (X x) = 0 := by
      rw [h2, hS.2.2.2.2.2.1.1, evaluation_at_zero_is_zero_approximation_extension_fiber_decomposition, E.ℛ.zero]
    rw [h0, normed_smul_metric_space.midpoint_zero_left]
    exact h_norm_bound_13 E h_approx_condition m (q x) (E.mk_word (F (t x).1)) (X x) T' _ _ (ha x) h_intro_15 (hfix a₁ ha) (hfix b₁ hb)
      (divisibility_property_for_object a₁ ha) (divisibility_property_for_object b₁ hb)

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition

end
