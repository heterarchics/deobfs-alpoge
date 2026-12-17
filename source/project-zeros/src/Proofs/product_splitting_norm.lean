module
public import Proofs.diophantine_approximation_stability
public import Proofs.diophantine_approx_bounds
public import Proofs.independent_sum_decompose
public import Proofs.product_pairwise_distance
public import Proofs.operator_norm_and_concentration
public import Proofs.reachability_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace product_splitting_and_norm_properties

def family_split_equiv {ν : Type} [DecidableEq ν] (C : ν → Type) (Γ : Type) (i₀ : ν) :
    Γ × (∀ i, C i) ≃ C i₀ × (Γ × ∀ j : {i // i ≠ i₀}, C j.1) where
  toFun p := (p.2 i₀, p.1, fun j => p.2 j.1)
  invFun r := (r.2.1, fun i => if h : i = i₀ then cast (congrArg C h.symm) r.1 else r.2.2 ⟨i, h⟩)
  left_inv p := by
    obtain ⟨g, f⟩ := p
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv r := by
    obtain ⟨x, g, f⟩ := r
    refine Prod.ext (by simp) (Prod.ext rfl (funext fun j => ?_))
    simp [j.2]

theorem weight_subadditive_binary {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h1 := normed_smul_metric_space.norm_sq_expansion x y
  have h2 := normed_smul_metric_space.inner_le_norm_mul_norm_normed_cone_structure_3 x y
  have h3 := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 x
  have h4 := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 y
  have h5 := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (x ⊞₂ y)
  have reduction_coordinate_height_dichotomy : norm_from_origin (x ⊞₂ y) ^ 2 ≤ (norm_from_origin x + norm_from_origin y) ^ 2 := by nlinarith [le_abs_self (inner_product_form x y)]
  exact (pow_le_pow_iff_left₀ h5 (by positivity) two_ne_zero).1 reduction_coordinate_height_dichotomy

theorem concentration_monotone {h : Ext L} {ρ ρ' o o' : ℝ} {z : h.W.M.F} (hz : approximable_within_error h ρ o z) (hρ : ρ ≤ ρ') (ho : o ≤ o') :
    approximable_within_error h ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := hz
  exact ⟨z', hz'.mono hρ, hd.trans ho⟩

end product_splitting_and_norm_properties

open product_splitting_and_norm_properties

theorem main_counting_bound_crt_combining_and_approximation_framework : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (is_bounded_element_bounded_integer_matrix_constructions : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) {Γ : Type} [Fintype Γ] (T' : product_finite_type → Γ) (v : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) →
      uniform_random_variable (fun ω => (T' ω, fun i => is_bounded_element_bounded_integer_matrix_constructions i ω)) → stabilizer_of_coloring T' v →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions)) v ≤ norm_from_origin v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := weighted_triangle_inequality (L := L) (κ + 3) (k + κ)
  obtain ⟨nat_matrix_to_real, hR⟩ := sqrt_scale_approximation (L := L)
  obtain ⟨scalar_multiple_of_set_sequence, hT⟩ := convex_combination_bound_diophantine_approximation_main_10 (L := L) κ
  obtain ⟨cN, hN⟩ := reachability_bound.reduction_bound_le_T (L := L)
  refine ⟨cS + nat_matrix_to_real + scalar_multiple_of_set_sequence + cN + κ + 2, ?_⟩
  intro E hE ν _ _ m b q _ is_bounded_element_bounded_integer_matrix_constructions Γ _ T' v hν hb hU boolean_component_weight
  have ok : ∀ c' : ℕ, c' ≤ cS + nat_matrix_to_real + scalar_multiple_of_set_sequence + cN + κ + 2 → E.valid_encoding_structure_conditional_midpoint_protocol c' := fun c' h => main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono h hE
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos analytic_approx
  have hZT : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ jac_det_field (by omega : κ ≤ cS + nat_matrix_to_real + scalar_multiple_of_set_sequence + cN + κ + 2)) hE.2.1
  have h_transfer_zero : E.S.residual_map (0 : E.w.W.M.F) = 0 := by
    have h : E.S.residual_map ((0 : ℝ≥0) • (0 : E.w.W.M.F)) = (0 : ℝ≥0) • E.S.residual_map 0 :=
      spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_homogeneity E.S _ _
    rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at h
    exact h
  have key : ∀ n : ℕ, ∀ (μ : Type) [Fintype μ] [DecidableEq μ], Fintype.card μ = n →
      ∀ (b : μ → bounded_measurable_function L) (q : μ → ℕ) [∀ i, NeZero (q i)] (is_bounded_element_bounded_integer_matrix_constructions : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)),
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) →
      uniform_random_variable (fun ω => (T' ω, fun i => is_bounded_element_bounded_integer_matrix_constructions i ω)) →
      norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions) ≤ Fintype.card μ * E.Z ^ 2 ∧
      (0 < Fintype.card μ → approximable_within_error E.w.toExt (Fintype.card μ * Real.sqrt E.sc.T)
        (Fintype.card μ * (E.sc.T ^ 3)⁻¹) (E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions)) ∧
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions)) v ≤ Fintype.card μ * (norm_from_origin v * (E.Z ^ (k + κ))⁻¹) := by
    intro n
    induction n with
    | zero =>
      intro μ _ _ hμ b q _ is_bounded_element_bounded_integer_matrix_constructions _ _ _
      have h_e_eq_zero : E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions = 0 := by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 hμ)
        simp [main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, span_of_finset_pairwise, h]
      refine ⟨?_, fun h => by omega, ?_⟩
      · rw [h_e_eq_zero, hμ]; simp
      · rw [h_e_eq_zero, h_transfer_zero, hμ]; simp
    | succ n ih =>
      intro μ _ _ hμ b q _ is_bounded_element_bounded_integer_matrix_constructions hcard hb hU
      obtain ⟨i₀⟩ : Nonempty μ := Fintype.card_pos_iff.1 (by omega)
      have h_antidiag_card_bound : Fintype.card {i : μ // i ≠ i₀} = n := by
        have h := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
        rw [Fintype.card_option] at h
        omega
      have h_card_bound_43 : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.Z ^ κ := by
        refine le_trans ?_ hcard
        rw [h_antidiag_card_bound, hμ]
        push_cast
        linarith
      have h_cong_lift : ∀ i, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (b i) := fun i =>
        ⟨(hb i).1, (hb i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hb i).2.2.2.1⟩
      have cubic_diophantine_bound_for_helper_fn : uniform_random_variable (fun ω i => is_bounded_element_bounded_integer_matrix_constructions i ω) := independent_family_measure.pair_independent_snd (E := T') hU
      have h_indep_subset : ∀ i, uniform_random_variable (is_bounded_element_bounded_integer_matrix_constructions i) := fun i => (indep_pi_iff.1 cubic_diophantine_bound_for_helper_fn).1 i
      have hy : ∀ i, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (b i) (q i) (is_bounded_element_bounded_integer_matrix_constructions i)) := fun i =>
        E.ℛ.apply_satisfies (is_bounded_element_bounded_integer_matrix_constructions i) (h_cong_lift i) (hb i).2.2.2.2 (h_indep_subset i)
      have hf : ∀ i, stabilizer_of_coloring (is_bounded_element_bounded_integer_matrix_constructions i) (E.ℛ.sieve_map_definition (b i) (q i) (is_bounded_element_bounded_integer_matrix_constructions i)) := fun i =>
        E.ℛ.fix (is_bounded_element_bounded_integer_matrix_constructions i) (h_cong_lift i) (hb i).2.2.2.2 (h_indep_subset i)
      let e : Option {i : μ // i ≠ i₀} ≃ μ := Equiv.optionSubtypeNe i₀
      have hA : uniform_random_variable (fun o (j : Option {i : μ // i ≠ i₀}) => is_bounded_element_bounded_integer_matrix_constructions (e j) o) :=
        independent_family_measure.indep_equiv_map cubic_diophantine_bound_for_helper_fn (Equiv.piCongrLeft' (fun i => vec_mod_q E.w.D (q i)) e.symm)
      have hC : uniform_random_variable (fun ω => (is_bounded_element_bounded_integer_matrix_constructions i₀ ω, (T' ω, fun j : {i : μ // i ≠ i₀} => is_bounded_element_bounded_integer_matrix_constructions j.1 ω))) :=
        independent_family_measure.indep_equiv_map hU (family_split_equiv (fun i => vec_mod_q E.w.D (q i)) Γ i₀)
      have hB : uniform_random_variable (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => is_bounded_element_bounded_integer_matrix_constructions j.1 ω)) :=
        independent_family_measure.pair_independent_snd hC
      obtain ⟨z, z_def⟩ : ∃ z, z = E.product_construction_diophantine_approximation_main_10 (fun j : {i : μ // i ≠ i₀} => b j.1) (fun j => q j.1)
          (fun j => is_bounded_element_bounded_integer_matrix_constructions j.1) := ⟨_, rfl⟩
      have hsplit : E.product_construction_diophantine_approximation_main_10 b q is_bounded_element_bounded_integer_matrix_constructions = E.ℛ.sieve_map_definition (b i₀) (q i₀) (is_bounded_element_bounded_integer_matrix_constructions i₀) ⊞₂ z := by
        rw [z_def]
        unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
        rw [← sieve_data_structure_spectral_character_approximation.product_invariant_under_equiv cubic_diophantine_bound_for_helper_fn (fun i => E.ℛ.sieve_map_definition (b i) (q i) (is_bounded_element_bounded_integer_matrix_constructions i)) hy hf e]
        rw [sieve_data_structure_spectral_character_approximation.option_indexed_sum_decomposition (X := fun j o => is_bounded_element_bounded_integer_matrix_constructions (e j) o) hA ((fun i => E.ℛ.sieve_map_definition (b i) (q i) (is_bounded_element_bounded_integer_matrix_constructions i)) ∘ e)
          (fun j => hy (e j)) (fun j => hf (e j))]
        all_goals rfl
      obtain ⟨h_result_17, h_inductive_step_3, h_inductive⟩ := ih {i : μ // i ≠ i₀} h_antidiag_card_bound (fun j => b j.1) (fun j => q j.1)
        (fun j => is_bounded_element_bounded_integer_matrix_constructions j.1) h_card_bound_43 (fun j => hb j.1) hB
      rw [← z_def] at h_result_17 h_inductive_step_3 h_inductive
      have norm_nonneg_z : Fintype.card {i : μ // i ≠ i₀} = 0 → z = 0 := fun h0 => by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 h0)
        rw [z_def]
        simp [main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, span_of_finset_pairwise, h]
      have hR₀ := hR E (ok _ (by omega)) m (q i₀) (b i₀) (is_bounded_element_bounded_integer_matrix_constructions i₀) (hb i₀) (h_indep_subset i₀)
      have h_t_apply := hT E (ok _ (by omega)) (ν := {i : μ // i ≠ i₀}) (μ := Empty) m (fun j => b j.1)
        (fun j => q j.1) (fun j => is_bounded_element_bounded_integer_matrix_constructions j.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
        h_card_bound_43 (by rw [Fintype.card_eq_zero]; simpa using pow_nonneg h_z_nonneg.le κ) (fun j => hb j.1)
        (fun j => h_indep_subset j.1) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have w_matrix_bound : E.stewart_theorem_identity z := by
        rw [z_def]
        simpa [span_of_finset_pairwise, main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, one_smul] using h_t_apply
      have h_kappa_in_set : norm_from_origin z ≤ E.Z ^ (κ + 3) := by
        calc norm_from_origin z ≤ _ := h_result_17
          _ ≤ E.Z ^ κ * E.Z ^ 2 := mul_le_mul_of_nonneg_right h_card_bound_43 (by positivity)
          _ ≤ E.Z ^ (κ + 3) := by rw [← pow_add]; exact pow_le_pow_right₀ jac_det_field (by omega)
      have h_good_ring_2 : approximable_within_error E.w.toExt (E.Z ^ (κ + 3) * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z := by
        rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · have h1 := sieve_data_structure_spectral_character_approximation.diophantine_approx_scalar_mult (κ := 0) zero_le_one hR₀
          rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, ← norm_nonneg_z h0] at h1
          exact concentration_monotone h1 (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ jac_det_field))
            (inv_anti₀ (pow_pos valuation_subring_integral 2) (pow_le_pow_right₀ analytic_approx (by norm_num)))
        · refine concentration_monotone (h_inductive_step_3 hpos) ?_ ?_
          · exact mul_le_mul_of_nonneg_right (le_trans h_card_bound_43 (pow_le_pow_right₀ jac_det_field (by omega)))
              (Real.sqrt_nonneg _)
          · have hc : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.sc.T := le_trans h_card_bound_43 hZT
            have h3 : E.sc.T * (E.sc.T ^ 3)⁻¹ = (E.sc.T ^ 2)⁻¹ := by
              field_simp
            rw [← h3]
            exact mul_le_mul_of_nonneg_right hc (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le 3))
      have h_indep_action : uniform_random_variable (fun ω (j : {i : μ // i ≠ i₀}) => is_bounded_element_bounded_integer_matrix_constructions j.1 ω) := independent_family_measure.pair_independent_snd hB
      have hfz : stabilizer_of_coloring (fun ω (j : {i : μ // i ≠ i₀}) => is_bounded_element_bounded_integer_matrix_constructions j.1 ω) z := by
        rw [z_def]
        exact sieve_data_structure_spectral_character_approximation.measurable_product_map h_indep_action (fun j => E.ℛ.sieve_map_definition (b j.1) (q j.1) (is_bounded_element_bounded_integer_matrix_constructions j.1)) (fun j => hy j.1)
          (fun j => hf j.1)
      have h_normalized_ratio : stabilizer_of_coloring (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => is_bounded_element_bounded_integer_matrix_constructions j.1 ω)) z :=
        hfz.mono (fun ω ω' h => congrArg Prod.snd h)
      have h_f : stabilizer_of_coloring (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => is_bounded_element_bounded_integer_matrix_constructions j.1 ω)) v :=
        boolean_component_weight.mono (fun ω ω' h => congrArg Prod.fst h)
      have reduce_polynomial_identity_to_S := hS E (ok _ (by omega)) m (q i₀) (b i₀) (is_bounded_element_bounded_integer_matrix_constructions i₀)
        (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => is_bounded_element_bounded_integer_matrix_constructions j.1 ω)) z v (hb i₀) hC h_normalized_ratio h_f w_matrix_bound.1.1 h_kappa_in_set h_good_ring_2
      have card_mu_succ : (Fintype.card μ : ℝ) = Fintype.card {i : μ // i ≠ i₀} + 1 := by
        rw [hμ, h_antidiag_card_bound]; push_cast; ring
      rw [hsplit, card_mu_succ]
      refine ⟨?_, fun _ => ?_, ?_⟩
      · calc norm_from_origin (E.ℛ.sieve_map_definition (b i₀) (q i₀) (is_bounded_element_bounded_integer_matrix_constructions i₀) ⊞₂ z)
            ≤ norm_from_origin (E.ℛ.sieve_map_definition (b i₀) (q i₀) (is_bounded_element_bounded_integer_matrix_constructions i₀)) + norm_from_origin z := weight_subadditive_binary _ _
          _ ≤ E.Z ^ 2 + Fintype.card {i : μ // i ≠ i₀} * E.Z ^ 2 :=
            add_le_add (hN E (ok _ (by omega)) m (q i₀) (b i₀) (is_bounded_element_bounded_integer_matrix_constructions i₀) (hb i₀) (h_indep_subset i₀)) h_result_17
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * E.Z ^ 2 := by ring
      · rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · rw [norm_nonneg_z h0, normed_smul_metric_space.op_zero_right, h0]
          simpa using hR₀
        · exact concentration_monotone (sieve_data_structure_spectral_character_approximation.diophantine_approx_additive hR₀ (h_inductive_step_3 hpos)) (le_of_eq (by ring)) (le_of_eq (by ring))
      · calc _ ≤ inner_product_form (E.S.residual_map z) v + norm_from_origin v * (E.Z ^ (k + κ))⁻¹ := reduce_polynomial_identity_to_S
          _ ≤ Fintype.card {i : μ // i ≠ i₀} * (norm_from_origin v * (E.Z ^ (k + κ))⁻¹) + norm_from_origin v * (E.Z ^ (k + κ))⁻¹ := by
            linarith [h_inductive]
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * (norm_from_origin v * (E.Z ^ (k + κ))⁻¹) := by ring
  obtain ⟨-, -, hI⟩ := key _ ν rfl b q is_bounded_element_bounded_integer_matrix_constructions hν hb hU
  have norm_sq_le_bound : 0 ≤ norm_from_origin v * (E.Z ^ (k + κ))⁻¹ :=
    mul_nonneg (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 v) (inv_nonneg.2 (pow_nonneg h_z_nonneg.le _))
  calc _ ≤ Fintype.card ν * (norm_from_origin v * (E.Z ^ (k + κ))⁻¹) := hI
    _ ≤ E.Z ^ κ * (norm_from_origin v * (E.Z ^ (k + κ))⁻¹) := mul_le_mul_of_nonneg_right hν norm_sq_le_bound
    _ = norm_from_origin v * (E.Z ^ k)⁻¹ := by
      have h1 := pow_pos h_z_nonneg κ
      have h2 := pow_pos h_z_nonneg k
      rw [pow_add]
      field_simp

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework

end
