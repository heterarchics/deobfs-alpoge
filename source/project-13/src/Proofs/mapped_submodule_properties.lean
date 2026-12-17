import Proofs.finite_field_poly_bound
import Proofs.submodule_weight_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
  hilbert_nullstellensatz_core.submodule_weight_bounds
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
variable [size_parameter_class]

namespace mapped_submodule_properties

theorem alg_hom_mem_submodule_of_monomials {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) :
        ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

section evaluation_continuity_factorization
variable {L V : Type} [Fintype L] [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → witt_vector_over_Zp p}

def submodule_of_witt_evaluations (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → witt_vector_over_Zp p)
    (w : boolean_formula (move_type L V)) :
    Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) :=
  (term_to_submodule p dep N y w).map (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype

omit [Fintype L] in
theorem witt_submodule_membership_iff {w : boolean_formula (move_type L V)} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep} :
    Q ∈ submodule_of_witt_evaluations p dep N y w ↔ element_in_term_submodule p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

omit [Fintype L] in
theorem witt_submodule_meets_to_join (w w' : boolean_formula (move_type L V)) :
    submodule_of_witt_evaluations p dep N y (w ⊓ w') = submodule_of_witt_evaluations p dep N y w ⊔ submodule_of_witt_evaluations p dep N y w' :=
  Submodule.map_sup _ _ _

omit [Fintype L] in
theorem submodule_closed_under_combination {w : boolean_formula (move_type L V)} {l : List (boolean_formula (move_type L V))}
    {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep}
    (h : Q ∈ submodule_of_witt_evaluations p dep N y w) (hl : ∀ x ∈ l, Q ∈ submodule_of_witt_evaluations p dep N y x) :
    Q ∈ submodule_of_witt_evaluations p dep N y (.supList w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := witt_submodule_membership_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := witt_submodule_membership_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact witt_submodule_membership_iff.2 ⟨h1, h2, h3⟩
end evaluation_continuity_factorization

theorem submodule_monotonicity_in_index {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ}
    [Fact p.Prime] {N : ℝ}
    {y : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ Unit s → witt_vector_over_Zp p} (x : double_coset_submodule_action ι Unit s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) :
    submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y (rule_kernel_hilbert_nullstellensatz_core κ n x j) ≤
        submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y (recursive_intersection κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [recursive_intersection]
    split_ifs with h'
    · rw [witt_submodule_meets_to_join]
      exact le_sup_right
    · exact absurd j.2 h'
  | succ i _ ih =>
    rw [recursive_intersection]
    split_ifs
    · rw [witt_submodule_meets_to_join]
      exact le_sup_of_le_left ih
    · exact ih

end mapped_submodule_properties

open mapped_submodule_properties

theorem over_main_assembly_number_field_main_result_3 : mapped_submodule_properties := by
  intro h_mem_filter_2 h_intro_var_8 h_intro_var_5 h_main_hypothesis_4 h_intro_var_21 h_main_hypothesis_7 ι κ _ _ n s k c1 c2 four_element_fin_vector shifted_cl_index h_indicator_sum p _ z ρ pl g τ γ x N hA hρ _ hN _
  have main_result_39 := h_indicator_sum.le
  have hk : 1 ≤ k := by omega
  have matrix_divisibility_implies_subspace_preservation : Fintype.card Unit ≤ k := by simpa using hk
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := pos_submodule_weight_bounds_3 (s := s) hk
  have theta_s_le_theta : 3 ≤ base_scale_factor k s * N := h_indicator_sum.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have valuation_bound_submodule_2 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : k_sq_plus_k_hilbert_nullstellensatz_core k = k * k + k := by rw [k_sq_plus_k_hilbert_nullstellensatz_core]; ring
  have degree_le_x : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨entrywise_differentiability_quadratic_form_factorization, derivation_i⟩ := h_intro_var_5 ι κ n s k p ρ pl four_element_fin_vector hk hρ
  obtain ⟨r, hr⟩ : ∃ r : tree_lift_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n), r = wit_vector_polynomial_eval p n ρ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Unit → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n,
    U = fun j (_ : Unit) => map_stab p _ _ (X (pl j)) ^ g j := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ Unit s → witt_vector_over_Zp p,
    y' = dual_truncated_witt_component (s := s) (k := k) n z ρ pl := ⟨_, rfl⟩
  have hY := h_main_hypothesis_4 h_mem_filter_2 ι κ n s k c1 c2 four_element_fin_vector shifted_cl_index main_result_39 p z ρ pl N hρ
  have hπ := h_intro_var_21 h_mem_filter_2 ι κ n s k c1 c2 four_element_fin_vector shifted_cl_index main_result_39 p z ρ pl N
  have hcp := h_main_hypothesis_7 h_mem_filter_2 ι κ n s k c1 c2 four_element_fin_vector shifted_cl_index main_result_39 p z ρ pl N
  have h_k_g_snd := h_intro_var_8 ι κ Unit n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_39 (fun j _ => g j) τ γ x p N hA hN
  rw [← hr] at derivation_i hY ⊢
  rw [← hy'] at hY hπ hcp ⊢
  rw [← hU]
  have hm : ∀ j, (floor_scaled_decay k s (j + 1) N : ℝ) ≤ geometric_decay_term_power_sum_bounds k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (succ_pos_submodule_weight_bounds hk j) valuation_bound_submodule_2).le
  have H_product_rule : ∀ (j : ℕ) (P : Fin (floor_scaled_decay k s (j + 1) N) → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n),
      (∀ a, P a ∈ filtration_submodule_def p n k r τ γ U j) →
      ∏ a, pair_shift (κ := κ) (φ := Unit) (s := s) p n (P a) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, membership_equivalence_under_map]
    refine monotone_submodule_weight_bounds ?_ (power_bound_submodule_weight_bounds_2 (upper_bound_submodule_weight_bounds_2 j) _ (finprod_mem_set_pow hP))
    have h1 := mul_le_mul_of_nonneg_right (coefficient_bound_quarter (s := s) hk (j + 1)) valuation_bound_submodule_2.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ k_sq_plus_k_hilbert_nullstellensatz_core k by linarith) (by linarith)
        (mul_pos (succ_pos_submodule_weight_bounds hk j) valuation_bound_submodule_2).le
    linarith
  have hI : evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k r ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine alg_hom_mem_submodule_of_monomials (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) r) fun a ha =>
        monotone_submodule_weight_bounds ?_ (membership_equivalence_under_map.1 (derivation_i a))
    exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (floor_scaled_decay k s (i + 1) N) → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n,
          (∀ a, P a ∈ filtration_submodule_def p n k r τ γ U i) →
      ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s),
          R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (accumulated_bound k s (i + 1) * N) →
        (∏ a, pair_shift (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈
          submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y' (rule_kernel_hilbert_nullstellensatz_core κ n x i) from
    fun i P hP R h1 h2 => witt_submodule_membership_iff.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 valuation_compat
  subst hij
  have hs : 0 < s := i.pos
  have nu_nonzero_parabolic := mul_le_mul_of_nonneg_right (upper_bound_submodule_weight_bounds_3 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) valuation_bound_submodule_2.le
  have weight_bound_mul := mul_le_mul_of_nonneg_right (upper_bound_submodule_weight_bounds_3 hk hs i.2.le) valuation_bound_submodule_2.le
  have hqm : k_sq_plus_k_hilbert_nullstellensatz_core k * floor_scaled_decay k s (i + 1) N + accumulated_bound k s (i + 1) * N ≤ accumulated_bound k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (pos_submodule_weight_bounds_2 hk).le
    rw [recurrence_submodule_weight_bounds i.2]
    linarith
  have product_in_graded_ideal : (∏ a, pair_shift (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈ filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
    witt_filtration_valuation_bound.mem_set_c_with_larger_gamma (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (H_product_rule i P hP) valuation_compat) (by linarith)
  refine submodule_closed_under_combination (witt_submodule_membership_iff.2 ⟨product_in_graded_ideal, h_k_g_snd i _ P (hm i) (fun a => (hP a).1) R hR1⟩)
      fun w hw => ?_
  obtain ⟨variable_index_mapping, intertwining_structured_decomposition_partition_3, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 intertwining_structured_decomposition_partition_3
  obtain ⟨gb_result, wronskian_valuation_bounds⟩ := hA.1 i f (List.mem_filter.1 hf).2
  replace gb_result : (x.2.2.1 i f : ℕ) = g i := gb_result
  have bounded_chart_structure : g i ≤ k := gb_result ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have one_le_g_i : (1 : ℝ) ≤ g i := Nat.one_le_cast.2 wronskian_valuation_bounds
  have g_i_le_k : (g i : ℝ) ≤ k := Nat.cast_le.2 bounded_chart_structure
  show _ ∈ submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y' (((recursive_intersection κ n x i ⊓ atom_collection κ n i) ⊓ base_atom_hilbert_nullstellensatz_core κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonneg_gap k s (i + 1) (x.2.2.1 i f) + base_scale_factor k s)))
  rw [witt_submodule_meets_to_join, witt_submodule_meets_to_join, witt_submodule_meets_to_join, gb_result]
  obtain ⟨Z₀, zero_set_exists⟩ : ∃ Z₀, Z₀ = submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y' (recursive_intersection κ n x i) ⊔
    submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y' (atom_collection κ n i) ⊔ submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y'
        (base_atom_hilbert_nullstellensatz_core κ n) ⊔
    submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonneg_gap k s (i + 1) (g i) + base_scale_factor k s))) :=
          ⟨_, rfl⟩
  have shifted_embedding_plus : submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y' (recursive_intersection κ n x i) ≤ Z₀ :=
    zero_set_exists ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have h_sub_le_z0 : submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y' (atom_collection κ n i) ≤ Z₀ :=
    zero_set_exists ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have mapped_submodule_le_z0 : submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y' (base_atom_hilbert_nullstellensatz_core κ n) ≤ Z₀ :=
      zero_set_exists ▸ le_sup_of_le_left le_sup_right
  have cross_block_apply : submodule_of_witt_evaluations p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (nonneg_gap k s (i + 1) (g i) + base_scale_factor k s))) ≤ Z₀ :=
    zero_set_exists ▸ le_sup_right
  rw [← zero_set_exists]
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ pair_shift (κ := κ) (φ := Unit) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (pair_shift (κ := κ) (φ := Unit) (s := s) p n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← morphism_evaluation_at_points]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * base_scale_factor k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, floor_scaled_decay k s (a + 1) N := ⟨_, rfl⟩
  have exponential_size_bound : 3 * base_scale_factor k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have product_le_exponential : (b : ℝ) ≤ 3 * base_scale_factor k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * base_scale_factor k s * N by positivity)]
  have s2_computable : (c : ℝ) ≤ 1 + 2 * geometric_decay_term_power_sum_bounds k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (sum_bound_submodule_weight_bounds hk i.2.le) valuation_bound_submodule_2.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : geometric_decay_term_power_sum_bounds k s (i + 1) * N < floor_scaled_decay k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := growth_submodule_weight_bounds hk i.2
  have s2 := epsilon_bound_le_two_lambda hk i.2
  have mul_le_mul_right_4 := mul_le_mul_of_nonneg_right s1 valuation_bound_submodule_2.le
  have h_mul_le_mul_6 := mul_le_mul_of_nonneg_right s2 valuation_bound_submodule_2.le
  obtain ⟨E, hE⟩ : ∃ E, floor_scaled_decay k s (i + 1) N = E + b + c := by
    have : b + c ≤ floor_scaled_decay k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ floor_scaled_decay k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨floor_scaled_decay k s (i + 1) N - (b + c), by omega⟩
  have h_k_exists : (floor_scaled_decay k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have schwarz_lemma_monotonicity : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have index_three : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [h_k_exists, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ evaluation_submodule_bounded_height_framework p _ n k r ⊔ null p _ n k r τ γ U i) * weight_le_submodule_graded_ideal_witt_constructions_2
      p _ _ 1 k) ^
      floor_scaled_decay k s (i + 1) N ≤ Z := by
    rw [hE]
    refine join_power_bound (y := k * k) ?_ hI ((null_upper_bound_submodule_weight_bounds i).trans (monotone_submodule_weight_bounds degree_le_x)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact monotone_submodule_weight_bounds (mul_le_mul_of_nonneg_right g_i_le_k (by linarith))
          (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_equivalence_under_map.1 (entrywise_differentiability_quadratic_form_factorization i i.2)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((morphism_evaluation_at_points _).2 ?_)
      have hg : nonneg_gap k s (i + 1) (g i) = g i *
          (geometric_decay_term_power_sum_bounds k s (i + 1) - 2 * geometric_decay_term_power_sum_bounds k s i - 4 * base_scale_factor k s) - 4 * base_scale_factor k s := by
        rw [nonneg_gap, gap_expression, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤
            geometric_decay_term_power_sum_bounds k s (i + 1) - 2 * geometric_decay_term_power_sum_bounds k s i - 4 * base_scale_factor k s by linarith) one_le_g_i
        linarith
      have := witt_submodule_membership_iff.2 (hπ i (nonneg_gap k s (i + 1) (g i)) (g i * E) _ _ (le_max_left _ _) (by
        have h1 : (geometric_decay_term_power_sum_bounds k s (i + 1) - 2 * geometric_decay_term_power_sum_bounds k s i - 4 * base_scale_factor k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i)
        rw [hg]; push_cast; linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_equivalence_under_map.2 hC) valuation_compat) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g_i_le_k schwarz_lemma_monotonicity)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [witt_submodule_meets_to_join] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le h_sub_le_z0 cross_block_apply this
    · rw [evaluation_submodule_bounded_height_framework, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine alg_hom_mem_submodule_of_monomials (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) r)
          (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (morphism_evaluation_at_points _).2 ?_
      have h1 := mem_closed_superlevel_iff.1 (power_bound_submodule_weight_bounds_3 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 (power_bound_submodule_weight_bounds_2 inf_le_right b hB) a ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := witt_submodule_membership_iff.2 (hY i a _ _ (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_equivalence_under_map.2 hC) valuation_compat)
          (by push_cast; linarith))
      rw [witt_submodule_meets_to_join] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le h_sub_le_z0 mapped_submodule_le_z0 this
    · rw [hc]
      refine inductive_bound_with_weights (fun a => floor_scaled_decay k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine product_mem_implies_pow_le (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (morphism_evaluation_at_points _).2 ?_) ha
      have hC' : C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine monotone_submodule_weight_bounds ?_ hC
        have := mul_le_mul_of_nonneg_left degree_le_x c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (H_product_rule j P' hP') valuation_compat)
          (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (pair_shift p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J left_kernel_of_one_minus_eps => ?_)).1 (h_sub_le_z0 (witt_submodule_membership_iff.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine shifted_embedding_plus (submodule_monotonicity_in_index x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ (⟨j, hjs⟩ : Fin s))) (linear_weighted_base k s (i + 1) * N) :=
            mem_closed_sublevel_iff.2 fun a ha =>
          (weighted_sum_monotone_in_weights (monotonicity_in_index_submodule_weight_bounds (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (mem_closed_sublevel_iff.1 hR1 a ha)
        refine monotone_submodule_weight_bounds ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ((hS J left_kernel_of_one_minus_eps).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (monotone_decreasing_bound hk (show j + 1 < i + 1 by omega) i.2) valuation_bound_submodule_2.le
        show _ ≤ linear_weighted_base k s (j + 1) * N
        linarith
      · refine monotone_submodule_weight_bounds ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hS J left_kernel_of_one_minus_eps).2.1 valuation_compat)
        have := mul_le_mul_of_nonneg_right (antitone_submodule_weight_bounds hk (show j + 1 ≤ i from hj) i.2.le) valuation_bound_submodule_2.le
        show _ ≤ accumulated_bound k s (j + 1) * N
        linarith
  exact hle (finprod_mem_set_pow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
