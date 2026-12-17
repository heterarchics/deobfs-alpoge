module
public import Proofs.tensor_solution_construction
public import Proofs.smoothness_shift_bound
public import Proofs.cone_eval_mod_p
public import Proofs.cone_decomposition_validity
public import Proofs.cone_inner_product_bound
public import Proofs.cone_construction_properties
public import Proofs.cone_set_integrability
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.independence_factorization
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.cone_support_smoothness

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem membership_monotone_subset {G G' : Set W.M.F} (h : G ⊆ G') {y : W.M.F} (hy : modal_closure_inductive G y) : modal_closure_inductive G' y := by
  induction hy with
  | pt hx => exact modal_closure_inductive.pt (h hx)
  | box _ _ ih₁ ih₂ => exact modal_closure_inductive.box ih₁ ih₂

theorem set_monotone_in_interval {J J' : Set ℝ} (h : J ⊆ J') : solution_set_definition S n Z J ⊆ solution_set_definition S n Z J' := by
  rintro x ⟨t, u, ht, htJ, rfl⟩
  exact ⟨t, u, ht, fun i j μ hμ => htJ i j μ fun h_mem_proof => hμ (h h_mem_proof), rfl⟩

theorem of_measurable_set_closure_properties (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {J : Set ℝ} {y : W.M.F} (hy : modal_closure_inductive (solution_set_definition S n Z J) y) :
    stabilizer_of_coloring Z y := by
  induction hy with
  | pt hx =>
    obtain ⟨t, u, ht, -, rfl⟩ := hx
    exact cone_eval_is_nonneg S ht one_point_weighted_sum_probabilistic_independence_bounds u
  | box _ _ ih₁ ih₂ => exact cone_closed_under_binary_op ih₁ ih₂

theorem nonneg_of_positive_semidefinite_form (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {t : mono_data r} (ht : all_satisfy_predicate n t) (u : option_int_type) {Y : W.M.F}
    (hY : stabilizer_of_coloring Z Y) : 0 ≤ inner_product_form (cone_family_by_option_int S n t Z u) Y :=
  cone_eval_pairing_nonneg S ht one_point_weighted_sum_probabilistic_independence_bounds u (hY.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds.1)

theorem indicator_constant_measurable {I : Set ℝ} (hI : MeasurableSet I) (c : ℝ≥0) :
    decreasing_truncated_sequence_prop n (truncate_at_j n (I.indicator fun _ => c)) :=
  cone_unit_satisfies (measurable_const.indicator hI)
    ⟨c, fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => by positivity)⟩ le_rfl

theorem operator_identity_on_constants (hW : prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    kernel_quotient_path_construction W Z = cone_module_from_family S n (fun _ => truncate_at_j n 1) Z := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hc : ∀ α, uniform_random_variable fun ω => Z ω α := fun α => ((indep_pi_iff (E := fun α ω => Z ω α)).1 one_point_weighted_sum_probabilistic_independence_bounds).1 α
  rw [indep_conditional_expectation_factorization (e := fun α ω => Z ω α) one_point_weighted_sum_probabilistic_independence_bounds Finset.univ fun ω ω' => by simp [funext_iff]]
  simp only [cone_module_from_family]
  refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
  rw [cone_constant_one_identity S hW le_rfl (hc α)]
  congr 1
  funext ω
  exact (ZMod.natCast_zmod_val _).symm

theorem partition_of_unity_decomposition_cone_support_smoothness (I : Set ℝ) :
    (fun _ : Fin (r + 1) => truncate_at_j n (1 : ℝ → ℝ≥0)) =
      (fun _ => truncate_at_j n (I.indicator fun _ => 1)) + fun _ => truncate_at_j n (Iᶜ.indicator fun _ => 1) := by
  funext α m μ
  simp only [Pi.add_apply, truncate_at_j]
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
  · simp

theorem integral_eq_on_complement_support {I : Set ℝ} {t : mono_data r} (ht : tensor_vanishes_outside_set Iᶜ t) :
    cone_pairing_sum p n (fun _ => truncate_at_j n 1) t = cone_pairing_sum p n (fun _ => truncate_at_j n (Iᶜ.indicator fun _ => 1)) t := by
  unfold cone_pairing_sum cross_sum_p_adic
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
  have hm' : m < n := Finset.mem_range.1 hm
  unfold inner_product_module_map_teichmuller
  congr 1
  funext μ
  simp only [truncate_at_j, if_pos hm', additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply]
  by_cases hμ : μ ∈ I
  · have h0 : t i m μ = 0 := ht i m μ (by simpa using hμ)
    simp [h0]
  · simp only [Set.indicator]
    split_ifs <;> simp_all

theorem sub_add_le_implies_nonpos {F a b Y : W.M.F} (hF : F = a ⊞₂ b) (h : inner_product_form F Y ≤ inner_product_form b Y) : inner_product_form a Y ≤ 0 := by
  have h2 := additive_pairing Y a b
  rw [← hF, inner_symm_normed_cone_structure Y a, inner_symm_normed_cone_structure Y b, inner_symm_normed_cone_structure Y F] at h2
  linarith

theorem bound_complement (hW : prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {I : Set ℝ} (hI : MeasurableSet I)
    {Y : W.M.F} (hY : modal_closure_inductive (solution_set_definition S n Z Iᶜ) Y) :
    inner_product_form (cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (I.indicator fun _ => 1)) Z) Y ≤ 0 := by
  have h_b_in_ideal := indicator_constant_measurable (n := n) hI 1
  have h_base_param_eq := indicator_constant_measurable (n := n) hI.compl 1
  have h1 : decreasing_truncated_sequence_prop n (truncate_at_j n (1 : ℝ → ℝ≥0)) :=
    cone_unit_satisfies measurable_const ⟨1, fun _ => le_rfl⟩ le_rfl
  have h_one_in_sup : all_satisfy_predicate n (fun _ : Fin (r + 1) => truncate_at_j n (1 : ℝ → ℝ≥0)) := fun _ => h1
  have twisted_period_cond : all_satisfy_predicate n (fun _ : Fin (r + 1) => truncate_at_j n (Iᶜ.indicator fun _ => (1 : ℝ≥0))) := fun _ => h_base_param_eq
  have hF : kernel_quotient_path_construction W Z = cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (I.indicator fun _ => 1)) Z ⊞₂
      cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (Iᶜ.indicator fun _ => 1)) Z := by
    rw [operator_identity_on_constants S hW one_point_weighted_sum_probabilistic_independence_bounds, partition_of_unity_decomposition_cone_support_smoothness I]
    exact additive_rational_approximation_construction S (fun _ => h_b_in_ideal) (fun _ => h_base_param_eq) one_point_weighted_sum_probabilistic_independence_bounds
  have key : ∀ {y : W.M.F}, modal_closure_inductive (solution_set_definition S n Z Iᶜ) y → stabilizer_of_coloring Z y ∧
      inner_product_form (kernel_quotient_path_construction W Z) y ≤ inner_product_form (cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      obtain ⟨t, u, ht, h_is_integral_3, rfl⟩ := hx
      refine ⟨cone_eval_is_nonneg S ht one_point_weighted_sum_probabilistic_independence_bounds u, le_of_eq ?_⟩
      rw [operator_identity_on_constants S hW one_point_weighted_sum_probabilistic_independence_bounds, ← cone_eval_constant_poly S h_one_in_sup (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds u,
        ← cone_eval_constant_poly S twisted_period_cond (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds u, cross_eval_same_residue S h_one_in_sup ht one_point_weighted_sum_probabilistic_independence_bounds u, cross_eval_same_residue S twisted_period_cond ht one_point_weighted_sum_probabilistic_independence_bounds u]
      exact integral_eq_on_complement_support h_is_integral_3
    | box _ _ ih₁ ih₂ =>
      refine ⟨cone_closed_under_binary_op ih₁.1 ih₂.1, ?_⟩
      rw [measure_additive_on_valuation one_point_weighted_sum_probabilistic_independence_bounds ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (additive_pairing _ _ _)
  exact sub_add_le_implies_nonpos hF (key hY).2

theorem associativity_of_boxplus {x y z : W.M.F} (h : inner_product_form x (y ⊞₂ z) ≤ inner_product_form x y + inner_product_form x z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hu : norm_from_origin ((x ⊞₂ y) ⊞₂ z) ^ 2 =
      norm_from_origin x ^ 2 + norm_from_origin y ^ 2 + 2 * inner_product_form x y + norm_from_origin z ^ 2 + 2 * inner_product_form (x ⊞₂ y) z := by
    rw [norm_sq_expansion, norm_sq_expansion]
  have boolean_component_weight : norm_from_origin (x ⊞₂ (y ⊞₂ z)) ^ 2 =
      norm_from_origin x ^ 2 + (norm_from_origin y ^ 2 + norm_from_origin z ^ 2 + 2 * inner_product_form y z) + 2 * inner_product_form x (y ⊞₂ z) := by
    rw [norm_sq_expansion, norm_sq_expansion]
  have homogeneous_component_id : ∀ a : W.M.F, inner_product_form a a = norm_from_origin a ^ 2 := fun a => by simp only [normed_smul_metric_space.inner_product_form, dist_self]; ring
  have h1 := additive_pairing ((x ⊞₂ y) ⊞₂ z) x (y ⊞₂ z)
  have h2 := additive_pairing ((x ⊞₂ y) ⊞₂ z) y z
  have h3 := additive_pairing x (x ⊞₂ y) z
  have h_g3_fixed := additive_pairing x x y
  have h4 := additive_pairing y (x ⊞₂ y) z
  have h_a4_ne_zero := additive_pairing y y x
  have h5 := additive_pairing z (x ⊞₂ y) z
  rw [op_commutativity y x] at h_a4_ne_zero
  have hd : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = norm_from_origin ((x ⊞₂ y) ⊞₂ z) ^ 2 +
      norm_from_origin (x ⊞₂ (y ⊞₂ z)) ^ 2 - 2 * inner_product_form ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) := by
    simp only [normed_smul_metric_space.inner_product_form]; ring
  have hc1 := inner_symm_normed_cone_structure ((x ⊞₂ y) ⊞₂ z) x
  have norm_inv_two_complex_le_one := inner_symm_normed_cone_structure ((x ⊞₂ y) ⊞₂ z) y
  have hc3 := inner_symm_normed_cone_structure ((x ⊞₂ y) ⊞₂ z) z
  have h_c_sq_bound := inner_symm_normed_cone_structure y x
  have h_applied_6 := inner_symm_normed_cone_structure (x ⊞₂ y) z
  have hxx := homogeneous_component_id x
  have h_eval_pair := homogeneous_component_id y
  have z_decomposition := homogeneous_component_id z
  have hle : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 ≤ 0 := by linarith
  have h0 : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

end spectral_character_approximation.lattice_approximation_constructions.cone_support_smoothness

namespace spectral_character_approximation.lattice_approximation_constructions

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem nonpos_under_complement_support (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {I : Set ℝ}
    (hI : MeasurableSet I) {t : mono_data r} (ht : all_satisfy_predicate n t) (h_is_integral_3 : tensor_vanishes_outside_set I t) (u : option_int_type) {Y : W.M.F}
    (hY : modal_closure_inductive (solution_set_definition S n Z Iᶜ) Y) :
    inner_product_form (cone_family_by_option_int S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := cone_support_smoothness.indicator_constant_measurable (n := n) hI c
  have hle : ∀ i m μ, t i m μ ≤ truncate_at_j n (I.indicator fun _ => c) m μ := by
    intro i m μ
    simp only [truncate_at_j]
    split_ifs with hm
    · by_cases hμ : μ ∈ I
      · rw [Set.indicator_of_mem hμ]
        exact (hB i m μ).trans (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i))
      · rw [h_is_integral_3 i m μ hμ]
        positivity
    · simp [(ht i).2.2.2 m (not_lt.1 hm)]
  have stabilizer_shifted := cone_support_smoothness.of_measurable_set_closure_properties S one_point_weighted_sum_probabilistic_independence_bounds hY
  have h1 := cone_support_smoothness.smoothness_bound_via_cone S one_point_weighted_sum_probabilistic_independence_bounds ht hη hle u one_point_weighted_sum_probabilistic_independence_bounds.1 stabilizer_shifted
  have aeval_homogeneous_scaling_span_integrality_transcendence : cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (I.indicator fun _ => c)) Z =
      c • cone_module_from_family S n (fun _ : Fin (r + 1) => truncate_at_j n (I.indicator fun _ => 1)) Z := by
    rw [← smul_rational_approximation_construction S (fun _ => cone_support_smoothness.indicator_constant_measurable hI 1) c one_point_weighted_sum_probabilistic_independence_bounds]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, truncate_at_j]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [aeval_homogeneous_scaling_span_integrality_transcendence, inner_smul_left_nnreal] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (cone_support_smoothness.bound_complement S hW one_point_weighted_sum_probabilistic_independence_bounds hI hY))

theorem pythagorean_sum_of_independent_terms (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {κ : Type} (s : Finset κ)
    (I : κ → Set ℝ) (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I)
    (t : κ → mono_data r) (ht : ∀ k, all_satisfy_predicate n (t k)) (h_is_integral_3 : ∀ k, tensor_vanishes_outside_set (I k) (t k)) (u : κ → option_int_type) :
    norm_from_origin (span_of_finset_pairwise s fun k => cone_family_by_option_int S n (t k) Z (u k)) ^ 2 = ∑ k ∈ s, norm_from_origin (cone_family_by_option_int S n (t k) Z (u k)) ^ 2 := by
  classical
  have h_intro_33 : ∀ (l : List κ) (J : Set ℝ), l ≠ [] → (∀ k ∈ l, tensor_vanishes_outside_set J (t k)) →
      modal_closure_inductive (solution_set_definition S n Z J) ((l.map fun k => cone_family_by_option_int S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l J
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons k l ih =>
      intro _ hl
      have hk : cone_family_by_option_int S n (t k) Z (u k) ∈ solution_set_definition S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
      by_cases kernel_nonzero_2 : l = []
      · subst kernel_nonzero_2
        simpa using modal_closure_inductive.pt hk
      · exact modal_closure_inductive.box (modal_closure_inductive.pt hk) (ih kernel_nonzero_2 fun j hj => hl j (by simp [hj]))
  have log_bound_8 : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      norm_from_origin ((l.map fun k => cone_family_by_option_int S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => norm_from_origin (cone_family_by_option_int S n (t k) Z (u k)) ^ 2).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp [norm_from_origin]
    | cons k l ih =>
      intro hnd hs
      have h_not_diff := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [norm_sq_expansion, ih h_not_diff.2 fun j hj => hs j (by simp [hj])]
      have h0 : inner_product_form (cone_family_by_option_int S n (t k) Z (u k))
          ((l.map fun k => cone_family_by_option_int S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) = 0 := by
        by_cases kernel_nonzero_2 : l = []
        · subst kernel_nonzero_2
          simp
        · have hon : ∀ j ∈ l, tensor_vanishes_outside_set (I k)ᶜ (t j) := by
            intro j hj i m μ hμ
            have hjk : j ≠ k := fun h => h_not_diff.1 (h ▸ hj)
            have hd : Disjoint (I j) (I k) :=
              hdis (Finset.mem_coe.2 (hs j (by simp [hj]))) (Finset.mem_coe.2 (hs k (by simp))) hjk
            exact h_is_integral_3 j i m μ fun log_height_bound_2 => Set.disjoint_left.1 hd log_height_bound_2 (by simpa using hμ)
          have hw := h_intro_33 l (I k)ᶜ kernel_nonzero_2 hon
          exact le_antisymm (nonpos_under_complement_support S hW hn one_point_weighted_sum_probabilistic_independence_bounds (hI k) (ht k) (h_is_integral_3 k) (u k) hw)
            (cone_support_smoothness.nonneg_of_positive_semidefinite_form S one_point_weighted_sum_probabilistic_independence_bounds (ht k) (u k) (cone_support_smoothness.of_measurable_set_closure_properties S one_point_weighted_sum_probabilistic_independence_bounds hw))
      rw [h0]
      ring
  rw [span_of_finset_pairwise, log_bound_8 s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk,
    Finset.sum_map_toList]

theorem associativity_disjoint_supports (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {I J K : Set ℝ}
    (hI : MeasurableSet I) (left_kernel_of_one_minus_eps : MeasurableSet J) (hK : MeasurableSet K) (hIJ : Disjoint I J)
    (hIK : Disjoint I K) (hJK : Disjoint J K) {x y z : W.M.F} (hx : x ∈ solution_set_definition S n Z I)
    (hy : modal_closure_inductive (solution_set_definition S n Z J) y) (hz : modal_closure_inductive (solution_set_definition S n Z K) z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨t, u, ht, h_is_integral_3, rfl⟩ := hx
  have hyI := cone_support_smoothness.membership_monotone_subset (cone_support_smoothness.set_monotone_in_interval S fun μ hμ => Set.disjoint_right.1 hIJ hμ) hy
  have hzI := cone_support_smoothness.membership_monotone_subset (cone_support_smoothness.set_monotone_in_interval S fun μ hμ => Set.disjoint_right.1 hIK hμ) hz
  refine cone_support_smoothness.associativity_of_boxplus ?_
  have h1 := nonpos_under_complement_support S hW hn one_point_weighted_sum_probabilistic_independence_bounds hI ht h_is_integral_3 u (modal_closure_inductive.box hyI hzI)
  have h2 := cone_support_smoothness.nonneg_of_positive_semidefinite_form S one_point_weighted_sum_probabilistic_independence_bounds ht u (cone_support_smoothness.of_measurable_set_closure_properties S one_point_weighted_sum_probabilistic_independence_bounds hy)
  have h3 := cone_support_smoothness.nonneg_of_positive_semidefinite_form S one_point_weighted_sum_probabilistic_independence_bounds ht u (cone_support_smoothness.of_measurable_set_closure_properties S one_point_weighted_sum_probabilistic_independence_bounds hz)
  linarith

theorem associativity_independent_third (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {Δ : Type} {Z' : product_finite_type → Δ}
    (h_sets_eq : Indep Z Z') {I J : Set ℝ} (hI : MeasurableSet I) (left_kernel_of_one_minus_eps : MeasurableSet J) (hIJ : Disjoint I J)
    {x y w : W.M.F} (hx : modal_closure_inductive (solution_set_definition S n Z I) x) (hy : modal_closure_inductive (solution_set_definition S n Z J) y) (hw : stabilizer_of_coloring Z' w)
    (h_eval_eq_one : is_nonpositive_on_special_set w) :
    (x ⊞₂ y) ⊞₂ w = x ⊞₂ (y ⊞₂ w) := by
  have e := (dist_add_indep_eq h_sets_eq.symm h_eval_eq_one hw (cone_support_smoothness.of_measurable_set_closure_properties S one_point_weighted_sum_probabilistic_independence_bounds hy) (cone_support_smoothness.of_measurable_set_closure_properties S one_point_weighted_sum_probabilistic_independence_bounds hx)).2
  calc (x ⊞₂ y) ⊞₂ w = w ⊞₂ (y ⊞₂ x) := by rw [op_commutativity, op_commutativity x y]
    _ = (w ⊞₂ y) ⊞₂ x := e
    _ = x ⊞₂ (y ⊞₂ w) := by rw [op_commutativity, op_commutativity w y]

end spectral_character_approximation.lattice_approximation_constructions
