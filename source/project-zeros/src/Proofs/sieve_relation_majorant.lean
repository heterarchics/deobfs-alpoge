module
public import Proofs.davenport_sieve_reduction
public import Proofs.davenport_shear_transform
public import Proofs.cone_eval_mod_p
public import Proofs.binomial_triangular_matrix
public import Proofs.cone_measure_moment
public import Proofs.sieve_cone_bound
public import Proofs.padic_function_variance
public import Proofs.truncation_filtration_kernel
public import Proofs.swap_comparison_bound
public import Proofs.weight_function_decomposition
public import Proofs.independent_family_props
public import Proofs.independent_rename_partition
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.shifted_distance_inner_product
public import Proofs.finset_sum_pair_ops
public import Proofs.group_action_independence
public import Proofs.finset_sum_pairing_identities
public import Proofs.finset_sum_cone_lemmas
public import Proofs.weighted_sum_relations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.security_energy_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {r n : ℕ}

variable (S : zeta_measure_structure D)

omit [W.IsDense] in
private theorem finitely_supported_relation_preserved {Ξ h_dense_subspace : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have hl : ∀ i ∈ s.toList, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.between_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.between_add_closed (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem relation_reflexive_davenport_sieve_inequalities (Ξ x : W.M.F) : probabilistic_independence_bounds.corner_distance_structure Ξ x x :=
  le_antisymm ((busemann_le_dist Ξ x x).trans (by simp)) (busemann_nonneg Ξ x x)

private theorem a_measurable {R σ : Type} [CommRing R] [Fintype R] [Fintype σ] [DecidableEq σ]
    {X : product_finite_type → σ → R} (hX : uniform_random_variable X) (g : Matrix σ σ R) (k : σ) (hk : g k k = 1) :
    uniform_random_variable fun ω => ∑ l, g k l * X ω l := by
  let f : (σ → R) →+ R :=
    { toFun := fun x => ∑ l, g k l * x l
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := by
    intro t
    refine ⟨Pi.single k t, ?_⟩
    simp [f, Pi.single_apply, hk]
  exact hX.comp (surjective_add_hom_is_measurable f hf)

private theorem zmod_reduction_cast {m : ℕ} (x : ZMod (p ^ (m + 1))) :
    tensor_decomposition_constrained p 0 x = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold tensor_decomposition_constrained
  rw [pow_zero, Nat.div_one]

omit [Fact p.Prime] in
private theorem nonneg_function_is_valuation {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop m a) (i : ℕ) : measurable_bdd_above_on_Ico p (a i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm i, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB i μ⟩⟩

omit [Fact p.Prime] in
private theorem zero_function_is_valuation : measurable_bdd_above_on_Ico p (0 : ℝ → ℝ≥0) :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

omit [Fact p.Prime] in
private theorem zero_function_measure_is_zero : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (0 : ℝ → ℝ≥0) = 0 := by
  funext μ; unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps; simp

theorem sieve_majorant_bound {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {Δ : Type} {Z' : product_finite_type → Δ}
    (h_sets_eq : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (T : OnePoint (ZMod p) → mono_data r)
    (hT : ∀ v, all_satisfy_predicate n (T v)) (ℓ : OnePoint (ZMod p) → option_int_type) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S n (T v) Z (ℓ v) ⊞₂ y v) s) ≤
      norm_from_origin (fibonacci_map_zmod_p p N (fun v => span_of_finset_pairwise (Finset.range n) (fun j => construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v)) ⊞₂
        y v) s) := by
  classical
  rcases n with _ | m
  · have h0 : ∀ v, cone_family_by_option_int S 0 (T v) Z (ℓ v) ⊞₂ y v =
        span_of_finset_pairwise (Finset.range 0) (fun j => construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v)) ⊞₂ y v := by
      intro v
      have hc : ∀ (a : ℕ → ℝ → ℝ≥0) (X : product_finite_type → ZMod (p ^ 0)), additive_combinatorics_sieve.mollifier_function_construction S 0 a X = 0 := by
        intro a X
        simp [additive_combinatorics_sieve.mollifier_function_construction, span_of_finset_pairwise]
      have hz : ∀ (a : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (X : product_finite_type → Fin (r + 1) → ZMod (p ^ 0)),
          additive_combinatorics_sieve.Cone.cone_module_from_family S 0 a X = 0 := by
        intro a X
        exact modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation fun α _ => hc _ _
      have ht : cone_family_by_option_int S 0 (T v) Z (ℓ v) = 0 := by
        rcases ℓ v with _ | u
        · exact hz _ _
        · exact hz _ _
      have hb : (span_of_finset_pairwise (Finset.range 0) fun j => construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v)) = 0 :=
        modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation (by simp)
      rw [ht, hb]
    exact le_of_eq (congrArg norm_from_origin (sum_congr_fun (fun v _ => h0 v) s))
  · have hp : 3 ≤ p := le_trans (by norm_num) S.prime_bound_2
    set E : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1)) := fun α ω => Z ω α with hE
    have h_eval_eq_5 : uniform_random_variable fun ω α => E α ω := one_point_weighted_sum_probabilistic_independence_bounds
    obtain ⟨B, hB, h_omega_bound_2⟩ := uniform_random_variable.indep_implies_exists_basis h_eval_eq_5 h_sets_eq
    obtain ⟨h_dense_subspace, h_le_two_s_minus_t, -, -, hoff, h_bit_decode_eq⟩ := existence_of_decomposition_probabilistic_independence_bounds (W := W) h_eval_eq_5 hB
    have hud : ∀ j < m + 1, uniform_random_variable (reduce_mod_p_davenport_sieve_inequalities Z j) := by
      intro j hj
      have h := cone_pairing_decomposition.multivariate_to_univariate h_eval_eq_5
      let f : (Fin (r + 1) × Fin (m + 1) → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
        { toFun := fun x α => x (α, ⟨j, hj⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun z => ⟨fun q => z q.1, rfl⟩
      exact h.comp (surjective_add_hom_is_measurable f hf)
    have smear_eq_sum_elim : ∀ v i j, measurable_bdd_above_on_Ico p (T v i j) := fun v i j => nonneg_function_is_valuation (hT v i) j
    have h_destruct_3 : ∀ v (w : option_int_type), ∀ j < m + 1, is_nonpositive_on_special_set (construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) w) ∧
        stabilizer_of_coloring (reduce_mod_p_davenport_sieve_inequalities Z j) (construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) w) :=
      fun v w j hj => davenport_point_satisfies_conditions (hud j hj) (fun i => smear_eq_sum_elim v i j) w
    have h_orthogonal_7 : ∀ v (w : option_int_type), step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (m + 1) E) h_dense_subspace
        (span_of_finset_pairwise (Finset.range (m + 1)) fun j => construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) w) := fun v w =>
      finitely_supported_relation_preserved h_le_two_s_minus_t _ _ fun j hj => h_bit_decode_eq j (Finset.mem_range.mp hj) _ (h_destruct_3 v w j (Finset.mem_range.mp hj)).2
    have h_shift_integrality : ∀ v (w : option_int_type), is_nonpositive_on_special_set (span_of_finset_pairwise (Finset.range (m + 1)) fun j => construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) w) ∧
        stabilizer_of_coloring Z (span_of_finset_pairwise (Finset.range (m + 1)) fun j => construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) w) := by
      intro v w
      obtain ⟨𝒦, cone_indep_bounds, hmem, log_height_div⟩ := davenport_existence_of_good_set (D := D) one_point_weighted_sum_probabilistic_independence_bounds w
      exact log_height_div _ (cone_indep_bounds.finsum_mem_cone fun j hj => hmem _ (fun i => smear_eq_sum_elim v i j) j (Finset.mem_range.mp hj))
    have log_bound_8 : ∀ v (w : option_int_type), probabilistic_independence_bounds.corner_distance_structure (multilinear_form_from_evaluations W (m + 1) E) (cone_family_by_option_int S (m + 1) (T v) Z w)
        (span_of_finset_pairwise (Finset.range (m + 1)) fun j => construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) w) := by
      intro v w
      cases w with
      | none =>
        obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := davenport_existence_of_good_set (D := D) one_point_weighted_sum_probabilistic_independence_bounds none
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := 1
        have h_linear_map_2 : ∀ α, integral_step_def (g α) E = fun ω => Z ω α := by
          intro α
          funext ω
          simp [g, integral_step_def, Matrix.one_apply, hE]
        have hunif : ∀ α, uniform_random_variable (integral_step_def (g α) E) := by
          intro α
          rw [h_linear_map_2 α]
          exact one_point_weighted_sum_probabilistic_independence_bounds.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ (m + 1))) α)
            (fun t => ⟨fun _ => t, rfl⟩))
        have hut : ∀ i < m + 1, ∀ k, uniform_random_variable fun ω => reduce_mod_p_davenport_sieve_inequalities Z i ω k := fun i hi k =>
          (hud i hi).comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ => ZMod p) k) (fun t => ⟨fun _ => t, rfl⟩))
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (T v (Fin.rev α) i)
        let x : Fin (r + 1) → W.M.F := fun α => additive_combinatorics_sieve.mollifier_function_construction S (m + 1) (T v (Fin.rev α)) (integral_step_def (g α) E)
        have key := p_adic_lift_bound h_eval_eq_5 g isUnit_one γ
          (fun α i => additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve.sieve_construction_is_valid (hT v (Fin.rev α)) i) x
          (fun α => additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve.sieve_value_is_bounded S (hT v (Fin.rev α)) (hunif α))
          (fun α => additive_combinatorics_sieve.Cone.cone_measure_triple_relation S (hT v (Fin.rev α)) (hunif α)) hp
        have hx : span_of_finset_pairwise Finset.univ x = cone_family_by_option_int S (m + 1) (T v) Z none := by
          simp only [x, h_linear_map_2]
          rfl
        have hdl : ∀ α i, mod_p_linear_combination i (g α) E = fun ω => reduce_mod_p_davenport_sieve_inequalities Z i ω α := by
          intro α i
          funext ω
          simp [mod_p_linear_combination, integral_step_def, zmod_reduction_cast, g, Matrix.one_apply, apply_ite, reduce_mod_p_davenport_sieve_inequalities, hE]
        have hb : ∀ α, ∀ i < m + 1, D.filter_set_def (γ α i) (mod_p_linear_combination i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (fun k => by
            by_cases hk : k = Fin.rev α
            · subst hk
              simpa using smear_eq_sum_elim v (Fin.rev α) i
            · simpa [Pi.single_eq_of_ne hk] using (zero_function_is_valuation (p := p))) i hi
          have hs : construct_mf_from_data D (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (reduce_mod_p_davenport_sieve_inequalities Z i) none =
              D.filter_set_def (γ α i) (mod_p_linear_combination i (g α) E) := by
            rw [hdl]
            simp only [construct_mf_from_data]
            rw [modular_pair_constructions.finprod_single (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne (fun h => hk (Fin.rev_injective h)), zero_function_measure_is_zero]
              exact D.zero_2 (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := cone_indep_bounds.sum_commute (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.filter_set_def (γ α i) (mod_p_linear_combination i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [construct_mf_from_data, γ, hdl]
      | some u =>
        obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := davenport_existence_of_good_set (D := D) one_point_weighted_sum_probabilistic_independence_bounds (some u)
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := binomial_lower_triangular_matrix r (u : ZMod (p ^ (m + 1)))
        have hgU : IsUnit g := by
          rw [Matrix.isUnit_iff_isUnit_det]
          simp only [g, elementary_matrix_det_eq_one]
          exact isUnit_one
        have h_linear_map_2 : ∀ α, integral_step_def (g α) E = fun ω => binomial_power_matrix (u : ZMod (p ^ (m + 1))) (Z ω) α := by
          intro α
          funext ω
          simp [g, integral_step_def, binomial_power_matrix, Matrix.mulVec, dotProduct, hE]
        have hunif : ∀ α, uniform_random_variable (integral_step_def (g α) E) := fun α =>
          a_measurable one_point_weighted_sum_probabilistic_independence_bounds g α ((block_triangular_unit_diagonal (r := r) _).2 α)
        have hut : ∀ i < m + 1, ∀ k, uniform_random_variable fun ω => binomial_power_matrix (u : ZMod p) (reduce_mod_p_davenport_sieve_inequalities Z i ω) k := by
          intro i hi k
          simpa [binomial_power_matrix, Matrix.mulVec, dotProduct] using
            a_measurable (hud i hi) (binomial_lower_triangular_matrix r (u : ZMod p)) k ((block_triangular_unit_diagonal (r := r) _).2 k)
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (T v α i)
        let x : Fin (r + 1) → W.M.F := fun α => additive_combinatorics_sieve.mollifier_function_construction S (m + 1) (T v α) (integral_step_def (g α) E)
        have key := p_adic_lift_bound h_eval_eq_5 g hgU γ (fun α i => additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve.sieve_construction_is_valid (hT v α) i) x
          (fun α => additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve.sieve_value_is_bounded S (hT v α) (hunif α))
          (fun α => additive_combinatorics_sieve.Cone.cone_measure_triple_relation S (hT v α) (hunif α)) hp
        have hx : span_of_finset_pairwise Finset.univ x = cone_family_by_option_int S (m + 1) (T v) Z (some u) := by
          simp only [x, h_linear_map_2]
          rfl
        have hdl : ∀ α i, mod_p_linear_combination i (g α) E = fun ω => binomial_power_matrix (u : ZMod p) (reduce_mod_p_davenport_sieve_inequalities Z i ω) α := by
          intro α i
          funext ω
          simp [mod_p_linear_combination, integral_step_def, zmod_reduction_cast, g, binomial_lower_triangular_matrix, binomial_power_matrix, Matrix.mulVec, dotProduct, reduce_mod_p_davenport_sieve_inequalities, hE]
        have hb : ∀ α, ∀ i < m + 1, D.filter_set_def (γ α i) (mod_p_linear_combination i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single α (T v α i)) (fun k => by
            by_cases hk : k = α
            · subst hk
              simpa using smear_eq_sum_elim v k i
            · simpa [Pi.single_eq_of_ne hk] using (zero_function_is_valuation (p := p))) i hi
          have hs : construct_mf_from_data D (Pi.single α (T v α i)) (reduce_mod_p_davenport_sieve_inequalities Z i) (some u) =
              D.filter_set_def (γ α i) (mod_p_linear_combination i (g α) E) := by
            rw [hdl]
            simp only [construct_mf_from_data]
            rw [modular_pair_constructions.finprod_single (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne hk, zero_function_measure_is_zero]
              exact D.zero_2 (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := cone_indep_bounds.sum_commute (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.filter_set_def (γ α i) (mod_p_linear_combination i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [construct_mf_from_data, γ, hdl]
    have box_extension_bound : ∀ v ∈ N, probabilistic_independence_bounds.corner_distance_structure (multilinear_form_from_evaluations W (m + 1) E) (cone_family_by_option_int S (m + 1) (T v) Z (ℓ v) ⊞₂ y v)
        ((span_of_finset_pairwise (Finset.range (m + 1)) fun j => construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v)) ⊞₂ y v) := by
      intro v boolean_component_weight
      refine (busemann_parallel_dist_comparison h_le_two_s_minus_t (h_orthogonal_7 v (ℓ v)) (hoff _ ((hy v boolean_component_weight).sqrt_2 h_omega_bound_2)) (log_bound_8 v (ℓ v))
        (relation_reflexive_davenport_sieve_inequalities _ _)).2 ?_
      rw [inner_indep_families_zero h_sets_eq (h_shift_integrality v (ℓ v)).1 (h_shift_integrality v (ℓ v)).2 (hy v boolean_component_weight),
        inner_indep_families_zero h_sets_eq (cone_eval_is_integral S (hT v) one_point_weighted_sum_probabilistic_independence_bounds (ℓ v)) (cone_eval_is_nonneg S (hT v) one_point_weighted_sum_probabilistic_independence_bounds (ℓ v)) (hy v boolean_component_weight)]
    have h_weyl_norm : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (m + 1) E) h_dense_subspace
        ((span_of_finset_pairwise (Finset.range (m + 1)) fun j => construct_mf_from_data D (fun i => T v i j) (reduce_mod_p_davenport_sieve_inequalities Z j) (ℓ v)) ⊞₂ y v) :=
      fun v boolean_component_weight => h_le_two_s_minus_t.between_add_closed (h_orthogonal_7 v (ℓ v)) (hoff _ ((hy v boolean_component_weight).sqrt_2 h_omega_bound_2))
    exact (swap_comparison_bound h_le_two_s_minus_t N h_weyl_norm box_extension_bound s).1

end spectral_character_approximation.cone_evaluation_bounds.security_energy_estimates
