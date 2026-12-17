module

public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.bounded_orbit_measure_convexity
public import Proofs.good_matrix_transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.disjoint_dependence_and_matrix_invariants
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {ζ : entropy_decomposition_determinant.measure_minkowski_constructions.greedy_basis_inductive W n} {ξ : encoding_function_type W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

section decomposition_data_entropy_decomposition_determinant

theorem flat_measure_construction {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    ∃ (g : ℕ → equiv_relabeling_as_monodromy_matrix) (I : ℕ → Finset pair_index_type_entropy_decomposition_determinant), Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      ∀ i, DependsOn (loc_action (g i) Z) (I i : Set pair_index_type_entropy_decomposition_determinant) := by
  choose f J left_kernel_of_one_minus_eps not_indep_x using fun K : Finset pair_index_type_entropy_decomposition_determinant => independent_family_measure.local_implies_disjoint_dependent one_point_weighted_sum_probabilistic_independence_bounds K
  let acc : ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun k => Nat.rec ∅ (fun _ A => A ∪ J A) k
  refine ⟨fun i => f (acc i), fun i => J (acc i), ?_, fun i => not_indep_x _⟩
  have hsub : ∀ i j, i < j → J (acc i) ⊆ acc j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      show J (acc i) ⊆ acc j ∪ J (acc j)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact (ih h).trans Finset.subset_union_left
      · subst h
        exact Finset.subset_union_right
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (left_kernel_of_one_minus_eps (acc j)).mono_left (hsub i j h)
  · exact ((left_kernel_of_one_minus_eps (acc i)).mono_left (hsub j i h)).symm

theorem kth_mean_agrees_on_prefix {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ k < N, u k = v k) :
    ∀ K ≤ N, probabilistic_independence_bounds.average_in_convex_set u K = probabilistic_independence_bounds.average_in_convex_set v K := by
  intro K hK
  induction K with
  | zero => rfl
  | succ K ih =>
    show probabilistic_independence_bounds.average_in_convex_set u K ⊞₂ u K = probabilistic_independence_bounds.average_in_convex_set v K ⊞₂ v K
    rw [ih (by omega), h K (by omega)]

end decomposition_data_entropy_decomposition_determinant

theorem submatrix_change_of_variables {ρ : Type} [Fintype ρ] [DecidableEq ρ] (hξ : encoding_properties ζ ξ κ) {w : Matrix ι ι (witt_vector_over_Zp p)}
    (hw : matrix_linear_independent w) {M : Matrix ρ ρ (witt_vector_over_Zp p)} (hM : matrix_linear_independent M) (e : ι ↪ ρ) (L : Matrix ι ρ ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → witt_vector_over_Zp p))
    (Z : ρ → product_finite_type → ZMod (p ^ n)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (Y : ι → product_finite_type → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (h_det_is_unit_2 : uniform_random_variable fun ω α => Y α ω)
    (b : ρ × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (corollary_Q : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have h_intro_11 : uniform_random_variable fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact h_det_is_unit_2
  have pullback_pos_def_instance := hξ.pull Z L w a one_point_weighted_sum_probabilistic_independence_bounds h_intro_11 hw
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at pullback_pos_def_instance
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b one_point_weighted_sum_probabilistic_independence_bounds hM corollary_Q, hML, hb, pullback_pos_def_instance]

theorem unit_det_preserves_nonzero (hξ : encoding_properties ζ ξ κ) {w : Matrix ι ι (witt_vector_over_Zp p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0)
    {E : product_finite_type → ι → ZMod (p ^ n)} (hE : uniform_random_variable E) : is_nonpositive_on_special_set (ξ (fun α ω => E ω α) w a) := by
  have h_aeval_eq_map : matrix_linear_independent w := spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies hw
  obtain ⟨g, I, hdisj, not_indep_x⟩ := flat_measure_construction hE.1
  have h_indicator_eval : ∀ i, g i • ξ (fun α ω => E ω α) w a = ξ (fun α ω => loc_action (g i) E ω α) w a := fun i =>
    hξ.r_equivariance_under_sl2z (fun α ω => E ω α) w a (g i) hE h_aeval_eq_map
  refine bounded_orbit_implies_fixed g fun N => ?_
  let lie_algebra_map_structure : Fin (N + 1) → product_finite_type → ι → ZMod (p ^ n) := fun i => loc_action (g i) E
  have h_sum_elim_comp : uniform_random_variable fun ω (i : Fin (N + 1)) => lie_algebra_map_structure i ω :=
    indep_pi_iff.2 ⟨fun i => uniform_random_variable.loc_action hE _, independent_family_measure.mutually_indep_of_disjoint_supports (I := fun i : Fin (N + 1) => I i)
      (fun i => not_indep_x i) fun i j hij => hdisj (Fin.val_injective.ne hij)⟩
  let Y : ι × Fin (N + 1) → product_finite_type → ZMod (p ^ n) := fun q ω => lie_algebra_map_structure q.2 ω q.1
  have hY : uniform_random_variable fun ω q => Y q ω :=
    independent_family_measure.indep_equiv_map h_sum_elim_comp
      ⟨fun F q => F q.2 q.1, fun G i α => G (α, i), fun F => rfl, fun G => rfl⟩
  let weight_bracket_coefficients : Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) (witt_vector_over_Zp p) := Matrix.blockDiagonal fun _ => w
  have h_bound_103 : matrix_linear_independent weight_bracket_coefficients := spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies
    (by rw [Matrix.det_blockDiagonal, Finset.prod_const]; exact hw.pow _)
  let make_tuple : ℕ → (ι × Fin (N + 1)) × Fin n → ℝ≥0 := fun k q => if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ k (hk : k < N + 1), ξ Y weight_bracket_coefficients (make_tuple k) = g k • ξ (fun α ω => E ω α) w a := by
    intro k hk
    rw [h_indicator_eval k]
    set t : Fin (N + 1) := ⟨k, hk⟩
    refine submatrix_change_of_variables hξ h_aeval_eq_map h_bound_103 (Function.Embedding.sectL ι t)
      (Matrix.of fun α q => if q = (α, t) then 1 else 0) ?_ Y hY _ ?_ (uniform_random_variable.loc_action hE (g k)) (make_tuple k) a ?_
      fun q => if_pos rfl
    · refine Matrix.ext fun α q => ?_
      obtain ⟨β, j⟩ := q
      by_cases h : t = j
      · subst h
        simp [weight_bracket_coefficients, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
      · simp [weight_bracket_coefficients, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, h, Ne.symm h]
    · intro α ω
      simp [Y, lie_algebra_map_structure, t, Matrix.of_apply]
    · rintro ⟨⟨β, j⟩, l⟩ h
      show (if (j : ℕ) = k then a (β, l) else 0) = 0
      rw [if_neg]
      intro hj
      exact h ⟨β, Prod.ext rfl (Fin.ext hj.symm)⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ξ Y weight_bracket_coefficients 0 = 0 := by
    have h0 := hξ.smul Y weight_bracket_coefficients 0 0 hY h_bound_103
    rw [zero_smul, normed_smul_metric_space.zero_smul'] at h0
    exact h0
  have hsum : ∀ K, ξ Y weight_bracket_coefficients (∑ k ∈ Finset.range K, make_tuple k) = probabilistic_independence_bounds.average_in_convex_set (fun k => ξ Y weight_bracket_coefficients (make_tuple k)) K := by
    intro K
    induction K with
    | zero => rw [Finset.sum_range_zero, house_zero_eq_zero_house_function_and_theta_polynomials]; rfl
    | succ K ih =>
      rw [Finset.sum_range_succ, hξ.add Y weight_bracket_coefficients _ _ hY h_bound_103, ih]
      rfl
  have h_trace_zero : inner_product_form (ξ Y weight_bracket_coefficients (∑ k ∈ Finset.range N, make_tuple k)) (ξ Y weight_bracket_coefficients (make_tuple N)) = 0 := by
    rw [hξ.gram Y weight_bracket_coefficients _ _ hY h_bound_103]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
    simp only [measure_minkowski_constructions.cross_sum_p_adic]
    split_ifs with h
    · by_cases hN : (q'.1.2 : ℕ) = N
      · have h0 : (∑ k ∈ Finset.range N, make_tuple k) q = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          show (if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0) = 0
          rw [if_neg]
          rw [h, hN]
          exact (Finset.mem_range.1 hk).ne'
        rw [h0]
        simp
      · have h0 : make_tuple N q' = 0 := if_neg hN
        rw [h0]
        simp
    · simp
  have hL : probabilistic_independence_bounds.average_in_convex_set (fun i => g i • ξ (fun α ω => E ω α) w a) N =
      ξ Y weight_bracket_coefficients (∑ k ∈ Finset.range N, make_tuple k) := by
    rw [hsum N]
    exact kth_mean_agrees_on_prefix (N := N) (fun k hk => (homogeneous_form_eval_diophantine_approximation_main_2 k (by omega)).symm) N le_rfl
  rw [hL, ← homogeneous_form_eval_diophantine_approximation_main_2 N (Nat.lt_succ_self N)]
  exact h_trace_zero

end spectral_character_approximation.cone_evaluation_bounds.disjoint_dependence_and_matrix_invariants
