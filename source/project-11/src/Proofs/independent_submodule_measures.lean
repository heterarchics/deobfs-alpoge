module

public import Proofs.frobenius_collinearity
public import Proofs.block_diag_submodule_rank
public import Proofs.symmetric_two_point_measure

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open normed_smul_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2 finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem indep_meet_multiplicative {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    log_cubed_bound (S ⊓ T) = log_cubed_bound S * log_cubed_bound T := by
  have inj : ∀ x, base_tag_true M.W (if_then_pick K fun _ : Unit × Unit => ()) x = 0 → x = 0 := fun x hx =>
    funext fun _ => congrFun ((reindex_map_apply_eq_comp _ x).symm.trans hx) ((), ())
  rw [← h S T (.gen hS) (.gen hT), ← rank_map_injective_matrix _ inj]
  refine congrArg _ (Sub.ext fun x => Sub.sub_map_of_linearMap_mem.trans (Iff.trans ⟨?_, fun hx => ?_⟩ tensor_submodule_membership.symm))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ => hy.1, fun _ => hy.2⟩
  · exact ⟨fun _ => x ((), ()), ⟨hx.1 (), hx.2 ()⟩, rfl⟩

theorem unit_degree_one (U : M.Sub Unit) : is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.ite_one_zero U : M.F) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos U (by norm_num), step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, h₀, h₁]

theorem one_point_linear_map (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    base_tag_true M.W (pair_to_monomial_matrix (embed_pair_at_index v) 2) (base_tag_true M.W (matrix_to_companion_matrix (one_point_to_matrix_matrix_step_filtration_foundations v) 2) y) = fun _ => c • y 0 := by
  refine ⟨v.elim (-1) fun _ => 1, by cases v <;> simp, fun y => funext fun _ => ?_⟩
  rw [matrix_apply_mul, matrix_map_vec_mul]
  cases v <;> simp [mulVec_apply_x, pair_to_monomial_matrix, one_point_to_matrix_matrix_step_filtration_foundations, embed_pair_at_index]

theorem one_point_submodule_bound {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (pair_to_monomial_matrix (embed_pair_at_index v) 2) ≤ U) :
    X ≤ (singletons_iInf fun j : Fin 2 => (step_function_structure_entropy_decomposition_determinant.ite_one_zero U).step ((1 : ℕ) - j)).map (matrix_to_companion_matrix (one_point_to_matrix_matrix_step_filtration_foundations v) 2) := by
  intro x hx
  obtain ⟨c, hc, ev⟩ := one_point_linear_map (M := M) v
  have unit := (charpoly_det_nonzero (g := one_point_to_matrix_matrix_step_filtration_foundations v) (by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_2]) 2).isUnit
  have e : base_tag_true M.W (matrix_to_companion_matrix (one_point_to_matrix_matrix_step_filtration_foundations v) 2) (base_tag_true M.W (matrix_to_companion_matrix (one_point_to_matrix_matrix_step_filtration_foundations v) 2)⁻¹ x) = x := by
    rw [matrix_apply_mul, Matrix.mul_nonsing_inv _ unit, mulVec_one_x]
  refine ⟨_, (pi_sub_mem_iff _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), e⟩
  · have := U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩)
    rw [← e, ev] at this
    simpa [step_function_structure_entropy_decomposition_determinant.step_one_recovers, Pi.smul_def, hc] using this
  · simp [step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem one_point_family_bound (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (pair_to_monomial_matrix (embed_pair_at_index v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (pair_to_monomial_matrix (embed_pair_at_index s) 2) ≤ (limit_of_frobenius_twists p N (fun v => step_function_structure_entropy_decomposition_determinant.ite_one_zero (Λ v)) s).step (N.card - 1) := by
  set D := construct_structured_object_probabilistic_independence_bounds N (fun v => step_function_structure_entropy_decomposition_determinant.ite_one_zero (Λ v)) 1
  have idx : D.top_index (N.card - 1) = 2 := by
    have : D.total_rank_sum = N.card := by simp [D, matrix_step_function_data_structure.total_rank_sum, construct_structured_object_probabilistic_independence_bounds]
    rw [matrix_step_function_data_structure.top_index, this, Int.ceil_sub_one, Int.ceil_natCast]
    omega
  rw [eq_of_bounded_valuation p N _ s fun v _ => unit_degree_one (Λ v), evaluate_at_onepoint, matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, idx, D.bound_element_eval_nonzero_point 2 (pair_s_one_ne_zero s)]
  refine Sub.sub_map_mono _ (le_trans (le_iInf fun v => ?_) (D.single_lower_le_upper_bound le_rfl))
  simpa only [D, construct_structured_object_probabilistic_independence_bounds, (unit_degree_one _).step_function_truncate] using one_point_submodule_bound (h _ (N.equivFin.symm v).2)

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def identity_submodule (M : finite_strict_complete_distance.{0} K) : (half_module M).Sub (Fin 2) :=
  (flat (M := M.tomatroid_structure_entropy_decomposition_determinant_2)).symm (Sub.Sub_scaled (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def span_single (M : finite_strict_complete_distance.{0} K) (s : OnePoint K) : (half_module M).Sub Unit := (identity_submodule M).map (pair_to_monomial_matrix (embed_pair_at_index s) 2)

def one_point_coords (s : OnePoint K) : Fin 2 → K := ![(embed_pair_at_index s).2, (embed_pair_at_index s).1]

theorem one_point_line_membership {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (span_single M s).1 ↔ ∃ w : M.W, x = fun _ k => one_point_coords s k • w := by
  have ev : ∀ (y : Fin 2 → Fin 2 → M.W) (w : M.W), ((fun q : Fin 2 × Fin 2 => y q.1 q.2) =
      fun q => (if q.1 = q.2 then (1 : K) else 0) • w) →
      base_tag_true (Fin 2 → M.W) (pair_to_monomial_matrix (embed_pair_at_index s) 2) y = fun _ k => one_point_coords s k • w := fun y w e => by
    funext _ k
    have := fun i => congrFun e (i, k)
    fin_cases k <;> simp_all [mulVec_apply_x, pair_to_monomial_matrix, one_point_coords]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, -, e⟩ := Sub.mem_vector_image_iff.1 (flat_symm_mem_iff_uncurried.1 hy)
    exact ⟨w, ev y w e⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i k => (if i = k then (1 : K) else 0) • w, flat_symm_mem_iff_uncurried.2 (Sub.mem_vector_image_iff.2 ⟨w, trivial, rfl⟩),
      ev _ w rfl⟩

theorem one_point_coords_nondegenerate {s s' : OnePoint K} (h : s ≠ s') : one_point_coords s 0 * one_point_coords s' 1 - one_point_coords s 1 * one_point_coords s' 0 ≠ 0 := by
  cases s <;> cases s' <;> simp_all [one_point_coords, embed_pair_at_index, sub_eq_zero, eq_comm]

theorem one_point_lines_trivial_intersection {s s' : OnePoint K} (h : s ≠ s') : span_single M s ⊓ span_single M s' = ⊥ := bot_unique fun x hx => by
  obtain ⟨w, rfl⟩ := one_point_line_membership.1 hx.1
  obtain ⟨w', e⟩ := one_point_line_membership.1 hx.2
  have : (one_point_coords s 0 * one_point_coords s' 1 - one_point_coords s 1 * one_point_coords s' 0) • w = 0 := by
    rw [sub_smul, mul_comm, mul_comm (one_point_coords s 1), mul_smul, mul_smul, congrFun₂ e () 0, congrFun₂ e () 1,
      smul_comm, sub_self]
  obtain rfl := (smul_eq_zero_iff_right (one_point_coords_nondegenerate h)).1 this
  exact Sub.mem_submodule_bot_iff.2 (funext fun _ => funext fun _ => smul_zero _)

theorem one_point_map_eq_half (hM : M.top_val = 1) (s : OnePoint K) : log_cubed_bound (span_single M s) = 1 / 2 := by
  have e : flat (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (κ := Fin 2) (span_single M s) = Sub.Sub_scaled (fun q => one_point_coords s q.2) ⊤ := Sub.ext fun x => by
    refine sub_mem_sum_inr.trans (one_point_line_membership.trans (Iff.trans ?_ Sub.mem_vector_image_iff.symm))
    exact exists_congr fun w => ⟨fun h => ⟨trivial, funext fun q => congrFun₂ h q.1 q.2⟩, fun h => by rw [h.2]⟩
  refine (rank_half_module_flat (span_single M s)).trans ?_
  rw [e, Sub.Sub_scaled, rank_map_injective_matrix, ← finite_strict_complete_distance.top_val, hM]
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, one_point_coords s k ≠ 0 := by cases s <;> simp [one_point_coords, embed_pair_at_index]
  exact funext fun _ => by simpa [mulVec_apply_x, hk] using congrFun hx ((), k)

theorem transformed_M_preserves_condition (hM : M.top_val = 1) : (half_module M).top_val = 1 := by
  rw [finite_strict_complete_distance.top_val, ← (half_module_hom M).hom_map_top_hom_submodule_lattice_action_2, rank_preserved_under_half_module_hom, ← finite_strict_complete_distance.top_val, hM]

theorem is_in_submodule (f : Module.End K M.W) (s : OnePoint K) : (span_single M s).filter_structure_shift_lift_convexity (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := one_point_line_membership.1 hx
  exact one_point_line_membership.2 ⟨f w, funext fun _ => funext fun k => f.map_smul _ _⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
