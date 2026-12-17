import Proofs.approximation_main_framework
import Proofs.measurable_cell_operations

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure_zmod_p_probabilistic_independence_bounds)

private theorem eval_vars_eq {α L : Type} [Lattice L] {f g : α → L} {x : galois_setting α} (h : x.holds_free_lattice_evaluation fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)

section ultrafilter_limit_structure_reduction_valuation_roth
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private def is_trivial_pair {V : Type} [Zero V] (x : G.step_data_transference_main dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t

omit [Fintype ι] in
private theorem is_trivial_main_theorem_framework_2 {V : Type} [Zero V] (s : ultrafilter_limit_structure_reduction_valuation_roth) (β : G.partition_block dep) : (G.ultrafilter_limit_structure_reduction_valuation_roth.atom_beta_pair dep s (V := V) β).holds_free_lattice_evaluation is_trivial_pair :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩

private theorem M_property {V : Type} [Zero V] (s : ultrafilter_limit_structure_reduction_valuation_roth) : (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := V)).holds_free_lattice_evaluation is_trivial_pair := by
  unfold G.ultrafilter_limit_structure_reduction_valuation_roth.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (galois_setting.holds_for_append_iff _ _ _).2 ⟨is_trivial_main_theorem_framework_2 s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact is_trivial_main_theorem_framework_2 s β

private theorem property_lattice_element_properties {V : Type} [Zero V] (s : ultrafilter_limit_structure_reduction_valuation_roth) : (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := V)).holds_free_lattice_evaluation is_trivial_pair := by
  refine ⟨M_property s, (galois_setting.list_operation_preserves_predicate _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩

private theorem M_map_zero_eq {V V' : Type} [Zero V] [Zero V'] (s : ultrafilter_limit_structure_reduction_valuation_roth) :
    (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := V)).map (G.step_data_transference_main.map fun _ => (0 : V')) = G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := V') := by
  unfold G.ultrafilter_limit_structure_reduction_valuation_roth.M
  rcases h : (Finset.univ : Finset (G.partition_block dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [galois_setting.map, galois_setting.append_map, List.map_map]
    rfl

private theorem map_zero_eq {V V' : Type} [Zero V] [Zero V'] (s : ultrafilter_limit_structure_reduction_valuation_roth) :
    (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := V)).map (G.step_data_transference_main.map fun _ => (0 : V')) = G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := V') := by
  unfold G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound
  show galois_setting.G_bind _ (galois_setting.inf _ _) = galois_setting.inf _ _
  rw [galois_setting.G_bind]
  congr 1
  · exact M_map_zero_eq s
  · rw [galois_setting.cons_map_x, List.map_map]
    rfl

private theorem M_eval_independent_of_V {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : ultrafilter_limit_structure_reduction_valuation_roth) (f : G.step_data_transference_main dep V → L)
    (g : G.step_data_transference_main dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := V)).eval f = (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := V')).eval g := by
  rw [← M_map_zero_eq (V := V) (V' := V') s, galois_setting.eval_map_determinant]
  refine eval_vars_eq (galois_setting.holds_free_lattice_evaluation.mono (fun x hx => ?_) (M_property s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e

private theorem eval_independent_of_V {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : ultrafilter_limit_structure_reduction_valuation_roth) (f : G.step_data_transference_main dep V → L)
    (g : G.step_data_transference_main dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := V)).eval f = (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := V')).eval g := by
  rw [← map_zero_eq (V := V) (V' := V') s, galois_setting.eval_map_determinant]
  refine eval_vars_eq (galois_setting.holds_free_lattice_evaluation.mono (fun x hx => ?_) (property_lattice_element_properties s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end ultrafilter_limit_structure_reduction_valuation_roth

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] in
private theorem zero_eq_id {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.dimension_parameters dep → M) :
    G.adjugate_matrix_from_b dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.adjugate_matrix_from_b]

omit [Fintype ι] in
private theorem matrix_of_is_identity_zero_map_module_commutes : Matrix.of (single_embedding_main_theorem_framework dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [single_embedding_main_theorem_framework]
  · simp [single_embedding_main_theorem_framework, h, Ne.symm h]

private theorem linear_indep_update_by_add {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (ratio_le_sum_cross : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at ratio_le_sum_cross ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := ratio_le_sum_cross _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := ratio_le_sum_cross _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

private theorem row_update_preserves_condition {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (witt_vector_over_Zp p)}
    (h : matrix_submodule_retraction M) {α γ : σ} (kernel_nonzero : α ≠ γ) (χ : witt_vector_over_Zp p) : matrix_submodule_retraction (M.updateRow α (M α + χ • M γ)) := by
  unfold matrix_submodule_retraction at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linear_indep_update_by_add h kernel_nonzero _

private theorem matrix_of_satisfies_property : matrix_submodule_retraction (Matrix.of (single_embedding_main_theorem_framework dep p)) := by
  unfold matrix_submodule_retraction
  have e : (fun α l => (Matrix.of (single_embedding_main_theorem_framework dep p) α l).coeff 0) = fun α => Pi.basisFun (probabilistic_independence_bounds.alg_closure p) (G.dimension_parameters dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [single_embedding_main_theorem_framework]
    · simp [single_embedding_main_theorem_framework, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

private def index_var (z : ι → witt_vector_over_Zp p) (S : Finset (G.partition_block dep)) : G.dimension_parameters dep → G.dimension_parameters dep → witt_vector_over_Zp p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then single_embedding_main_theorem_framework dep p α + z (G.partition_block.fst_2 α.1) • single_embedding_main_theorem_framework dep p (α.1, true)
  else single_embedding_main_theorem_framework dep p α

omit [Fintype ι] in
private theorem row_add_empty_finset (z : ι → witt_vector_over_Zp p) : index_var z (∅ : Finset (G.partition_block dep)) = single_embedding_main_theorem_framework dep p := by
  funext α
  simp [index_var]

private theorem univ_eq_x (z : ι → witt_vector_over_Zp p) : index_var z (Finset.univ : Finset (G.partition_block dep)) = G.adjugate_matrix_from_b dep z (single_embedding_main_theorem_framework dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [index_var, G.adjugate_matrix_from_b]

omit [Fintype ι] in
private theorem matrix_of_insert_update_row (z : ι → witt_vector_over_Zp p) {S : Finset (G.partition_block dep)} {β : G.partition_block dep} (hβ : β ∉ S) :
    Matrix.of (index_var z (insert β S)) = (Matrix.of (index_var z S)).updateRow (β, false)
      (Matrix.of (index_var z S) (β, false) + ((p : witt_vector_over_Zp p) ^ 0 * z (G.partition_block.fst_2 β)) • Matrix.of (index_var z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [index_var, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [index_var, this]
    · simp [index_var]

variable [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}

private theorem matrix_of_invariant_under (hξ : encoding_properties ζ ξ κ) {E : G.dimension_parameters dep → product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
    (z : ι → witt_vector_over_Zp p) {s t : G.partition_block dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.partition_block dep)) :
    matrix_submodule_retraction (Matrix.of (index_var z S)) ∧
      ξ E (Matrix.of (index_var z S)) (G.wt dep s t) = ξ E (Matrix.of (single_embedding_main_theorem_framework dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [row_add_empty_finset]; exact ⟨matrix_of_satisfies_property, rfl⟩
  | insert β S hβ ih =>
    rw [matrix_of_insert_update_row z hβ]
    have ne : ((β, false) : G.dimension_parameters dep) ≠ (β, true) := by simp
    refine ⟨row_update_preserves_condition ih.1 ne _, ?_⟩
    rw [hξ.shear_map E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.partition_block.snd_2 β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.partition_block.snd_2 β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame

section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
  {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ} {E : G.dimension_parameters dep → product_finite_type → ZMod (p ^ n)}

private theorem eq_main_theorem_framework (hξ : encoding_properties ζ ξ κ) (hE : proper_analytic_action_data fun ω α => E α ω) (σ : ℝ) (a b : G.partition_block dep → ℝ≥0)
    (e : ℝ) : step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ ⟨0, a, b, e⟩ = G.step_construction ζ E σ ⟨0, a, b, e⟩ := by
  unfold step_map_x G.step_construction
  rw [zero_eq_id, zero_eq_id, matrix_of_is_identity_zero_map_module_commutes]
  beta_reduce
  rw [hξ.base E _ hE]

private theorem invariant_under_main_theorem_framework (hξ : encoding_properties ζ ξ κ) (hE : proper_analytic_action_data fun ω α => E α ω) (σ : ℝ) (z : ι → witt_vector_over_Zp p)
    {a b : G.partition_block dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    step_map_x ξ E (G.adjugate_matrix_from_b dep z (single_embedding_main_theorem_framework dep p)) σ ⟨0, a, b, e⟩ = step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ ⟨0, a, b, e⟩ := by
  unfold step_map_x
  rw [zero_eq_id, zero_eq_id, ← univ_eq_x]
  beta_reduce
  rw [(matrix_of_invariant_under hξ hE z hab _).2]
end Values

theorem gl_lift_subring_meet_join_invariance : invariance_main_theorem_framework := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.construct_jacket_instance
  have hE := d.bool_generator
  have hB : Nonempty (G.partition_block dep) := ⟨hT.choose⟩
  have discriminant_eq_4 : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.equiv_preserves_discriminant]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.sigma_tendsto_at_top] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have lt_max_right := ok.A_pos
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have quadratic_constant_positive : 0 < c := Real.sqrt_pos.2 hq
  have c_sq_eq_expr : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : ultrafilter_limit_structure_reduction_valuation_roth := ⟨c, P.ε, quadratic_constant_positive, hε⟩
  set σ := P.A / c with hσ
  have sigma_ne_zero : σ ≠ 0 := (div_pos lt_max_right quadratic_constant_positive).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have h_family_bound_2 : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, c_sq_eq_expr]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.equiv_preserves_discriminant
  let x : galois_setting (G.step_data_transference_main dep (ι → witt_vector_over_Zp p)) :=
    G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s ⊓ .atom ⟨0, chi_extended (gen_set_at_j dep T), 0, a / σ⟩ ⊔ G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s
  have is_good_uniformization : (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) = d.holds_commutation_under_algebra_map.M P :=
    (M_eval_independent_of_V s (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) (G.step_construction ζ E σ) (eq_main_theorem_framework hξ hE σ)).trans (G.cell_eval_decomposition.sM_eval d hB hA)
  have over_spec : (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) = d.holds_commutation_under_algebra_map.computable_with_exp_bound P :=
    (eval_independent_of_V s (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) (G.step_construction ζ E σ) (eq_main_theorem_framework hξ hE σ)).trans (G.cell_eval_decomposition.s_eval d hB hA h_family_bound_2 hΔ)
  have katznelson_vanishing_condition : (G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ E (G.adjugate_matrix_from_b dep z (single_embedding_main_theorem_framework dep p)) σ) = d.holds_commutation_under_algebra_map.M P := by
    rw [← is_good_uniformization]
    exact eval_vars_eq (galois_setting.holds_free_lattice_evaluation.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact invariant_under_main_theorem_framework hξ hE σ z hab e)
      (M_property s))
  have h_eval_eq_8 : (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ E (G.adjugate_matrix_from_b dep z (single_embedding_main_theorem_framework dep p)) σ) = d.holds_commutation_under_algebra_map.computable_with_exp_bound P := by
    rw [← over_spec]
    exact eval_vars_eq (galois_setting.holds_free_lattice_evaluation.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact invariant_under_main_theorem_framework hξ hE σ z hab e)
      (property_lattice_element_properties s))
  have h_proper_analytic_5 : (step_map_x ξ E (G.adjugate_matrix_from_b dep z (single_embedding_main_theorem_framework dep p)) σ) ⟨0, chi_extended (gen_set_at_j dep T), 0, a / σ⟩ = sub_unit_construction_main_theorem_framework ξ E z T a := by
    simp only [step_map_x, sub_unit_construction_main_theorem_framework, zero_eq_id, div_mul_cancel₀ a sigma_ne_zero, mul_one]
  have step_map_eq_convex_comb : (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ) ⟨0, chi_extended (gen_set_at_j dep T), 0, a / σ⟩ = d.holds_commutation_under_algebra_map.Y 0 (chi_extended (gen_set_at_j dep T)) 0 a := by
    rw [eq_main_theorem_framework hξ hE σ, G.cell_eval_decomposition.eq_dY d, div_mul_cancel₀ a sigma_ne_zero]
    congr 1
    funext β
    simp
  have frame : matrix_submodule_retraction (Matrix.of (G.adjugate_matrix_from_b dep z (single_embedding_main_theorem_framework dep p))) := by
    rw [← univ_eq_x]
    exact (matrix_of_invariant_under hξ hE z (le_refl (0 : G.partition_block dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (single_embedding_main_theorem_framework dep p) E (G.adjugate_matrix_from_b dep z (single_embedding_main_theorem_framework dep p)) x hC hE matrix_of_satisfies_property hE frame
  simp only [x, galois_setting.eval_sup, galois_setting.eval_inf, galois_setting.eval_atom, is_good_uniformization, over_spec, katznelson_vanishing_condition, h_eval_eq_8, h_proper_analytic_5, step_map_eq_convex_comb] at this
  rw [← finite_strict_complete_distance.val_unfold, ← finite_strict_complete_distance.val_unfold]
  exact this.symm

end bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
