module
public import Proofs.lipschitz_extension_valuation
import Proofs.frobenius_gl_action_commutes

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace transfer_structure_embedding_tower_proportionality
set_option linter.unusedSectionVars false
private theorem dist_formula_complete_lattice_valuation_rank {L : Type*} [Lattice L] [valued_lattice L] (a b : L) :
    valued_lattice.D1_lt_d a b = val a + val b - 2 * val (a ⊓ b) := by
  show val (a ⊔ b) - val (a ⊓ b) = _; linarith [valued_lattice.val_add_modular a b]
private theorem dist_continuous (x y : transfer_structure_embedding_tower_proportionality Λ M) :
    Tendsto (fun s => valued_lattice.D1_lt_d (x.1 s) (y.1 s)) cofinite (𝓝 (valued_lattice.D1_lt_d x y)) := by
  simp only [dist_formula_complete_lattice_valuation_rank, elem_val_eq]
  exact ((inf_tendsto x y).const_mul 2).const_sub _
section Hom
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
  (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A)
include hφ in
theorem hom_preserves_cofinite (x : transfer_structure_embedding_tower_proportionality Λ M) : approximable_matrix_step_filtration_foundations Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, 𝔟, h⟩ := x.2 ε hε; ⟨f, 𝔟.hom φ, gl_twist_ring_hom_communication.approximation_preserved_under_field_map φ hφ h⟩
def hom : transfer_structure_embedding_tower_proportionality Λ M →o transfer_structure_embedding_tower_proportionality Λ N := ⟨fun x => ⟨_, hom_preserves_cofinite φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem integral_elem_maps_into_valuation_subring (x : transfer_structure_embedding_tower_proportionality Λ M) : val (hom φ hφ x) = val x :=
  (elem_val_eq OnePoint.infty _).symm.trans <| (hφ _).trans (elem_val_eq _ x)
theorem hom_preserves_top : hom φ hφ (⊤ : transfer_structure_embedding_tower_proportionality Λ M) = ⊤ :=
  transfer_structure_embedding_tower_proportionality.ext fun s => ((congrArg (φ.app Unit) (top_eval_is_top_complete_lattice_valuation_rank_3 s)).trans φ.hom_map_top_hom_submodule_lattice_action_3).trans (top_eval_is_top_complete_lattice_valuation_rank_3 s).symm
theorem hom_preserves_meet_complete_lattice_valuation_rank_3 (x y : transfer_structure_embedding_tower_proportionality Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine valued_lattice.antisymmetry_of_val ((hom φ hφ).monotone.map_inf_le x y)
    (le_of_eq (tendsto_nhds_unique (inf_tendsto _ _) ?_))
  rw [integral_elem_maps_into_valuation_subring]
  refine (inf_tendsto x y).congr fun s => ?_
  show val (x.1 s ⊓ y.1 s) = val (φ.app Unit (x.1 s) ⊓ φ.app Unit (y.1 s))
  rw [← φ.hom_map_inf_hom_submodule_lattice_action_3]; exact (hφ _).symm
theorem sup_ring_hom_unique (x y : transfer_structure_embedding_tower_proportionality Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (valued_lattice.antisymmetry_of_val ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have h₁ := valued_lattice.val_add_modular (hom φ hφ x) (hom φ hφ y)
  have h₂ := valued_lattice.val_add_modular x y
  rw [← hom_preserves_meet_complete_lattice_valuation_rank_3, integral_elem_maps_into_valuation_subring, integral_elem_maps_into_valuation_subring, integral_elem_maps_into_valuation_subring] at h₁
  linarith [integral_elem_maps_into_valuation_subring φ hφ (x ⊔ y)]
theorem hom_decreases_norm (x : transfer_structure_embedding_tower_proportionality Λ M) : digit_weighted_with_piecewise_gamma (hom φ hφ x) ≤ digit_weighted_with_piecewise_gamma x :=
  gl_twist_ring_hom_communication.minpoly_degree_le_dim fun _ _ 𝔟 h => ⟨𝔟.hom φ, gl_twist_ring_hom_communication.approximation_preserved_under_field_map φ hφ h, (𝔟.hom_preserves_invariants φ hφ).2.2.le⟩
private theorem gen_hom_compat (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.hom_preserves_invariants φ hφ).2.1.2 h) :=
  transfer_structure_embedding_tower_proportionality.ext fun s => (gl_twist_ring_hom_communication.at_commutes_with_ring_hom φ hφ 𝔟 f s).symm
theorem beta_homomorphism_invariance (s : OnePoint K) (z : M.F) (x : transfer_structure_embedding_tower_proportionality Λ M) : derivation_image s (finite_strict_complete_distance.lift_filter_from_submodule φ hφ z) (hom φ hφ x) = derivation_image s z x := by
  rw [← one_mul (derivation_image s z x)]
  exact gl_twist_ring_hom_communication.monotone_val_preserves_weight (hom φ hφ).mono (integral_elem_maps_into_valuation_subring φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [gen_hom_compat, evaluation_agrees_on_generators, gl_twist_ring_hom_communication.eval_commutes_with_hom, one_mul]) x
end Hom
section term_pvjedg
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem scalar_action_preserves_order (x : transfer_structure_embedding_tower_proportionality Λ M) : approximable_matrix_step_filtration_foundations Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, gl_twist_ring_hom_communication.approximation_under_gl_twist γ h⟩
def scalar_twist_def (x : transfer_structure_embedding_tower_proportionality Λ M) : transfer_structure_embedding_tower_proportionality Λ M := ⟨fun s => x.1 (γ • s), scalar_action_preserves_order γ x⟩
def gamma_order_equiv : transfer_structure_embedding_tower_proportionality Λ M ≃o transfer_structure_embedding_tower_proportionality Λ M where
  toFun := scalar_twist_def γ
  invFun := scalar_twist_def γ⁻¹
  left_inv x := transfer_structure_embedding_tower_proportionality.ext fun s => by simp [scalar_twist_def]
  right_inv x := transfer_structure_embedding_tower_proportionality.ext fun s => by simp [scalar_twist_def]
  map_rel_iff' := fun {x y} => ⟨fun h s => by simpa [scalar_twist_def] using h (γ⁻¹ • s), fun h s => h _⟩
theorem gamma_equiv_preserves_val (x : transfer_structure_embedding_tower_proportionality Λ M) : val (gamma_order_equiv γ x) = val x :=
  (elem_val_eq OnePoint.infty _).symm.trans (elem_val_eq _ x)
private theorem gamma_action_val_decreases (x : transfer_structure_embedding_tower_proportionality Λ M) : digit_weighted_with_piecewise_gamma (scalar_twist_def γ x) ≤ digit_weighted_with_piecewise_gamma x :=
  gl_twist_ring_hom_communication.minpoly_degree_le_dim fun _ _ 𝔟 h => ⟨_, gl_twist_ring_hom_communication.approximation_under_gl_twist γ h, (𝔟.basis_transform_preserves_invariants _).2.2.le⟩
theorem gamma_equiv_preserves_digit_extraction (x : transfer_structure_embedding_tower_proportionality Λ M) : digit_weighted_with_piecewise_gamma (gamma_order_equiv γ x) = digit_weighted_with_piecewise_gamma x :=
  (gamma_action_val_decreases γ x).antisymm <| (congrArg digit_weighted_with_piecewise_gamma ((gamma_order_equiv γ).symm_apply_apply x)).symm.trans_le (gamma_action_val_decreases γ⁻¹ _)
private theorem gen_compatibility_with_action (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    gamma_order_equiv γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.gamma_order_equiv (gl_twist_ring_hom_communication.twisted_gl_map Λ f γ)) ((𝔟.basis_transform_preserves_invariants _).2.1.2 h) :=
  transfer_structure_embedding_tower_proportionality.ext fun s => (gl_twist_ring_hom_communication.twisted_basis_at_commutes_with_gl γ 𝔟 f s).symm
theorem gamma_equiv_transform (s : OnePoint K) (z : M.F) (x : transfer_structure_embedding_tower_proportionality Λ M) : derivation_image s z (gamma_order_equiv γ x) = derivation_image (γ • s) z x := by
  rw [← one_mul (derivation_image (γ • s) z x)]
  exact gl_twist_ring_hom_communication.monotone_val_preserves_weight (gamma_order_equiv γ).monotone (gamma_equiv_preserves_val γ) zero_le_one
    (fun f 𝔟 h => by rw [gen_compatibility_with_action, evaluation_agrees_on_generators, gl_twist_ring_hom_communication.frobenius_twisted_eval_commutes_with_gl, one_mul]) x
end term_pvjedg
theorem up_one_preserves_order (x : transfer_structure_embedding_tower_proportionality Λ M) : approximable_matrix_step_filtration_foundations Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, gl_twist_ring_hom_communication.equivalence_preserved_under_extension h⟩
theorem one_preserves_order (x : transfer_structure_embedding_tower_proportionality Λ M) : approximable_matrix_step_filtration_foundations Λ fun s => x.1 (Λ.factorization_exponent_stability_result 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f + 1, _, gl_twist_ring_hom_communication.approx_shift_preserves h⟩
def shift_up (x : transfer_structure_embedding_tower_proportionality Λ M) : transfer_structure_embedding_tower_proportionality Λ M := ⟨fun s => x.1 (Λ.up 1 s), up_one_preserves_order x⟩
def shift_down (x : transfer_structure_embedding_tower_proportionality Λ M) : transfer_structure_embedding_tower_proportionality Λ M := ⟨fun s => x.1 (Λ.factorization_exponent_stability_result 1 s), one_preserves_order x⟩
def main_conclusion_under_induction : transfer_structure_embedding_tower_proportionality Λ M ≃o transfer_structure_embedding_tower_proportionality Λ M where
  toFun := shift_up
  invFun := shift_down
  left_inv x := transfer_structure_embedding_tower_proportionality.ext fun s => by simp [shift_up, shift_down, chain_threshold_structure.up_then_down_is_id]
  right_inv x := transfer_structure_embedding_tower_proportionality.ext fun s => by simp [shift_up, shift_down, chain_threshold_structure.down_then_up_is_id]
  map_rel_iff' := fun {x y} => ⟨fun h s => by simpa [shift_up, chain_threshold_structure.up_then_down_is_id] using h (Λ.factorization_exponent_stability_result 1 s), fun h s => h _⟩
theorem shift_or_apply (x : transfer_structure_embedding_tower_proportionality Λ M) (s : OnePoint K) : (main_conclusion_under_induction x).1 s = x.1 (Λ.up 1 s) := rfl
theorem up_one_equiv_preserves_val (x : transfer_structure_embedding_tower_proportionality Λ M) : val (main_conclusion_under_induction x) = val x :=
  (elem_val_eq OnePoint.infty _).symm.trans (elem_val_eq _ x)
theorem up_one_equiv_scales_val (x : transfer_structure_embedding_tower_proportionality Λ M) : digit_weighted_with_piecewise_gamma (main_conclusion_under_induction x) = Λ.q * digit_weighted_with_piecewise_gamma x := by
  have hq := Λ.q_pos.ne'
  apply le_antisymm
  · simpa using gl_twist_ring_hom_communication.norm_le_of_approx_bound (y := main_conclusion_under_induction x) one_ne_zero hq fun _ f 𝔟 h =>
      ⟨f, 𝔟.pull Λ, gl_twist_ring_hom_communication.equivalence_preserved_under_extension h, le_of_eq (by rw [(𝔟.pull_scales_by_q Λ).2.2]; push_cast; ring)⟩
  · simpa using gl_twist_ring_hom_communication.norm_le_of_approx_bound (x := main_conclusion_under_induction x) hq one_ne_zero fun _ f 𝔟 h =>
      ⟨f + 1, 𝔟, by simpa [shift_or_apply, chain_threshold_structure.up_then_down_is_id] using gl_twist_ring_hom_communication.approx_shift_preserves h,
        by rw [gl_twist_ring_hom_communication.q_div_Q_succ]; simp⟩
private theorem shift_or_commutes_with_gen (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    main_conclusion_under_induction (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.pull_scales_by_q Λ).2.1.2 h) :=
  transfer_structure_embedding_tower_proportionality.ext fun s => (gl_twist_ring_hom_communication.pull_at_succ_eq_at_up 𝔟 f s).symm
theorem up_one_equiv_transform (s : OnePoint K) (z : M.F) (x : transfer_structure_embedding_tower_proportionality Λ M) :
    derivation_image s ((Λ.q : ℝ≥0) • z) (main_conclusion_under_induction x) = Λ.q * derivation_image (Λ.up 1 s) z x :=
  gl_twist_ring_hom_communication.monotone_val_preserves_weight main_conclusion_under_induction.monotone up_one_equiv_preserves_val (Nat.cast_nonneg _) (fun f 𝔟 h => by rw [shift_or_commutes_with_gen, evaluation_agrees_on_generators, gl_twist_ring_hom_communication.pull_invariant]) x
section chain_transfer_class
variable {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N)
theorem exists_ultra_limit_morphism : ∃ F : transfer_structure_embedding_tower_proportionality Λ M →o transfer_structure_embedding_tower_proportionality Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => valued_lattice.D1_lt_d ((F x).1 s) (d.to_onnf_abbrev Unit (x.1 s))) cofinite (𝓝 0) := by
  choose c hc using gl_twist_ring_hom_communication.exists_approx_tendsto_zero (Λ := Λ) d
  refine ⟨⟨c, fun x y h => gl_twist_ring_hom_communication.le_of_tendsto_domination (hc x) (hc y) fun s => (d.to_onnf_abbrev Unit).mono (h s)⟩,
    fun x => gl_twist_ring_hom_communication.tendsto_val_eq_limit (hc x) fun s => (d.length_preserved_by_graded Unit _).trans (elem_val_eq s x), ?_, hc⟩
  exact gl_twist_ring_hom_communication.eq_of_tendsto_same_bound (hc ⊤) (by simp [top_eval_is_top_complete_lattice_valuation_rank_3, d.quotient_top_decomposition, valued_lattice.dist_self_eq_zero_modular_lattice_metric])
def map_gen_x : transfer_structure_embedding_tower_proportionality Λ M →o transfer_structure_embedding_tower_proportionality Λ N := (exists_ultra_limit_morphism d).choose
theorem preserves_val_complete_lattice_valuation_rank (x : transfer_structure_embedding_tower_proportionality Λ M) : val (map_gen_x d x) = val x := (exists_ultra_limit_morphism (Λ := Λ) d).choose_spec.1 x
theorem maps_top_to_top : map_gen_x d (⊤ : transfer_structure_embedding_tower_proportionality Λ M) = ⊤ := (exists_ultra_limit_morphism (Λ := Λ) d).choose_spec.2.1
theorem tendsto_scaled_derivative_zero (x : transfer_structure_embedding_tower_proportionality Λ M) :
    Tendsto (fun s => valued_lattice.D1_lt_d ((map_gen_x d x).1 s) (d.to_onnf_abbrev Unit (x.1 s))) cofinite (𝓝 0) :=
  (exists_ultra_limit_morphism (Λ := Λ) d).choose_spec.2.2 x
theorem chosen_map_commutes_with_gen (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    map_gen_x d (gen Λ f 𝔟 h) = gen Λ f (𝔟.map_gen_x d) (𝔟.restriction_properties d h).1 :=
  gl_twist_ring_hom_communication.eq_of_tendsto_same_bound (tendsto_scaled_derivative_zero d _) (gl_twist_ring_hom_communication.approx_tendsto_zero d h f)
theorem valuation_of_transform_le_original (x : transfer_structure_embedding_tower_proportionality Λ M) : digit_weighted_with_piecewise_gamma (map_gen_x d x) ≤ digit_weighted_with_piecewise_gamma x := by
  refine gl_twist_ring_hom_communication.minpoly_degree_le_dim fun ε f 𝔟 hn => ⟨𝔟.map_gen_x d, ⟨(𝔟.restriction_properties d hn.1).1, ?_⟩, (𝔟.restriction_properties d hn.1).2.2.1⟩
  have hg := ((tendsto_scaled_derivative_zero d x).add_const ε).add (gl_twist_ring_hom_communication.approx_tendsto_zero (Λ := Λ) d hn.1 f)
  rw [zero_add, add_zero] at hg
  refine (sup_dist_char_pointwise (map_gen_x d x) (gen Λ f _ (𝔟.restriction_properties d hn.1).1) ε).1 <|
    le_of_tendsto_of_tendsto' (dist_continuous _ _) hg fun t => ?_
  have h₁ := valued_lattice.edist_triangle_inequality ((map_gen_x d x).1 t) (d.to_onnf_abbrev Unit (x.1 t)) ((𝔟.map_gen_x d).at Λ f t)
  have h₂ := valued_lattice.edist_triangle_inequality (d.to_onnf_abbrev Unit (x.1 t)) (d.to_onnf_abbrev Unit (𝔟.at Λ f t)) ((𝔟.map_gen_x d).at Λ f t)
  have h₃ := (gl_twist_ring_hom_communication.dist_diam_le_dist d (x.1 t) (𝔟.at Λ f t)).trans (hn.2 t)
  have h₄ := valued_lattice.dist_comm_modular_lattice_metric_3 (d.to_onnf_abbrev Unit (𝔟.at Λ f t)) ((𝔟.map_gen_x d).at Λ f t)
  show valued_lattice.D1_lt_d ((map_gen_x d x).1 t) ((𝔟.map_gen_x d).at Λ f t) ≤ _
  linarith
end chain_transfer_class
end transfer_structure_embedding_tower_proportionality
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
