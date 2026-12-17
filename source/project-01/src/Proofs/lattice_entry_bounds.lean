import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace intermediate_level_approximation
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} [Fintype Γ]

theorem equiv_respects_pointwise_eq {x y : (product_finite_type → Γ) → W.M.F} (h : ∀ E, proper_analytic_action_data E → x E = y E) (hy : eqv_and_measurable_structure y) : eqv_and_measurable_structure x where
  eqv g E hE := by rw [h E hE, h _ (hE.loc_rename g), hy.eqv g E hE]
  phi_satisfies_property E hE := h E hE ▸ hy.phi_satisfies_property E hE

theorem le_respects_pointwise_eq [AddCommGroup Γ] {x y z : (product_finite_type → Γ) → W.M.F} (h : ∀ E, proper_analytic_action_data E → x E = y E) (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show proper_analytic_action_data fun ω => E ω + E' ω from (hE.indep_pair_add_translation id).computable_fst_computable_function_closure_5), h E hE.computable_fst_computable_function_closure_5, hy E E' hE]

theorem equiv_smul_nonneg {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (c : ℝ≥0) : eqv_and_measurable_structure fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  phi_satisfies_property E hE := (hx.phi_satisfies_property E hE).smul c

theorem pre_one_eq {j : ℕ} (x : reduction_structure_residue_map_module_structure W j) : pre 1 x = lift_one_plus x :=
  funext fun L => by simp only [pre, lift_one_plus, one_smul]

theorem pre_smul_commutes {j : ℕ} (c : ℝ≥0) (x : reduction_structure_residue_map_module_structure W j) : pre c (fun E => c • x E) = fun E => c • lift_one_plus x E :=
  funext fun L => by simp only [pre, lift_one_plus, normed_smul_metric_space.smul_sup_2]

theorem successor_step_equals {D : dense_data_structure W} {η l : ℝ} (L : step_finite_decomposition D η l) (i j : ℕ) :
    digit_value L (i + 1) (j + 1) = lift_one_plus (digit_value L i j) := by
  simp only [digit_value]

theorem lattice_entry_bounded [NeZero p] [W.IsDense] (h_pre_image_preserves : pre_image_preserves_properties) {D : dense_data_structure W} {η l : ℝ} (embed_extended_into_augmented : probabilistic_independence_bounds.sieve_parameter_conditions p η l)
    (L : step_finite_decomposition D η l) : ∀ i j, eqv_and_measurable_structure (digit_value L i j) ∧ Le (digit_value L i j) (algebraic_zeros_property W)
  | 0, j => ⟨(L.good j).Z_equiv, (L.good j).G_le_W embed_extended_into_augmented⟩
  | i + 1, 0 => ⟨(L.good 0).Z_equiv, (L.good 0).G_le_W embed_extended_into_augmented⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := lattice_entry_bounded h_pre_image_preserves embed_extended_into_augmented L i j
    have h := h_pre_image_preserves (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [pre_one_eq, one_smul] at h
    rw [successor_step_equals]
    exact ⟨h.1, h.2.1⟩

end intermediate_level_approximation

open intermediate_level_approximation in
theorem lattice_exists (h_split_bounds : split_component_bounds) (h_pre_image_preserves : pre_image_preserves_properties)
    (h_preimage_transfer : approximation_pre_image_transfer) (scaling_projection_equivariance : scaling_commutes_with_projection_lattice_approximation_construction_3) : intermediate_level_approximation := by
  intro p _ _ W _ n i j l ρ t J η D L hN embed_extended_into_augmented hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, h_split_bounds L hN embed_extended_into_augmented hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (epsilon_bound_v2 η l) q, h_preimage_transfer hN.computable_height_growth_bound_under_hypotheses hN.sum hq, ?_⟩
    have eq := scaling_projection_equivariance (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.Z_equiv.2.2
    have hu := lattice_entry_bounded h_pre_image_preserves embed_extended_into_augmented L i (j + 1)
    have h := h_pre_image_preserves hm (leq_linear_bound (hq.Z_equiv.2.2.eqv.smul ρ) l)
    refine ⟨equiv_respects_pointwise_eq eq h.1, le_respects_pointwise_eq eq ?_⟩
    have := h.2.2 _ (equiv_smul_nonneg hu.1 l) hle
    rwa [pre_smul_commutes] at this

end bounded_height_framework_2.E.lattice_approximation_construction
