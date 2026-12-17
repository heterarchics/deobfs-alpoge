module
public import Proofs.entropy_step_convolution
import Proofs.bilinear_subadditivity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem lam_times_log_u_tends_to_top {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (is_homogeneous_2 : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have pos : (0 : ℝ) < max c 1 := lt_max_of_lt_right one_pos
  refine tendsto_atTop_mono' 𝒰 ?_ ((tendsto_natCast_atTop_atTop.comp is_homogeneous_2).atTop_div_const pos)
  filter_upwards [hc, is_homogeneous_2.eventually_ge_atTop 1] with J left_kernel_of_one_minus_eps h1
  have one : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have sq : (lam J : ℝ) ^ 2 ≤ max c 1 * Real.log (u J) :=
    left_kernel_of_one_minus_eps.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg _))
  rw [Function.comp_apply, div_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left sq (by positivity : (0 : ℝ) ≤ lam J)]

theorem ultrafilter_witness_nonempty (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (is_homogeneous_2 : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.ultrafilter_limit_structure_height_and_prime_bounds 𝒰 u lam) := by
  let σ : divergence_data := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), lam_times_log_u_tends_to_top is_homogeneous_2 hu⟩
  have hl : lattice_data.parameter_constraints_modular_lift_approximations σ lam := ⟨is_homogeneous_2, hu.imp fun c hc => hc.mono fun J left_kernel_of_one_minus_eps =>
    (show (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J)) by
      nlinarith [mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (Nat.cast_nonneg (lam J) : (0 : ℝ) ≤ lam J)])⟩
  obtain ⟨respects_quadratic_scaling⟩ := (lattice_data.filtration_matroid d σ).nonempty_realization
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ : ∃ (N : Type) (_ : valued_complete_lattice N), Nonempty (valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation σ.𝒰 (fun _ => A.M.Sub Unit) N) :=
    valued_complete_lattice.ultraproduct_existence σ.𝒰 _ 1 fun _ => A.mass.le
  obtain ⟨a, ha⟩ := lattice_data.pi_group_action_lift respects_quadratic_scaling
  obtain ⟨mv, alg_hom_result⟩ := a.action_as_group_homomorphism_to_isometries
  have exists_structure_with_range_property : ∀ (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (c : ℕ) (y : ℕ → A.M.F), A.cubic_dominated_by_u_approximate_embedding_pairing lam c y → ∀ n,
      (lattice_data.valuation_subring_from_prime_ideal_valuation_galois_descent respects_quadratic_scaling 𝔘).nonunit_iff_valuation_lt_one (lattice_data.zmod_char_group_homomorphism 𝔘 lam fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear (g J) (y J)) =
          a.eval_preserves_domain g ((lattice_data.valuation_subring_from_prime_ideal_valuation_galois_descent respects_quadratic_scaling 𝔘).nonunit_iff_valuation_lt_one (lattice_data.zmod_char_group_homomorphism 𝔘 lam y)) ∧
        (lattice_data.valuation_subring_from_prime_ideal_valuation_galois_descent respects_quadratic_scaling 𝔘).b (lattice_data.zmod_char_group_homomorphism 𝔘 lam fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear (g J) (y J)) (a.eval_preserves_domain g n) =
          (lattice_data.valuation_subring_from_prime_ideal_valuation_galois_descent respects_quadratic_scaling 𝔘).b (lattice_data.zmod_char_group_homomorphism 𝔘 lam y) n := by
    intro g c y hy n
    obtain ⟨γ₀, γ, aeval_gen_zero, reduce_polynomial_identity_to_S, -, hnb⟩ := lattice_data.exists_isometry_preserving_bilinear_form respects_quadratic_scaling 𝔘 a ha g
    have e : lattice_data.zmod_char_group_homomorphism 𝔘 lam (fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear (g J) (y J)) = γ (lattice_data.zmod_char_group_homomorphism 𝔘 lam y) := by
      ext β
      rw [lattice_data.step_commutes_with_action_lattice_data_construction 𝔘 hl hy g aeval_gen_zero β, reduce_polynomial_identity_to_S]
    rw [e]
    exact hnb _ n
  exact ⟨{
    𝔏 := 𝔏
    v := lattice_data.valuation_subring_from_prime_ideal_valuation_galois_descent respects_quadratic_scaling 𝔘
    cls := lattice_data.zmod_char_group_homomorphism 𝔘 lam
    mv := mv
    matvec_mem_S := fun g n hn => (congrArg (· ∈ (lattice_data.valuation_subring_from_prime_ideal_valuation_galois_descent respects_quadratic_scaling 𝔘).B) (alg_hom_result g n)).mpr (lattice_data.map_preserves_closure respects_quadratic_scaling a ha g hn)
    lub_invariant_under_mv := fun g n => (congrArg (lattice_data.valuation_subring_from_prime_ideal_valuation_galois_descent respects_quadratic_scaling 𝔘).atom_2 (alg_hom_result g n)).trans (a.atom_2 g n.pt.2)
    map_preserves_bottom := fun g => (alg_hom_result g _).trans (a.action_fixes_base_point_group_action_on_points g)
    inner_product_convergence_lattice_data_construction := fun _ _ _ hy hz => lattice_data.inner_product_convergence_lattice_data_construction 𝔘 hl hy hz
    norm_convergence := fun _ _ hy => lattice_data.norm_convergence 𝔘 hl hy
    ultralimit_additive := fun _ _ _ hy hz => lattice_data.ultralimit_additive 𝔘 hl hy hz
    scaled_distance_convergence := fun _ _ _ ξ hy hz => lattice_data.scaled_distance_convergence 𝔘 hl hy hz ξ
    equivariant_linear_map := fun c y g hy => (exists_structure_with_range_property g c y hy chain_of_boxes.o).1.trans (alg_hom_result g _).symm
    field_ext_b_invariant := fun c y g n hy => (congrArg ((lattice_data.valuation_subring_from_prime_ideal_valuation_galois_descent respects_quadratic_scaling 𝔘).b _) (alg_hom_result g n)).trans (exists_structure_with_range_property g c y hy n).2
    h_entropy_bound_3 := fun _ _ _ _ _ x _ h hx => by
      have hx' : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 _) :=
        hx.congr' (hl.equiv_nonzero_T.mono fun J left_kernel_of_one_minus_eps => (mul_div_mul_left _ _ (Nat.cast_ne_zero.2 left_kernel_of_one_minus_eps)).symm)
      refine (lattice_data.asymptotic_density_limit respects_quadratic_scaling 𝔘 hl h hx').congr fun J => ?_
      exact (show _ / (_ * (_ * _)) = _ by ring)
    cubic_dominated_unique := fun _ _ _ κ hy hz h n hn h0 =>
      lattice_data.bilinear_form_subadditivity_B respects_quadratic_scaling 𝔘 hl hy hz (h.mono fun J left_kernel_of_one_minus_eps => left_kernel_of_one_minus_eps.trans_eq (by change _ = κ * (_ * (_ * _)); ring)) n hn h0 }⟩

end entropy_structure
end entropy_decomposition_determinant
