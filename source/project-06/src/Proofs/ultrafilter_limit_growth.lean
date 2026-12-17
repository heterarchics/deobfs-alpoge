module

public import Proofs.entropy_step_convolution
import Proofs.subadditive_density_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
variable {A : adelic_structure} (d : entropy_structure A)

theorem one_over_n_tends_to_zero {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (is_homogeneous_2 : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp is_homogeneous_2).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, is_homogeneous_2.eventually_ge_atTop 1] with J left_kernel_of_one_minus_eps h1
  have h_coeff_eq_8 : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]

theorem ultrafilter_limit_structure_nonempty (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (is_homogeneous_2 : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.ultrafilter_limit_structure_height_and_prime_bounds 𝒰 u lam) := by
  let σ : divergence_data := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), one_over_n_tends_to_zero is_homogeneous_2 hu⟩
  have hl : lattice_data.tendsto_cubic_bound σ lam := ⟨is_homogeneous_2, hu.imp fun c hc => hc.mono fun J left_kernel_of_one_minus_eps => by
    have := mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (lattice_data.filtration_matroid d σ).real_structure_nonempty_matroid_realization_existence_3
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := valued_complete_lattice.exists_nonempty_module_structure σ.𝒰 (fun _ => A.M.Sub Unit) 1 (lattice_data.sub_unit_bound_at_most_one A)
  obtain ⟨a, ha⟩ := lattice_data.exists_action_lift R
  obtain ⟨mv, alg_hom_result⟩ := a.exists_group_hom_to_equiv
  have r_equivariance_under_sl2z : ∀ c y (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant), A.cubic_dominated lam c y → ∀ n,
      (lattice_data.eval_sparse_power_series R 𝔘).scale_selection (lattice_data.mk_word 𝔘 lam fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult (g J) (y J)) =
        a.map_X_group_action_on_points g ((lattice_data.eval_sparse_power_series R 𝔘).scale_selection (lattice_data.mk_word 𝔘 lam y)) ∧
      (lattice_data.eval_sparse_power_series R 𝔘).b (lattice_data.mk_word 𝔘 lam fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult (g J) (y J)) (a.map_X_group_action_on_points g n) =
        (lattice_data.eval_sparse_power_series R 𝔘).b (lattice_data.mk_word 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := lattice_data.exists_isometry_preserving_metric R 𝔘 a ha g
    have : (lattice_data.mk_word 𝔘 lam fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult (g J) (y J)) = γ (lattice_data.mk_word 𝔘 lam y) :=
      step_function_structure_entropy_decomposition_determinant.ext (funext fun β => by rw [h₁, lattice_data.step_function_compatibility_with_action 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := lattice_data.eval_sparse_power_series R 𝔘, cls := lattice_data.mk_word 𝔘 lam, mv := mv
            matvec_mem_S := fun g n hn => (alg_hom_result g n).symm ▸ lattice_data.action_preserves_closure R a ha g hn
            lub_invariant_under_mv := fun g n => (alg_hom_result g n).symm ▸ a.atom_2 g n.pt.2
            of_identity_is_identity := fun g => (alg_hom_result g _).trans (a.action_fixes_base_point_group_action_on_points g)
            inner_product_limit_convergence := fun c y z => lattice_data.inner_product_limit_convergence 𝔘 hl
            limit_convergence_lattice_data_construction := fun c y => lattice_data.limit_convergence_lattice_data_construction 𝔘 hl
            limit_preserves_binary_op := fun c y z => lattice_data.limit_preserves_binary_op 𝔘 hl
            scaled_dist_limit_convergence := fun c y z ξ hy hz => lattice_data.scaled_dist_limit_convergence 𝔘 hl hy hz ξ
            equivariant_linear_map := fun c y g hy => (r_equivariance_under_sl2z c y g hy chain_of_boxes.o).1.trans (alg_hom_result g _).symm
            b_group_invariance := fun c y g n hy => (alg_hom_result g n).symm ▸ (r_equivariance_under_sl2z c y g hy n).2
            h_entropy_bound_2 := fun c y z r' r x ξ h hx => ?_
            cubic_dominated_unique := fun c y z κ hy hz h => lattice_data.subadditive_upper_bound_at_basis R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine lattice_data.tendsto_discrepancy_inf_depth R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [is_homogeneous_2.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]

end entropy_structure
end entropy_decomposition_determinant
