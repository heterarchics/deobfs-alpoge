module

public import Proofs.weighted_rep_tower_filtration
public import Proofs.filtration_weighted_representation
public import Proofs.sl2_matrix_identities
import Proofs.step_function_infimum
import Proofs.step_function_copair_integral

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
open matrix_step_filtration_foundations normed_smul_metric_space
variable {K : Type} [Field K] [IsAlgClosed K] {M : finite_strict_complete_distance.{0} K} {m k : ℕ} {S : sl2_compatible_structure M} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m)
  {D D' : matrix_step_function_data_structure M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = one_point_to_matrix_matrix_step_filtration_foundations (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.filter_structure_shift_lift_convexity ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.one_point_to_flag (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : perm_preserves_agreement_sets b (fun v => one_point_to_sl2 (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, regular_at_point (s : OnePoint K) ((g * (diagonal_unit t * upper_unipotent_probabilistic_independence_bounds β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonal_unit t * upper_unipotent_probabilistic_independence_bounds β)) i j))
include hS hg hg' hy hz hc h₀

theorem twist_preserves_family {c : ℤ} {x : M.W} (hx : x ∈ submodule_of_sub ((D.mk_step_function_data.support_pair (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ submodule_of_sub ((D'.mk_step_function_data.support_pair (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := Lp_has_measurable_rep S hS
  obtain ⟨w, hw, boolean_component_weight⟩ := gen_from_step_converse hg hx
  have hv' := R.eval_membership_cond s _ g₀ h₀ _ _ (base_change_preserves_eigenrelation (R.π i) boolean_component_weight)
  have hw' := R.rho_pi_maps_graded (z' := approximation_step_frobenius_approximation_convergence D') hc (fun v a => hR ▸ preserves_step_filtration S hS (hy v a))
    (fun v a j => hR ▸ stab_iff_preserves_submodule.1 ((hy v a).1 j)) (fun v a j u hu => ?_) t β i hw
  · have := mem_step_from_gen (fun v => hg' ▸ hg v) hw' hv'
    rwa [hR] at this
  · rw [hR, approximation_step_frobenius_approximation_convergence, hz, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    exact rho_action_preserves_step S (one_point_to_sl2 (l v)) (n v) (hy v a) j hu

theorem inf_step_bound (a a' : ℝ) : (((2 * G : ℕ) : ℝ≥0) • unit_action_on_F (S.ρ g₀) S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper).step a ⊓ (D.mk_step_function_data.support_pair (s, 1)).step a' ≤
    (D'.mk_step_function_data.support_pair (s, 1)).step (a + a') := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine submodule_le_imp_sub_le fun x ⟨hx, hx'⟩ => ?_
  rw [← unit_action_smul, unit_action_step_eq_mul] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := mem_comap_image_iff.1 hx
  have back : x₀ ∈ submodule_of_sub ((D.mk_step_function_data.support_pair (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have h := stab_iff_preserves_submodule.1 ((step_preserves_subspace_bound D (S.ρ g₀⁻¹).1 fun v a => S.stabilizer_of_group_action (hy v a) g₀⁻¹).2.2 _ hp a') _ hx'
    rw [← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one] at h
    rwa [← (D.stepped_point_is_nonzero hp).1]
  rw [← pi_support_sum_one hS x₀, map_sum]
  refine sum_mem fun i _ => ?_
  rcases eq_or_ne ((S.π i).1 x₀) 0 with h | h
  · rw [h, map_zero]; exact zero_mem _
  · refine sub_unit_le_implies_mem ((D'.mk_step_function_data.support_pair (s, 1)).anti ?_) (twist_preserves_family hS hg hg' hy hz hc h₀ back i)
    have := step_bound_from_nonzero_projection hx₀ h
    have := Int.le_ceil a'
    push_cast
    linarith

theorem step_filtration_decomposition : D'.mk_step_function_data.support_pair (s, 1) = ((2 * G : ℕ) : ℝ≥0) • unit_action_on_F (S.ρ g₀) S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper ⊞₂ D.mk_step_function_data.support_pair (s, 1) := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine (step_function_structure_entropy_decomposition_determinant.binary_op_characterization (inf_step_bound hS hg hg' hy hz hc h₀) (le_of_eq ?_)).symm
  simp only [D'.euclidean_sequence_length_sum hp, D.euclidean_sequence_length_sum hp, hz, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.mass_smul, S.group_action_equivariance_special_linear_group_action, one_point_is_zero, mul_zero, zero_add]

omit hc h₀ in
theorem coprime_step_filtration_identity {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : bounded_with_local_conditions n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : bounded_with_local_conditions n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = product_of_local_factors_probabilistic_independence_bounds n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (embed_extended_into_augmented : f * y = f' * x) (s : K) :
    D'.mk_step_function_data.support_pair (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.one_point_to_flag (reduce_modulo_place f f' s) ⊞₂ D.mk_step_function_data.support_pair (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := existence_of_sl2_matrix_from_coprime_pair (b_is_injective hg) hG h h' hd
  obtain ⟨t, β, g₀, v₀, v₁, h₀⟩ := evaluation_of_sl2_at_point (g := g) hf
    (by rw [e₀, e₁, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, embed_extended_into_augmented]) s
  rw [step_filtration_decomposition hS hg hg' hy hz hc h₀, S.group_action_equivariance_special_linear_group_action, v₀, v₁]
  rfl

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
