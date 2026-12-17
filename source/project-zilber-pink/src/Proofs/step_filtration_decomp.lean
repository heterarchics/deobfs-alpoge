module
public import Proofs.filtration_weighted_repr
public import Proofs.filtration_weighted_representation
public import Proofs.sl2_matrix_construction
import Proofs.step_function_convolution_3
import Proofs.step_function_integration_2

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
open matrix_step_filtration_foundations normed_smul_metric_space
variable {K : Type} [Field K] [IsAlgClosed K] {M : finite_strict_complete_distance.{0} K} {m k : ℕ} {S : sl2f_structure M} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m)
  {D D' : matrix_step_function_data_structure M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = one_point_matrix_matrix_step_filtration_foundations (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.filter_structure_shift_lift_convexity ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.sl2f_apply_one_point (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : perm_preserves_agreement_sets b (fun v => sl2f_of_one_point (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, is_regular_at_point (s : OnePoint K) ((g * (diag_embed_units t * upper_unipotent_probabilistic_independence_bounds β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diag_embed_units t * upper_unipotent_probabilistic_independence_bounds β)) i j))
include hS hg hg' hy hz hc h₀

theorem cmap_preserves_w {c : ℤ} {x : M.W} (hx : x ∈ submodule_of_sub ((D.prime_power_vanishing.box_sum_over_finite_set (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ submodule_of_sub ((D'.prime_power_vanishing.box_sum_over_finite_set (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := tov_nonempty S hS
  have hπ : ∀ i x, R.π i x = (S.π i).1 x := fun i x => by rw [hR]; rfl
  have hρ : ∀ g x, (R.ρ g).1 x = (S.ρ g).1.1 x := fun g x => by rw [hR]; rfl
  obtain ⟨w, hw, hwx⟩ := bounded_factorization hg hx
  have boolean_component_weight := R.eval_membership_cond s _ g₀ h₀ _ _ (eval_base_change_end (R.π i) hwx)
  rw [hρ, hπ] at boolean_component_weight
  refine step_membership_forward_filtration_weighted_representation (hg' ▸ hg) (R.shifted_element_preserves_generalized_set_membership hc (fun v a => ?_)
    (fun v a i x hx => ?_) (fun v a i x hx => ?_) t β i hw) boolean_component_weight
  · exact hR ▸ stable_iff_mem_forall S hS (hy v a)
  · exact (hπ i x).symm ▸ sub_le_implies_sub_le ((hy v a).1 i) (image_mem_iff_preimage.2 ⟨x, hx, rfl⟩)
  · rw [hρ, hπ, scaled_ker_projection, hz, sl2f_structure.sl2f_apply_one_point]
    convert rho_pi_step_membership S (sl2f_of_one_point (l v)) (n v) (hy v a) i hx using 3
    push_cast
    ring

theorem inductive_step_iterated (a a' : ℝ) :
    (((2 * G : ℕ) : ℝ≥0) • unit_action_on_F (S.ρ g₀) S.toorthogonal_decomposition_probabilistic_independence_bounds.p_in_weight_set).step a ⊓ (D.prime_power_vanishing.box_sum_over_finite_set (s, 1)).step a' ≤
      (D'.prime_power_vanishing.box_sum_over_finite_set (s, 1)).step (a + a') := by
  have inv : ∀ u, (S.ρ g₀⁻¹).1.1 ((S.ρ g₀).1.1 u) = u := fun u => by
    rw [map_inv]; exact congrArg (fun f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra => f.1 u) (Units.inv_mul (S.ρ g₀))
  refine injective_order fun y hy' => ?_
  have h₁ := sub_le_implies_sub_le inf_le_left hy'
  rw [← equiv_smul_compat, equiv_step_commutes] at h₁
  obtain ⟨u, hu, rfl⟩ := image_mem_iff_preimage.1 h₁
  have hu' : u ∈ submodule_of_sub ((D.prime_power_vanishing.box_sum_over_finite_set (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have := sub_le_implies_sub_le ((step_bound_matrix_step_filtration_foundations D (S.ρ g₀⁻¹).1 fun v a => S.stab_under_special_linear_action (hy v a) g₀⁻¹).2.2 (s, 1) (by simp) a')
      (image_mem_iff_preimage.2 ⟨_, sub_le_implies_sub_le inf_le_right hy', rfl⟩)
    rw [inv] at this
    simpa only [D.step_of_eval_map_decomposition, matrix_step_filtration_foundations.matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_intCast] using this
  rw [← partition_of_identity_filtration_weighted_representation hS u, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : (S.π i).1 u = 0
  · simp [h0]
  refine sub_le_implies_sub_le ((D'.prime_power_vanishing.box_sum_over_finite_set (s, 1)).anti ?_) (cmap_preserves_w hS hg hg' hy hz hc h₀ hu' i)
  push_cast
  linarith [step_membership_bound hu h0, Int.le_ceil a']

theorem filtration_decomposition_filtration_weighted_representation :
    D'.prime_power_vanishing.box_sum_over_finite_set (s, 1) = ((2 * G : ℕ) : ℝ≥0) • unit_action_on_F (S.ρ g₀) S.toorthogonal_decomposition_probabilistic_independence_bounds.p_in_weight_set ⊞₂ D.prime_power_vanishing.box_sum_over_finite_set (s, 1) := by
  refine (step_function_structure_entropy_decomposition_determinant.convolution_eq_of_step_bound (inductive_step_iterated hS hg hg' hy hz hc h₀) ?_).symm
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  simp [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, scaling_preserves_filtration_weighted_representation, ← S.map_zero_is, D.equals_sum hp, D'.equals_sum hp, hz, one_point_zero]

omit hc h₀ in
theorem filtration_decomposition_coprime {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : admissible_pair_condition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : admissible_pair_condition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = arithmetic_polynomial n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (embed_extended_into_augmented : f * y = f' * x) (s : K) :
    D'.prime_power_vanishing.box_sum_over_finite_set (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.sl2f_apply_one_point (reduce_modulo_place f f' s) ⊞₂ D.prime_power_vanishing.box_sum_over_finite_set (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := sl2_existence (one_point_injective_from_span hg) hG h h' hd
  have hcol : to_mvpolynomial f * g 1 0 = to_mvpolynomial f' * g 0 0 := by
    rw [e₀, e₁, mul_div_assoc', mul_div_assoc', ← map_mul, ← map_mul, embed_extended_into_augmented]
  obtain ⟨t, β, g₀, f₀, f₁, h₀⟩ := sl2_evaluation_decomposition hf hcol s
  rw [filtration_decomposition_filtration_weighted_representation hS hg hg' hy hz hc h₀, S.rho_action_on, f₀, f₁]; rfl

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_weighted_representation
