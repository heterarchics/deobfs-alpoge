module

public import Proofs.weighted_family_properties
import Proofs.tensor_eval_bounds
import Proofs.fiber_product_entropy
import Proofs.scaling_tag_identities

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ'] (F : Flat)

theorem comparison_of_expressions_under_norm_bounds {s R G : ℝ} (hG : 0 < G) (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ)
    (b' : κ' → weighted_family B) (a' : ι' → weighted_family B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R)
    (hb : ∀ k, (b k).max_distance ≤ R) (ha : ∀ i, (a i).max_distance ≤ R)
    (hb' : ∀ k, (b' k).max_distance ≤ R) (ha' : ∀ i, (a' i).max_distance ≤ R) [Nonempty A] [Nonempty B] :
    let P := (onepoint_action s (fun k : κ × κ' => (b k.1).mul (b' k.2))
      (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (onepoint_action s b a m).ex F G * (onepoint_action s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  have n := weighted_family.norm_bounded_by_max_distance (A := A)
  have n' := weighted_family.norm_bounded_by_max_distance (A := B)
  refine ⟨fiber_product_tensor_decomposition.tensor_ex_kronecker_lower_bound F b a m b' a' m' hG, ?_⟩
  refine (fiber_product_tensor_decomposition.tensor_ex_kronecker_upper_bound F b a m b' a' m' hG hR (fun k l => (n _ l).trans (hb k))
    (fun i l => (n _ l).trans (ha i)) (fun k l => (n' _ l).trans (hb' k))
    (fun i l => (n' _ l).trans (ha' i))).trans ?_
  have := Real.pi_le_four
  gcongr
  · exact mul_nonneg (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 ..)
  · linarith

theorem ex_mul_multiplicativity (s G : ℝ) (t u : weighted_family A) (t' u' : weighted_family B) :
    (pair_height_add s (t.mul t') (u.mul u')).ex F G = (pair_height_add s t u).ex F G * (pair_height_add s t' u').ex F G :=
  fiber_product_tensor_decomposition.ex_mul_multiplicativity F s G t u t' u'
theorem ex_scaling_by_exp_factor (s G c d : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ) :
    (onepoint_action s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (onepoint_action s b a m).ex F G := by
  rw [ex_shift_scales_by_exp, add_comm]
theorem ex_product_decomposition_v2 {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)]
    (s G : ℝ) (t u : ∀ p, weighted_family (A p)) :
    (pair_height_add s (weighted_family.iInf_mem_x t) (weighted_family.iInf_mem_x u)).ex F G = ∏ p, (pair_height_add s (t p) (u p)).ex F G :=
  fiber_product_tensor_decomposition.ex_product_decomposition_v2 F s G t u
theorem tensor_ex_unit_power_bound {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G)
    (t : weighted_family A) (a : ι → weighted_family A) :
    (onepoint_action s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (onepoint_action s (fun _ : Unit => weighted_family.iInf_mem_x fun _ : P => t) (fun f : P → ι => weighted_family.iInf_mem_x fun p => a (f p))
        fun _ _ => 1).ex F G :=
  fiber_product_tensor_decomposition.tensor_ex_unit_power_bound F hG t a
theorem add_composition_decompose (s s' : ℝ) (t u : weighted_family A) : (pair_height_add (s + s') t u).structure_dominance_transitive_closure
    ((pair_height_add s (weighted_family.pair_bounded A) u).mul ((pair_height_add s' t (weighted_family.pair_bounded A)).shift !₂[0, s])) :=
  fiber_product_tensor_decomposition.add_composition_decompose s s' t u

theorem shifted_convolution_special_case (s : ℝ) (τ u : weighted_family A) : (pair_height_add s τ u).structure_dominance_transitive_closure ((pair_height_add s (weighted_family.pair_bounded A) u).mul
    ((pair_height_add 0 τ (weighted_family.pair_bounded A)).shift !₂[0, s])) := by
  simpa using add_composition_decompose s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
  {𝒰 : Filter S} [𝒰.NeBot] {s : ℝ} {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)}
  {u' : C' → ∀ σ, weighted_family (ℬ σ)} {t' : R' → ∀ σ, weighted_family (ℬ σ)}

theorem asymptotic_convergence_condition.mul (hs : 0 < s) {r : finite_generation_bound C R} {r' : finite_generation_bound C' R'} {r₂ : finite_generation_bound (C × C') (R × R')}
    (h : asymptotic_convergence_condition F 𝒰 s u t r) (h' : asymptotic_convergence_condition F 𝒰 s u' t' r')
    (h₂ : asymptotic_convergence_condition F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : vanishing_weight_condition 𝒰 u) (ht : vanishing_weight_condition 𝒰 t) (hu' : vanishing_weight_condition 𝒰 u') (ht' : vanishing_weight_condition 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C')
    (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, h_is_unit_5, h_final_bound_4⟩ := tagged_matrix_limit_convergence.joint_uniform_d_bound hu ht (fun i => (a i).c) (b · |>.c)
  obtain ⟨ρ', h_one_le_rho_2, k_nonneg, h_applied_result_3, h_rho_prop_2⟩ :=
    tagged_matrix_limit_convergence.joint_uniform_d_bound hu' ht' (fun i => (a' i).c) (b' · |>.c)
  have l₂ := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← scaling_tag_identities.up_mul_adds_scalars_scaling_tag_identities_3] at l₂
  rw [← NNReal.coe_inj, NNReal.coe_mul]
  have l := (h b a m).mul (h' b' a' m')
  refine le_antisymm (le_of_tendsto_of_tendsto l₂ (tagged_matrix_limit_convergence.exp_perturbation_preserves_limit (s := s) l
    (hρ.add h_one_le_rho_2 |>.trans (by simp)) (Real.log (Fintype.card (ι × ι')) +
      Real.log (Fintype.card (κ × κ')))) ?_) (le_of_tendsto_of_tendsto l l₂ ?_) <;>
    filter_upwards [hA] with σ ⟨_, _⟩
  · exact fiber_product_tensor_decomposition.tensor_ex_kronecker_upper_bound F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (k_nonneg σ))
      (fun k l => (h_final_bound_4 σ k l).trans (le_add_of_nonneg_right (k_nonneg σ)))
      (fun i l => (h_is_unit_5 σ i l).trans (le_add_of_nonneg_right (k_nonneg σ)))
      (fun k l => (h_rho_prop_2 σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      (fun i l => (h_applied_result_3 σ i l).trans (le_add_of_nonneg_left (h0 σ)))
  · exact fiber_product_tensor_decomposition.tensor_ex_kronecker_lower_bound F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs

private theorem asymptotic_convergence_condition.limit_convergence_via_approximation (hs : 0 < s) {r : finite_generation_bound C R} (h : asymptotic_convergence_condition F 𝒰 s u t r) {τ t₀ : R}
    {ρ : S → ℝ} (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ)
    (hY : ∀ᶠ σ in 𝒰, ∃ Y : flat_instance_indexed_norm_entropy_fiber, Y.T ≠ 0 ∧ Y.int_to_real_add_hom F ≤ 0 ∧ (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧
      (t τ σ).structure_dominance_transitive_closure (fiber_product_tensor_decomposition.coproduct_filter_object (t t₀ σ) Y)) : r.row_monotone_in_tag τ t₀ := by
  intro ι κ _ _ b a m c
  have e : ∀ (x : R) σ, (fun o : Option κ => (t (o.elim ⟨x, c⟩ b).c σ).up
      (-(s * (o.elim ⟨x, c⟩ b).h))) =
      fun o => o.elim ((t x σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) := by
    intro x σ; funext o; cases o <;> rfl
  have l := h (fun o => o.elim ⟨τ, c⟩ b) a m
  have l₀ := tagged_matrix_limit_convergence.exp_perturbation_preserves_limit (s := s) (h (fun o => o.elim ⟨t₀, c⟩ b) a m) hρ
    (Real.log 2)
  simp only [e] at l l₀
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto l l₀ ?_)
  filter_upwards [hY] with σ ⟨Y, hT, boolean_component_weight, hy, hi⟩
  refine (fiber_product_tensor_decomposition.single_step_exponential_bound F hi hT (h0 σ) hy hs _ _ _ m).trans
    (mul_le_mul_of_nonneg_right (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_plus_one_le_2n_plus_51 F (matrix_form_congr (fun o => ?_) (fun _ => .identity_2 _) m)
      hs) (by positivity))
  exact o.rec ((weighted_family.structure_dominance_transitive_closure.identity_2 _).up (by linarith)) fun _ => .identity_2 _

omit [𝒰.NeBot] in
private theorem eventual_approximation_existence {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (weighted_family.pair_bounded _).structure_dominance_transitive_closure (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).power_param F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : flat_instance_indexed_norm_entropy_fiber, Y.T ≠ 0 ∧ Y.int_to_real_add_hom F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).max_distance) ∧ (t τ σ).structure_dominance_transitive_closure (fiber_product_tensor_decomposition.coproduct_filter_object (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₁ h₂
  obtain ⟨Y, hT, boolean_component_weight, hy, hi⟩ :=
    fiber_product_tensor_decomposition.exists_approximation_with_small_disagreement F (t τ σ) (weighted_family.norm_nonneg_tensor_product_filtration _) (weighted_family.norm_bounded_by_max_distance _)
  exact ⟨Y, hT, boolean_component_weight ▸ h₂, hy, hi.trans (fiber_product_tensor_decomposition.apply_respects_equality h₁ Y)⟩

theorem asymptotic_convergence_condition.norm_at_inr_point (hs : 0 < s) {r : finite_generation_bound C R} (h : asymptotic_convergence_condition F 𝒰 s u t r) (ht : vanishing_weight_condition 𝒰 t)
    {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (weighted_family.pair_bounded _).structure_dominance_transitive_closure (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).power_param F ≤ 0) : r.row_monotone_in_tag τ t₀ :=
  h.limit_convergence_via_approximation F hs (ht τ) (fun _ => weighted_family.norm_nonneg_tensor_product_filtration _) (eventual_approximation_existence F h₀ hg)

theorem asymptotic_convergence_condition.relation_eval_first_component (hs : 0 < s) {sum_problem_instance_parameters : C → ∀ σ, weighted_family (𝒜 σ × ℬ σ)} {r₂ : finite_generation_bound C (R × R')}
    (h : asymptotic_convergence_condition F 𝒰 s sum_problem_instance_parameters (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : vanishing_weight_condition 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (weighted_family.pair_bounded _).structure_dominance_transitive_closure (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).power_param F ≤ 0)
    (k : R') : r₂.row_monotone_in_tag (τ, k) (t₀, k) :=
  h.limit_convergence_via_approximation F hs (ht τ) (fun _ => weighted_family.norm_nonneg_tensor_product_filtration _) <| (eventual_approximation_existence F h₀ hg).mono
    fun _ ⟨Y, hT, boolean_component_weight, hy, hi⟩ =>
      ⟨Y, hT, boolean_component_weight, hy, (hi.mul (.identity_2 _)).trans (fiber_product_tensor_decomposition.mul_apply_eq_apply_mul_right _ _ _)⟩
theorem asymptotic_convergence_condition.relation_eval_second_component (hs : 0 < s) {sum_problem_instance_parameters : C → ∀ σ, weighted_family (𝒜 σ × ℬ σ)} {r₂ : finite_generation_bound C (R × R')}
    (h : asymptotic_convergence_condition F 𝒰 s sum_problem_instance_parameters (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : vanishing_weight_condition 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (weighted_family.pair_bounded _).structure_dominance_transitive_closure (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).power_param F ≤ 0)
    (k : R) : r₂.row_monotone_in_tag (k, τ) (k, t₀) :=
  h.limit_convergence_via_approximation F hs (ht τ) (fun _ => weighted_family.norm_nonneg_tensor_product_filtration _) <| (eventual_approximation_existence F h₀ hg).mono
    fun _ ⟨Y, hT, boolean_component_weight, hy, hi⟩ =>
      ⟨Y, hT, boolean_component_weight, hy, ((weighted_family.structure_dominance_transitive_closure.identity_2 _).mul hi).trans (fiber_product_tensor_decomposition.mul_apply_eq_apply_mul_left _ _ _)⟩

theorem matrix_norm_structure_indexed_norm_entropy_fiber.row_monotone_in_tag.convergence_implies_indexed_norm_entropy_fiber {r : finite_generation_bound C R} {u u₀ : C} (h : r.swap_parity_below_bound.row_monotone_in_tag u u₀) :
    r.column_monotone_in_tag u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [scaling_tag_identities.double_tag_N_eq_N] using scaling_tag_identities.double_tag_implies h b a m c

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
