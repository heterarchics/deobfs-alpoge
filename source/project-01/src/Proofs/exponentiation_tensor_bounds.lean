module

public import Proofs.tensor_norm_entailment
import Proofs.kronecker_expectation
import Proofs.fiber_product_potential
import Proofs.tag_scaling_identities

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat)

private theorem exp_pi_le_exp_seven {x R c G : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c) (hG : 0 < G) :
    x * Real.exp (Real.pi * R * c / G) ≤ x * Real.exp (7 * R * c / G) := by
  have : Real.pi ≤ 7 := Real.pi_le_four.trans (by norm_num)
  gcongr

theorem tensor_product_exponent_bound {s R G : ℝ} (hG : 0 < G) (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ) (b' : κ' → weighted_family B)
    (a' : ι' → weighted_family B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R) (hb : ∀ k, (b k).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) (ha : ∀ i, (a i).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R)
    (hb' : ∀ k, (b' k).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) (ha' : ∀ i, (a' i).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) [Nonempty A] [Nonempty B] :
    let P := (onepoint_action s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (onepoint_action s b a m).ex F G * (onepoint_action s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) :=
  ⟨fiber_product_tensor_decomposition.product_expectation_upper_bound F b a m b' a' m' hG, (fiber_product_tensor_decomposition.kronecker_expectation_upper_bound F b a m b' a' m' hG hR
    (fun k l => ((b k).component_norm_le_norm l).trans (hb k)) (fun i l => ((a i).component_norm_le_norm l).trans (ha i))
    (fun k l => ((b' k).component_norm_le_norm l).trans (hb' k)) fun i l => ((a' i).component_norm_le_norm l).trans (ha' i)).trans
    (exp_pi_le_exp_seven (mul_nonneg (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..)) hR
      (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) hG)⟩

theorem ex_multiplicative_in_product (s G : ℝ) (t u : weighted_family A) (t' u' : weighted_family B) :
    (computable_pair_computable_function_closure_5_2 s (t.mul t') (u.mul u')).ex F G = (computable_pair_computable_function_closure_5_2 s t u).ex F G * (computable_pair_computable_function_closure_5_2 s t' u').ex F G :=
  fiber_product_tensor_decomposition.ex_multiplicative_in_product F s G t u t' u'
theorem ex_up_scaling (s G c d : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix κ ι ℚ) :
    (onepoint_action s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (onepoint_action s b a m).ex F G := add_comm d c ▸ exponent_shift_scaling F b a m d c
theorem ex_pi_product_decomposition {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)] (s G : ℝ)
    (t u : ∀ p, weighted_family (A p)) :
    (computable_pair_computable_function_closure_5_2 s (weighted_family.Sub_prod t) (weighted_family.Sub_prod u)).ex F G = ∏ p, (computable_pair_computable_function_closure_5_2 s (t p) (u p)).ex F G := fiber_product_tensor_decomposition.ex_pi_product_decomposition F s G t u
theorem ex_card_power_inequality {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G) (t : weighted_family A)
    (a : ι → weighted_family A) : (onepoint_action s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (onepoint_action s (fun _ : Unit => weighted_family.Sub_prod fun _ : P => t) (fun f : P → ι => weighted_family.Sub_prod fun p => a (f p))
        fun _ _ => 1).ex F G := fiber_product_tensor_decomposition.ex_card_power_inequality F hG t a
theorem ex_add_split (s s' : ℝ) (t u : weighted_family A) :
    (computable_pair_computable_function_closure_5_2 (s + s') t u).structure_dominance_transitive_closure ((computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family A) u).mul ((computable_pair_computable_function_closure_5_2 s' t (weighted_family.delta_family A)).shift !₂[0, s])) :=
  fiber_product_tensor_decomposition.ex_add_split s s' t u

theorem ex_zero_shift_decomposition (s : ℝ) (τ u : weighted_family A) : (computable_pair_computable_function_closure_5_2 s τ u).structure_dominance_transitive_closure ((computable_pair_computable_function_closure_5_2 s (weighted_family.delta_family A) u).mul
    ((computable_pair_computable_function_closure_5_2 0 τ (weighted_family.delta_family A)).shift !₂[0, s])) := by
  simpa only [add_zero] using ex_add_split s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)] {𝒰 : Filter S} [𝒰.NeBot]
  {s : ℝ} {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)} {u' : C' → ∀ σ, weighted_family (ℬ σ)} {t' : R' → ∀ σ, weighted_family (ℬ σ)}

theorem asymptotic_convergence_condition.mul (hs : 0 < s) {r : finite_gen_and_algebraic_trivial C R} {r' : finite_gen_and_algebraic_trivial C' R'} {r₂ : finite_gen_and_algebraic_trivial (C × C') (R × R')} (h : asymptotic_convergence_condition F 𝒰 s u t r)
    (h' : asymptotic_convergence_condition F 𝒰 s u' t' r')
    (h₂ : asymptotic_convergence_condition F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : vanishing_weight_condition 𝒰 u) (ht : vanishing_weight_condition 𝒰 t) (hu' : vanishing_weight_condition 𝒰 u') (ht' : vanishing_weight_condition 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, ha, hb⟩ := tagged_matrix_limit_convergence.uniform_bound_exists_two_families hu ht (fun i => (a i).c) fun k => (b k).c
  obtain ⟨ρ', h_one_le_rho, k_nonneg_2, ha', hb'⟩ := tagged_matrix_limit_convergence.uniform_bound_exists_two_families hu' ht' (fun i => (a' i).c) fun k => (b' k).c
  have hP := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← scaling_tag_identities.up_mul_adds_scalars_scaling_tag_identities_2] at hP
  have hQ := (h b a m).mul (h' b' a' m')
  refine NNReal.coe_injective (le_antisymm ?_ ?_)
  · refine le_of_tendsto_of_tendsto hP (tagged_matrix_limit_convergence.tendsto_exp_correction (s := s) hQ (by simpa using hρ.add h_one_le_rho)
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ')))) ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact fiber_product_tensor_decomposition.kronecker_expectation_upper_bound F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (k_nonneg_2 σ))
      (fun k l => (hb σ k l).trans (le_add_of_nonneg_right (k_nonneg_2 σ)))
      (fun i l => (ha σ i l).trans (le_add_of_nonneg_right (k_nonneg_2 σ)))
      (fun k l => (hb' σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      fun i l => (ha' σ i l).trans (le_add_of_nonneg_left (h0 σ))
  · refine le_of_tendsto_of_tendsto hQ hP ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact fiber_product_tensor_decomposition.product_expectation_upper_bound F _ _ m _ _ m' hs

private theorem asymptotic_convergence_condition.tagged_convergence_criterion (hs : 0 < s) {r : finite_gen_and_algebraic_trivial C R} (h : asymptotic_convergence_condition F 𝒰 s u t r) {τ t₀ : R} {ρ : S → ℝ}
    (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) (hY : ∀ᶠ σ in 𝒰, ∃ Y : flat_instance_indexed_norm_entropy_fiber, Y.T ≠ 0 ∧ Y.flat_energy F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧ (t τ σ).structure_dominance_transitive_closure (fiber_product_tensor_decomposition.coproduct_filter_object (t t₀ σ) Y)) : r.monotone_in_tau τ t₀ := by
  intro ι κ _ _ b a m c
  have e (k : R) (σ) : (fun o : Option κ => (t (o.elim ⟨k, c⟩ b).c σ).up (-(s * (o.elim ⟨k, c⟩ b).h))) =
      fun o => o.elim ((t k σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) :=
    funext fun o => by cases o <;> rfl
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (h _ a m)
    (tagged_matrix_limit_convergence.tendsto_exp_correction (s := s) (h _ a m) hρ (Real.log 2)) ?_)
  filter_upwards [hY] with σ ⟨Y, hY, ratio_le_sum_cross, hq, hi⟩
  rw [e, e]
  refine (fiber_product_tensor_decomposition.ex_bound_with_shifted_parameter F hi hY (h0 σ) hq hs ..).trans (mul_le_mul_of_nonneg_right
    ((entailment_congruence_indexed_norm_entropy_fiber_3 ?_ (fun _ => weighted_family.structure_dominance_transitive_closure.Le_refl _) m).ex_upper_bound_probabilistic_independence_bounds_2 F hs) (Real.exp_pos _).le)
  rintro (_ | k)
  exacts [(weighted_family.structure_dominance_transitive_closure.Le_refl _).up (add_le_of_nonpos_right ratio_le_sum_cross), weighted_family.structure_dominance_transitive_closure.Le_refl _]

omit [𝒰.NeBot] in
private theorem exists_y_element_bound {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (weighted_family.delta_family _).structure_dominance_transitive_closure (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).modified_energy_functional F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : flat_instance_indexed_norm_entropy_fiber, Y.T ≠ 0 ∧ Y.flat_energy F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) ∧ (t τ σ).structure_dominance_transitive_closure (fiber_product_tensor_decomposition.coproduct_filter_object (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₀ hg
  obtain ⟨Y, hY, ratio_le_sum_cross, hq, h⟩ := fiber_product_tensor_decomposition.existence_delta_D_K F (t τ σ) (t τ σ).norm_nonneg_tensor_product_filtration (t τ σ).component_norm_le_norm
  exact ⟨Y, hY, ratio_le_sum_cross.trans_le hg, hq, h.trans (fiber_product_tensor_decomposition.apply_respects_equality h₀ Y)⟩

theorem asymptotic_convergence_condition.filter_limit_single_component (hs : 0 < s) {r : finite_gen_and_algebraic_trivial C R} (h : asymptotic_convergence_condition F 𝒰 s u t r) (ht : vanishing_weight_condition 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (weighted_family.delta_family _).structure_dominance_transitive_closure (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).modified_energy_functional F ≤ 0) : r.monotone_in_tau τ t₀ :=
  h.tagged_convergence_criterion F hs (ht τ) (fun σ => (t τ σ).norm_nonneg_tensor_product_filtration) (exists_y_element_bound F h₀ hg)

theorem asymptotic_convergence_condition.pair_with_basepoint_left_R (hs : 0 < s) {sum_problem_instance_parameters : C → ∀ σ, weighted_family (𝒜 σ × ℬ σ)} {r₂ : finite_gen_and_algebraic_trivial C (R × R')}
    (h : asymptotic_convergence_condition F 𝒰 s sum_problem_instance_parameters (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : vanishing_weight_condition 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (weighted_family.delta_family _).structure_dominance_transitive_closure (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).modified_energy_functional F ≤ 0) (k : R') :
    r₂.monotone_in_tau (τ, k) (t₀, k) :=
  h.tagged_convergence_criterion F hs (ht τ) (fun σ => (t τ σ).norm_nonneg_tensor_product_filtration) ((exists_y_element_bound F h₀ hg).mono
    fun _ ⟨Y, hY, ratio_le_sum_cross, hq, hi⟩ => ⟨Y, hY, ratio_le_sum_cross, hq, (hi.mul (weighted_family.structure_dominance_transitive_closure.Le_refl _)).trans (fiber_product_tensor_decomposition.mul_apply_eq_apply_mul_right_compat ..)⟩)
theorem asymptotic_convergence_condition.pair_with_basepoint_right_R (hs : 0 < s) {sum_problem_instance_parameters : C → ∀ σ, weighted_family (𝒜 σ × ℬ σ)} {r₂ : finite_gen_and_algebraic_trivial C (R × R')}
    (h : asymptotic_convergence_condition F 𝒰 s sum_problem_instance_parameters (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : vanishing_weight_condition 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (weighted_family.delta_family _).structure_dominance_transitive_closure (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).modified_energy_functional F ≤ 0) (k : R) :
    r₂.monotone_in_tau (k, τ) (k, t₀) :=
  h.tagged_convergence_criterion F hs (ht τ) (fun σ => (t' τ σ).norm_nonneg_tensor_product_filtration) ((exists_y_element_bound F h₀ hg).mono
    fun _ ⟨Y, hY, ratio_le_sum_cross, hq, hi⟩ => ⟨Y, hY, ratio_le_sum_cross, hq, ((weighted_family.structure_dominance_transitive_closure.Le_refl _).mul hi).trans (fiber_product_tensor_decomposition.mul_apply_eq_apply_mul_left_compat ..)⟩)

theorem norm_structure_indexed_norm_entropy_fiber.monotone_in_tau.limit_implies_weak_limit {r : finite_gen_and_algebraic_trivial C R} {u u₀ : C} (h : r.swap_2.monotone_in_tau u u₀) : r.rmk_monotone_in_element u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [scaling_tag_identities.norm_double_wrap_eq_norm] using scaling_tag_identities.norm_implies_wrapped_norm h b a m c

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
