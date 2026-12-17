import Proofs.double_coset_stabilizer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem action_composition_group_action_height_bounds_2 (choice_q_H_pi_bound : symplectic_action_axiom) (β α : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : multiplicative_action_instance (β * α).1 τ = multiplicative_action_instance β.1 (multiplicative_action_instance α.1 τ) := by
  obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := choice_q_H_pi_bound g
  rw [a1, a1, a1, Submonoid.coe_mul, int_to_rat_mul]
  exact ((a_le_t_minus_invR_times_J_with_Q _ (a2 α).1).2 τ h).2.2 _ (a2 β).1
theorem gl_rep_one (choice_q_H_pi_bound : symplectic_action_axiom) (τ : triplet_structure g) : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  rw [(choice_q_H_pi_bound g).1, show omega_is_good (1 : multiplicative_submultiplicative g).1 = 1 from norm_one_group_action_estimates (R := ℚ)]; exact ((choice_q_H_pi_bound g).2.2.1 τ).1
theorem conjugation_formula_group_action_estimates {G : Type} [Group G] (α : multiplicative_submultiplicative g) (ρ : G →* multiplicative_submultiplicative g) (γ : G) : conjugated_representation α ρ γ = α * ρ γ * α⁻¹ := rfl
theorem monotone_in_c_predicate {G : Type} [Group G] {K c c' : ℕ} {p q : G → Prop} (h : ∀ γ, p γ → q γ) (hc : c ≤ c') :
    fraction_ring_embedding K c q → fraction_ring_embedding K c' p := fun ⟨w, hw⟩ =>
  ⟨w, fun γ => (Set.ncard_le_ncard (fun _ hj => h _ hj) (Set.toFinite _)).trans ((hw γ).trans hc)⟩
theorem monotone_in_Y_bound {τ : triplet_structure g} {Y Y' : ℝ} (h : Y ≤ Y') : choice_admissibility τ Y → choice_admissibility τ Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem up {W : ℝ} (hW : 2 ≤ W) {c c' : ℕ} (h : c ≤ c') : (W + 1) ^ c ≤ W ^ (2 * c') := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans (pow_le_pow_right₀ (by nlinarith) h)
theorem exp_lower_bound_group_action_estimates {Y : ℝ} (h : 2 ≤ Y) : 2 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
theorem eventually_neg_valuation {x : indexed_function g ℤ} (h : p_adic_valuation_bound_spectral_decomposition_core 4 (x - 1)) : ∃ z : indexed_function g ℤ, x = 1 + 4 • z := by
  choose z hz using h
  refine ⟨of z, eq_add_of_sub_eq' ?_⟩
  ext a b; rw [hz]; simp
theorem twisted_product_property {G : Type} [Group G] (σ σ' : G →* multiplicative_submultiplicative g) (h : ∀ γ, approx_mod_integer 4 (σ γ).1 1) (h' : ∀ γ, approx_mod_integer 4 (σ' γ).1 1)
    (y : indexed_function g ℤ) : cocycle_like_condition fun γ => kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹ := fun γ => by
  obtain ⟨p, hp⟩ := eventually_neg_valuation (congruent4_implies_det_divisible _ (h γ))
  obtain ⟨q, hq⟩ := eventually_neg_valuation (congruent4_implies_det_divisible _ (congruent_inv_preserved _ (h' γ)))
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, matrix_rep_mul_group_action_estimates, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (scaled_sum_in_span : subvariety_rank_equivalence) (gp : gl_n_over_l) (g c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* multiplicative_submultiplicative g) (A : Set G)
    (y : indexed_function g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, approx_mod_integer 4 (σ γ).1 1) → (∀ γ, approx_mod_integer 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → shift_le_out (Real.exp Y ^ c₁) y → approx_condition_A σ A (Real.exp Y ^ c₁) → approx_condition_A σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ sc_reaches_class → ∀ v v' : indexed_function g ℤ, ((∀ γ, p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹ * v - v' * (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹))) →
        l ∣ m) → fraction_ring_embedding K c fun γ => p_adic_valuation_bound_spectral_decomposition_core l (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹ * v - v' * (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹)) := by
  obtain ⟨c₃, scaled_sum_in_span⟩ := scaled_sum_in_span g
  obtain ⟨c₄, gp⟩ := gp g
  obtain ⟨c, hc⟩ := exists_nat_ceil_dominates_power (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 double_poly_map => ?_⟩
  obtain ⟨b, -⟩ := scaled_sum_in_span G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (twisted_product_property σ σ' f f' y) (hB.trans (power_ge_self hB _))
    fun k γ hw => bound_mono_real (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * sc_reaches_class, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul double_poly_map shift_two (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (degree_triple l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (monotone_in_c_predicate (fun _ k => k) (by omega))

theorem property_R_monotone (en : uniqueness_claim) (combined_gauge_map : growth_bound_def) (g c₀ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative g) 𝒯 A a τ₀ (Y : ℝ),
    hypothesis_structure_nonzero_weights c₀ ρ 𝒯 A a τ₀ Y → shift_le_out (Real.exp Y) (cast_to_complex (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, unimodular_closure_property 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → choice_admissibility (s false) (Y ^ c) := by
  obtain ⟨c₁, en⟩ := en g
  obtain ⟨c₂, combined_gauge_map⟩ := combined_gauge_map g c₀
  refine ⟨(c₂ + 2) * c₁, fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, witness_lie, N, h1, h2, h3, h4⟩ := combined_gauge_map G ρ 𝒯 A a τ₀ Y D hb
  refine monotone_in_Y_bound ?_ (en G ρ 𝒯 𝔥 witness_lie N D.height_bind_le s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have reduction_coordinate_height_dichotomy : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem sequence_selector_def (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, hc⟩ := exists_nat_ceil_dominates_power C 4
  refine ⟨c, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem main_valuation_existence : hypothesis_chain_for_unipotent_case_number_theoretic_transfer := fun choice_q_H_pi_bound lie_algebra_decomp equiv_preserves_unit_coordinate _ scaled_sum_in_span sum_bounded_by_next_growth gp r2 en combined_gauge_map existence_of_transition_matrix g c₀ => by
  obtain ⟨C, hC, equiv_preserves_unit_coordinate⟩ := equiv_preserves_unit_coordinate g
  obtain ⟨_, -, sum_bounded_by_next_growth⟩ := sum_bounded_by_next_growth g
  obtain ⟨c₁, sz⟩ := sequence_selector_def C hC
  obtain ⟨c₂, r2⟩ := r2 g
  obtain ⟨c₃, fin⟩ := fin scaled_sum_in_span gp g c₁ c₂
  obtain ⟨c₄, property_R_monotone⟩ := property_R_monotone en combined_gauge_map g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 h_bound_92 => ?_⟩
  have D' := (existence_of_transition_matrix g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (existence_of_transition_matrix g).2 α _ ha.1.1
  obtain ⟨witness_lie, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (sum_bounded_by_next_growth 𝔥 _ N v ((lie_algebra_decomp g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α witness_lie hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_lower_bound_group_action_estimates D'.two
  obtain ⟨integer_matrix_one, -, power_p_minus_one_in_closure, four_vector_interleave⟩ := sz _ hE
  have m0 := D.height_bind_le.mem _ D.base.2.2.2.1 false
  have m1 := (equivariance_of_embedding choice_q_H_pi_bound α m0).1
  have hb' := bound_mono_real hb le
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ γ : multiplicative_submultiplicative g, Eqv (Real.exp (Y + 1)) (multiplicative_action_instance α.1 (τ₀ false)) (multiplicative_action_instance γ.1 (multiplicative_action_instance α.1 (τ₀ false))) → _ := fun γ h =>
    (((equiv_preserves_unit_coordinate _ m1).2.2.2 _ (equivariance_of_embedding choice_q_H_pi_bound γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : approx_condition_A (conjugated_representation α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework _ (D'.eq x hx false)).1 power_p_minus_one_in_closure, bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework _ (D'.eq x hx false)).2 power_p_minus_one_in_closure⟩
  have e : ∀ γ, (conjugated_representation α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, inv_mul_cancel_left_2]; rfl
  have majorant_bound_xkt : shift_le_out (Real.exp (Y + 1) ^ c₁) (commutator_kronecker ((conjugated_representation α (ρ false) T).1 - 1)) := by
    refine bound_mono_real (entrywise_bound_triangle_ineq (entrywise_bound_sub_group_action_estimates (extract_witness_from_existential_bounded_field_degree_framework _ ?_).1 norm_bound_identity)) four_vector_interleave
    have k := (((equiv_preserves_unit_coordinate _ m0).2.2.2 _ (equivariance_of_embedding choice_q_H_pi_bound _ m0).1).2 _ (by linarith [exp_lower_bound_group_action_estimates hY]) hT).2.1 _ le
    have := (((equiv_preserves_unit_coordinate _ m0).2.2.2 _ (equivariance_of_embedding choice_q_H_pi_bound _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ m0, conjugation_formula_group_action_estimates, inv_mul_cancel_right, action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ m0]
  refine (r2 G _ _ A _ T witness_lie N _ D'.height_bind_le D.gen (hE.trans integer_matrix_one) sh majorant_bound_xkt (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((lie_algebra_decomp g _).2.1 witness_lie ha'.1).1 hp' (hN.trans (le.trans integer_matrix_one))).imp
    (fun h => g1 _ (monotone_in_Y_bound (up hY (by omega)) (property_R_monotone G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ witness_lie ha' h)))
    fun ⟨m, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ => ?_
  · simpa [conjugation_formula_group_action_estimates] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * mul_inv_cancel_left_2 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : multiplicative_submultiplicative g, coord_is_special ℤ γ = γ.1 := fun γ => by ext; simp [coord_is_special]
    have := action_preserves_isotropic α _ h_bound_92
    rwa [conjugate_by_gamma_group_action_analytic_solution, z, z] at this
  · obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := fin G _ _ A _ _ K m D.gen (D'.height_bind_le.four false) (D'.height_bind_le.four false) D'.two
      (hE.trans integer_matrix_one) majorant_bound_xkt sh sh matrix_right_inverse matrix_left_inverse
    refine ⟨sc_reaches_class, n1, shift_two.trans (Real.exp_le_exp.2 ?_), fun l hl hd => monotone_in_c_predicate (fun γ h => ?_) (by omega)
      (degree_triple l hl hd _ _ fun h => unit_shift_lemma l fun γ => by simpa only [conjugate_minus_one_identity] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [conjugate_minus_one_identity, e, ← conjugation_commutes_with_embedding]
      convert det_divisible_left_mul (det_divisible_right_mul (kronecker_conjugation_matrix α) h) (kronecker_conjugation_matrix α⁻¹) using 1
      generalize commutator_kronecker ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) kronecker_conjugation_matrix α * x * matrix_rep_inv_left α * v * kronecker_conjugation_matrix α⁻¹ - kronecker_conjugation_matrix α * v * matrix_rep_inv_left α * x * kronecker_conjugation_matrix α⁻¹

theorem trivial_intertwining_iff_identity : hypothesis_chain_for_diophantine_case := fun choice_q_H_pi_bound lie_algebra_decomp equiv_preserves_unit_coordinate _ scaled_sum_in_span sum_bounded_by_next_growth gp A_factorial_bound r1 en combined_gauge_map existence_of_transition_matrix g c₀ => by
  obtain ⟨C, hC, equiv_preserves_unit_coordinate⟩ := equiv_preserves_unit_coordinate g
  obtain ⟨_, -, sum_bounded_by_next_growth⟩ := sum_bounded_by_next_growth g
  obtain ⟨c₁, sz⟩ := sequence_selector_def C hC
  obtain ⟨c₂, r1⟩ := r1 g
  obtain ⟨c₃, fin⟩ := fin scaled_sum_in_span gp g c₁ c₂
  obtain ⟨c₄, property_R_monotone⟩ := property_R_monotone en combined_gauge_map g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN graded_alg_hom_iterated cl q0 q_bracket_bound ne => ?_⟩
  let β : Bool → multiplicative_submultiplicative g := fun j => cond j (α * κ⁻¹) α
  have D' := (existence_of_transition_matrix g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (existence_of_transition_matrix g).2 α _ ha.1.1
  obtain ⟨witness_lie, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (sum_bounded_by_next_growth 𝔥 _ N v ((lie_algebra_decomp g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α witness_lie hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_lower_bound_group_action_estimates D'.two
  have h_k_exists_3 : 1 ≤ Real.exp Y := by linarith [exp_lower_bound_group_action_estimates hY]
  obtain ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure, -⟩ := sz _ hE
  have m0 := D.height_bind_le.mem _ D.base.2.2.2.1
  have m1 := D'.height_bind_le.mem _ D'.base.2.2.2.1
  have mb' := (equivariance_of_embedding choice_q_H_pi_bound α graded_alg_hom_iterated).1
  have mk := (equivariance_of_embedding choice_q_H_pi_bound κ graded_alg_hom_iterated).1
  have prime_bound : multiplicative_action_instance (α * κ⁻¹).1 (multiplicative_action_instance κ.1 b) = multiplicative_action_instance α.1 b := by rw [← action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ graded_alg_hom_iterated, inv_mul_cancel_right]
  have hb' := bound_mono_real hb le
  have bound_iterated := (((equiv_preserves_unit_coordinate _ (m1 false)).2.2.2 _ mb').2 _ h_k_exists_3 ((((equiv_preserves_unit_coordinate _ (m0 false)).2.2.2 _ graded_alg_hom_iterated).2 _ h_k_exists_3 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have pm_identity := (((equiv_preserves_unit_coordinate _ (m0 true)).2.2.2 _ mk).2 _ h_k_exists_3 q_bracket_bound).2.2.2.1 (α * κ⁻¹)
  rw [prime_bound] at pm_identity
  have k_leq_R_bound := bound_mono_real ((((equiv_preserves_unit_coordinate _ mb').2.2.2 _ (m1 true)).2 _ h_k_exists_3
    (((equiv_preserves_unit_coordinate _ (m1 true)).2.2.2 _ mb').2 _ h_k_exists_3 pm_identity).1).2.2.2.2.1 _ bound_iterated)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ j, ∀ x ∈ A, ∀ B, shift_le_out B (cast_to_complex (map_submodule_by_linear β τ₀ j)) → _ := fun j x hx B h =>
    (((equiv_preserves_unit_coordinate _ (m1 j)).2.2.2 _ (equivariance_of_embedding choice_q_H_pi_bound _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, approx_condition_A (conjugated_representation (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework false x hx _ hb').1 power_p_minus_one_in_closure, bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework false x hx _ hb').2 power_p_minus_one_in_closure⟩
    · exact ⟨bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework true x hx _ k_leq_R_bound).1 total_scale, bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework true x hx _ k_leq_R_bound).2 total_scale⟩
  have h_in_closure_2 : (fun _ => multiplicative_action_instance α.1 b) ∈ closure (map_submodule_by_linear β '' 𝒯) := by
    have co : ContinuousOn (map_submodule_by_linear β) {τ | ∀ j, τ j ∈ symm_implies g} := continuousOn_pi.2 fun j => by
      simp only [map_submodule_by_linear, (choice_q_H_pi_bound g).1]
      exact ((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (multiplicative_action_instance κ.1 b) b) (by rintro (_ | _); exacts [graded_alg_hom_iterated, mk])).mono
      D.height_bind_le.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact prime_bound.symm
  have hs' : map_submodule_by_linear β s ∈ map_submodule_by_linear β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ witness_lie N _ ((A_factorial_bound g).2 G _ _ D'.height_bind_le).1 D.gen (hE.trans integer_matrix_one) sh ⟨h_in_closure_2, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.height_bind_le.mem _ hs'⟩ ((lie_algebra_decomp g _).2.1 witness_lie ha'.1).1 hp' (hN.trans (le.trans integer_matrix_one)) fun h => ne ?_).imp
    (fun h => g1 _ (monotone_in_Y_bound (up hY (by omega)) (property_R_monotone G _ _ A _ _ _ D' hb' _ hs' witness_lie ha' h)))
    fun ⟨m, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ => ?_
  · have : multiplicative_action_instance (κ * α⁻¹).1 (multiplicative_action_instance (α * κ⁻¹).1 (s true)) = multiplicative_action_instance (κ * α⁻¹).1 (multiplicative_action_instance α.1 (s false)) := congrArg _ h
    rwa [← action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ (D.height_bind_le.mem s hs _), ← action_composition_group_action_height_bounds_2 choice_q_H_pi_bound _ _ (D.height_bind_le.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, gl_rep_one choice_q_H_pi_bound] at this
  · obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := fin G _ _ A 1 _ K m D.gen (D'.height_bind_le.four true) (D'.height_bind_le.four false) D'.two
      (hE.trans integer_matrix_one) (bound_mono_real norm_bound_identity (by linarith)) (sh true) (sh false) matrix_right_inverse matrix_left_inverse
    refine ⟨sc_reaches_class, n1, shift_two.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => monotone_in_c_predicate (fun γ h => ?_) (by omega)
      (degree_triple l hl hd _ (kronecker_conjugation_matrix (α * κ⁻¹) * v' * kronecker_conjugation_matrix (α * κ⁻¹)⁻¹) fun h => unit_shift_lemma l _ fun γ => by
        simpa only [mul_one, ← matrix_rep_mul_group_action_estimates] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : kronecker_conjugation_matrix (conjugated_representation (β true) (ρ true) γ) * 1 * kronecker_conjugation_matrix (conjugated_representation (β false) (ρ false) γ)⁻¹ =
          kronecker_conjugation_matrix (α * κ⁻¹) * kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹) * kronecker_conjugation_matrix α⁻¹ := by
        simp only [mul_one, ← matrix_rep_mul_group_action_estimates, conjugation_formula_group_action_estimates, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert det_divisible_left_mul (det_divisible_right_mul (kronecker_conjugation_matrix (α * κ⁻¹)) h) (kronecker_conjugation_matrix α⁻¹) using 1
      generalize kronecker_conjugation_matrix (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) kronecker_conjugation_matrix δ * x * matrix_rep_inv_left α * v * kronecker_conjugation_matrix α⁻¹ - kronecker_conjugation_matrix δ * v' * matrix_rep_inv_left δ * x * kronecker_conjugation_matrix α⁻¹

end matrix_quadratic_form_bounds.number_theoretic_transfer.G
