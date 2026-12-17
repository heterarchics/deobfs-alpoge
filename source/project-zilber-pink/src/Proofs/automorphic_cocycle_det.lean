import Proofs.automorphic_level_invariant
import Proofs.smooth_poly_eval
import Proofs.torus_norm_determinant
import Proofs.variety_local_parametrization_2
import Proofs.group_action_bounds
set_option autoImplicit false
namespace automorphic_forms.complex_factorization
open Matrix Complex Set automorphic_forms.sl2_triple_structure_analytic_structural_axioms automorphic_forms.prop_canonical_bound automorphic_forms.m_def_14 automorphic_forms.is_regular_zero automorphic_forms.integer_matrix_properties
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie separating_model_data h_omega_set symm_implies multiplicative_action_instance den lift_matrix_invariance rational_theta_series Z_F_family shifted_set compatible_tau_lie filtration_pair bounded_homogeneous_function_structure analytic_zariski_dense_extension span_membership_set)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k M : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → triplet_structure g → triplet_structure g} {j : G → triplet_structure g → ℂ} {Λ G₀ : Subgroup G}
  {Δ : Subgroup (multiplicative_submultiplicative g)} {f : triplet_structure g → ℂ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem den_cocycle_identity (δ γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    (den (δ * γ).1 τ).det = (den δ.1 (multiplicative_action_instance γ.1 τ)).det * (den γ.1 τ).det :=
  (congrArg det ((((matrix_quadratic_form_bounds.helper_lemma g).2.1 γ).2 τ h).2 δ)).trans (det_mul _ _)
theorem positive_det_nonzero_entry (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : (den γ.1 τ).det ≠ 0 := (((matrix_quadratic_form_bounds.helper_lemma g).2.1 γ).2 τ h).1
theorem j_cocycle_multiplicative (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) (δ γ : G) {τ : triplet_structure g} (h : τ ∈ h_omega_set 𝔥) : j (δ * γ) τ = j δ (a γ τ) * j γ τ :=
  (((d.mul τ h).2 γ).2 δ).2
theorem flat_one (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) {τ : triplet_structure g} (h : τ ∈ h_omega_set 𝔥) : j 1 τ ^ 2 = (den (1 : multiplicative_submultiplicative g).1 τ).det ^ (2 * w) := by
  have e1 := j_cocycle_multiplicative d 1 1 h
  have e2 := den_cocycle_identity 1 1 h.1
  rw [mul_one, (d.mul τ h).1] at e1
  rw [mul_one, gl_rep_one] at e2
  rw [(mul_eq_right₀ (jacobian_nonzero_on_domain d 1 h)).1 e1.symm, (mul_eq_right₀ (positive_det_nonzero_entry 1 h.1)).1 e2.symm, one_pow, one_pow]
def subgroup_pair_condition (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) : Subgroup (G × multiplicative_submultiplicative g) where
  carrier := {p | ∀ σ ∈ h_omega_set 𝔥, a p.1 σ = multiplicative_action_instance p.2.1 σ ∧ j p.1 σ ^ 2 = (den p.2.1 σ).det ^ (2 * w)}
  mul_mem' := fun {p q} hp hq σ t => by
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := hp _ (action_closes_on_set d q.1 t)
    rw [Prod.fst_mul, Prod.snd_mul, map_mul_distrib d _ _ t, j_cocycle_multiplicative d _ _ t, action_composition_group_action_height_bounds_2 _ _ t.1, den_cocycle_identity _ _ t.1, mul_pow, mul_pow,
      bound_iterated, k_leq_R_bound, (hq σ t).2, (hq σ t).1]
    exact ⟨rfl, rfl⟩
  one_mem' := fun σ t => ⟨(d.mul σ t).1.trans gl_rep_one.symm, flat_one d t⟩
  inv_mem' := fun {p} hp σ t => by
    have m := action_closes_on_set d p.1⁻¹ t
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := hp _ m
    have e : a p.1⁻¹ σ = multiplicative_action_instance (p.2⁻¹).1 σ := by rw [← is_regular_zero.action_inverse_cancels_orbit_closure_filter p.2 m.1, ← bound_iterated, action_inverse_right_group_action_orbit_separation d _ t]
    have e1 := flat_one d t
    rw [← mul_inv_cancel p.1, ← mul_inv_cancel p.2, j_cocycle_multiplicative d _ _ t, den_cocycle_identity _ _ t.1, mul_pow, mul_pow, k_leq_R_bound, ← e] at e1
    exact ⟨e, mul_left_cancel₀ (pow_ne_zero _ (positive_det_nonzero_entry _ m.1)) e1⟩
theorem property_R_monotone_with_params {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup K) (h : L.FiniteIndex) :
    (L.map p).relIndex p.range ≠ 0 :=
  Subgroup.index_comap _ p ▸ (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map p L)).index_ne_zero
theorem comap_finite_index {K A : Type} [Group K] [Group A] (p : K →* A) (L : Subgroup A) (h : L.FiniteIndex) :
    (L.comap p).FiniteIndex := ⟨(Subgroup.index_comap L p).symm ▸ Subgroup.FiniteIndex.index_ne_zero⟩
structure Pair (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) (M : ℕ) (Λ : Subgroup G) (Δ : Subgroup (multiplicative_submultiplicative g)) : Prop where
  top_divides_y0 : Λ.Normal
  fin : Λ.FiniteIndex
  le : Δ ≤ lift_matrix_invariance g M
  up : ∀ γ ∈ Λ, ∃ δ ∈ Δ, (γ, δ) ∈ subgroup_pair_condition d
  bounded_of_succ : ∀ δ ∈ Δ, ∃ γ ∈ Λ, (γ, δ) ∈ subgroup_pair_condition d
  cof : ∀ W ⊆ h_omega_set 𝔥, W.Nonempty → admissible_subgroup_condition M W (Δ ⊓ valuation_comap_le W)
theorem one_point_case_split_teichmuller_lift_aggregation (S : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝔥 a j w G₀ M 𝒯) (proper_subgroup_existence : Λ.FiniteIndex) : ∃ Λ₀ ≤ Λ, ∃ Δ, Pair S.exists_decomposition M Λ₀ Δ := by
  let p := (MonoidHom.fst G (multiplicative_submultiplicative g)).comp (subgroup_pair_condition S.exists_decomposition).subtype
  let q := (MonoidHom.snd G (multiplicative_submultiplicative g)).comp (subgroup_pair_condition S.exists_decomposition).subtype
  have s := comap_finite_index q _ (matrix_quadratic_form_bounds.index_type_option_holds g M 𝒯 S.compatible_structure_canonical_family).2.2.1
  have := S.fin
  have r : p.range.FiniteIndex := Subgroup.finiteIndex_of_le (H := G₀) fun γ u => (S.rep γ u).elim fun δ v =>
    ⟨⟨(γ, δ), fun σ t => ⟨(v σ t).1, by rw [(v σ t).2, ← pow_mul, mul_comm]⟩⟩, rfl⟩
  have f1 : (((lift_matrix_invariance g M).comap q).map p).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_ne_zero_trans (property_R_monotone_with_params p _ s) ((Subgroup.relIndex_top_right p.range).trans_ne r.index_ne_zero)⟩
  have f2 : (Λ ⊓ ((lift_matrix_invariance g M).comap q).map p).normalCore.FiniteIndex := inferInstance
  have le := (Λ ⊓ ((lift_matrix_invariance g M).comap q).map p).normalCore_le
  have := comap_finite_index p _ f2
  have phi_le_psi_of_neg_shift : (((Λ ⊓ ((lift_matrix_invariance g M).comap q).map p).normalCore.comap p ⊓ (lift_matrix_invariance g M).comap q).map q) ≤ lift_matrix_invariance g M :=
    fun _ ⟨_, u, e⟩ => e ▸ u.2
  refine ⟨_, le.trans inf_le_left, _, inferInstance, f2, phi_le_psi_of_neg_shift, fun γ u => ?_, fun _ ⟨x, u, e⟩ => ⟨_, u.1, e ▸ x.2⟩,
    fun W hW ⟨τ, t⟩ => ⟨inf_le_left.trans phi_le_psi_of_neg_shift, inf_le_right, ⟨?_⟩⟩⟩
  · obtain ⟨x, v, rfl⟩ := (le u).2
    exact ⟨_, ⟨x, ⟨u, v⟩, rfl⟩, x.2⟩
  · rw [Subgroup.inf_subgroupOf_right]
    exact Subgroup.relIndex_ne_zero_trans (property_R_monotone_with_params q _ inferInstance) fun z => (intersection_is_admissible S.compatible_structure_canonical_family W).fin.index_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_left (K := q.range) (fun δ u => (S.sep δ u.1 τ (hW t) (hW ((u.2 τ (hW t).1).2 t))).elim
        fun γ v => ⟨⟨(γ, δ), v.2⟩, rfl⟩) z)

theorem hypothesis_bundle_det_norm_condition (H : automorphic_form_factorization.good_element_structure_graded_factorization_step) : det_norm_condition g := fun γ _ h => (automorphic_form_factorization.action_preserves_set_and_transforms_cocycle H.ac γ h).2.2
theorem factorization_exponent_stability_result (H : automorphic_form_factorization.good_element_structure_graded_factorization_step) (l : filtration_pair g M 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ δ ∈ lift_matrix_invariance g M, ∀ τ ∈ symm_implies g, ∀ s : ℂ,
    rational_theta_series M (multiplicative_action_instance δ.1 τ) = s • rational_theta_series M τ → s ^ (2 * e) = (den δ.1 τ).det ^ e := by
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 l
  refine ⟨e, e0, fun δ m τ t s hs => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 τ t)
  have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t
  simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
  exact mul_right_cancel₀ (pow_ne_zero _ hi) e1
theorem low (H : automorphic_form_factorization.good_element_structure_graded_factorization_step) (l : filtration_pair g M 𝒯) : ∃ B : ℝ, ∀ τ ∈ symm_implies g, 1 ≤ B * ‖rational_theta_series M τ‖ ^ 2 * q_nonneg τ := by
  obtain ⟨-, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, e_base_sequence, hB⟩ := automorphic_form_factorization.entry_and_determinant_bounds (g := g) H.existence_bound_nat_param hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨(1 + B) / δ ^ 2, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (H.e7_weight_finset g).2.1 c₁ c _ hc cc r
  obtain ⟨i, hi⟩ := (hD _ r).1
  have bound_iterated := pow_le_pow_left₀ δ0.le (hi.trans (norm_le_pi_norm _ i)) 2
  have k_leq_R_bound : q_nonneg (multiplicative_action_instance γ.1 τ) * ‖(den γ.1 τ).det‖ = q_nonneg τ := (equiv_extension_pointwise_iff (hypothesis_bundle_det_norm_condition H) ⊤).excluded_index ⟨γ, trivial⟩ ⟨τ, t⟩
  obtain ⟨card_le_two_pow_T, block_matrix_assembly⟩ := norm_positive_and_squared r.1
  have le_two_pow_T := (hB _ r).2.2.1.trans (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left r.1.2.det_pos.le
    (one_le_pow₀ (n := g) one_le_two)).trans_eq block_matrix_assembly.symm) e_base_sequence.le)
  have poly_struct_invariance : 1 ≤ (1 + B) * q_nonneg (multiplicative_action_instance γ.1 τ) := by
    by_contra z
    have := mul_pos e_base_sequence card_le_two_pow_T
    nlinarith
  rw [(H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ τ t] at bound_iterated
  rw [← k_leq_R_bound, div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div (by positivity)]
  exact (one_mul _).ge.trans ((mul_le_mul poly_struct_invariance bound_iterated (by positivity) (by positivity)).trans_eq (by ring))
theorem modular_form_existence_from_pair (H : automorphic_form_factorization.good_element_structure_graded_factorization_step) (l : filtration_pair g M 𝒯) (le : Δ ≤ lift_matrix_invariance g M) (h : automorphic_growth_condition Δ k f) :
    ∃ e b : ℕ, 0 < e ∧ growth_condition_period_domain_smoothness_and_growth (symm_implies g) Δ M b fun τ => f τ ^ e := by
  obtain ⟨e, e0, he⟩ := factorization_exponent_stability_result H l
  obtain ⟨B, hB⟩ := low H l
  obtain ⟨C, hC⟩ := (h.pow e).bdd
  refine ⟨e, 2 * (k * e), e0, (h.pow e).jet_implies, ?_, C * B ^ (k * e), fun τ t => ?_⟩
  · rintro τ t _ - s ⟨⟨δ, u, rfl⟩, v⟩
    rw [(h.pow e).inv δ u τ t, mul_comm k, ← mul_assoc, pow_mul s, he δ (le u) τ t s v, pow_mul]
  · have p := (norm_positive_and_squared t).1
    have q := pos_of_mul_pos_left (one_pos.trans_le (hB τ t)) p.le
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k * e) (hB τ t))).trans ?_
    rw [mul_pow, mul_left_comm, mul_assoc, pow_mul _ 2, ← mul_pow B, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC τ t) (by positivity)
theorem monotone_of_G {W W' : Set (triplet_structure g)} {Δ' : Subgroup (multiplicative_submultiplicative g)} (h : growth_condition_period_domain_smoothness_and_growth W Δ M k f) (s : W' ⊆ W) (le : Δ' ≤ Δ) :
    growth_condition_period_domain_smoothness_and_growth W' Δ' M k f :=
  ⟨h.jet_implies.mono fun _ u => s u, fun τ t τ' t' c ⟨⟨δ, u, e⟩, v⟩ => h.inv τ (s t) τ' (s t') c ⟨⟨δ, le u, e⟩, v⟩,
    h.bdd.imp fun _ u τ t => u τ (s t)⟩
theorem modular_form_from_pair_and (H : automorphic_form_factorization.good_element_structure_graded_factorization_step) (S : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝔥 a j w G₀ M 𝒯) (P : Pair S.exists_decomposition M Λ Δ) (h : growth_condition_period_domain_smoothness_and_growth (symm_implies g) Δ M k f)
    {T : Finset (separating_model_data g M)} (hT : T ∈ 𝒯) : ∃ n, 0 < n ∧ (fun τ => (Z_F_family M T τ * f τ) ^ n) ∈ eval_family_on_support 𝔥 a j w Λ := by
  obtain ⟨e, e0, he⟩ := factorization_exponent_stability_result H S.compatible_structure_canonical_family
  obtain ⟨st, -, -, -, -, -, -, ratio_sequence⟩ := H.a2 g M 𝒯 S.compatible_structure_canonical_family
  have ch : bounded_homogeneous_function_structure M (4 ^ g) (Z_F_family M T) := by
    convert ratio_sequence _ _ (automorphic_form_factorization.product_polynomial_homogeneous S.compatible_structure_canonical_family hT) using 1
    funext τ
    simp [Z_F_family]
  have v := smooth_product (growth_condition_from_weaker_hypothesis subset_rfl ch) h
  obtain ⟨C, δ, n, C0, δ0, hs⟩ := automorphic_form_factorization.sequence_selector_def H S (constant_function_has_level_zero 1)
  obtain ⟨K, hK⟩ := automorphic_form_factorization.exponential_polynomial_bounded δ0 (g * (4 ^ g + k))
  obtain ⟨C', hC'⟩ := h.bdd
  have w_is_grade_zero := S.exists_decomposition.pos
  simp only [norm_one] at hs
  generalize 4 ^ g = N at v hs hK
  refine ⟨4 * (e * w), by positivity, 2 * (e * (N + k)), (v.jet_implies.mono fun _ u => u.1).pow _, fun γ u τ t => ?_,
    ((C * C') ^ 4 * C ^ (N + k) * K) ^ (2 * (e * w)), 0, fun τ t _ _ => ?_⟩
  · obtain ⟨d, d1, d2⟩ := P.up γ u
    obtain ⟨s, -, hs⟩ := (st d).1 (P.le d1) τ t.1
    have e1 : a γ τ = multiplicative_action_instance d.1 τ := (d2 τ t).1
    have e2 : j γ τ ^ 2 = (den d.1 τ).det ^ (2 * w) := (d2 τ t).2
    have g_inverse_lipschitz : (s ^ (N + k)) ^ (4 * (e * w)) = j γ τ ^ (2 * (e * (N + k))) :=
      calc _ = (s ^ (2 * e)) ^ (2 * w * (N + k)) := by ring
        _ = _ := by rw [he d (P.le d1) τ t.1 s hs, pow_mul (j γ τ), e2]; ring
    rw [e1, v.inv τ t.1 _ (is_regular_zero.group_action_preserves_subset d t.1) s ⟨⟨d, d1, rfl⟩, hs⟩, mul_pow, g_inverse_lipschitz]
  · obtain ⟨x, x0, -, h2, h3⟩ := hs τ t
    have p := positive_determinant_on_domain t
    have bound_iterated := pow_le_pow_left₀ (by positivity) (mul_le_mul (h2 T hT) (hC' τ t.1) (norm_nonneg _) (by positivity)) 4
    have k_leq_R_bound := pow_le_pow_left₀ (by positivity) h3 (N + k)
    have card_le_two_pow_T : Real.exp (-(δ * x)) ^ 4 ≤ Real.exp (-(δ * x)) :=
      pow_le_of_le_one (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by norm_num)
    have block_matrix_assembly : ‖Z_F_family M T τ * f τ‖ ^ 4 * (τ.map im).det ^ (N + k) ≤ (C * C') ^ 4 * C ^ (N + k) * K :=
      calc _ ≤ _ := norm_mul (Z_F_family M T τ) (f τ) ▸ mul_le_mul_of_nonneg_right bound_iterated (pow_pos p (N + k)).le
        _ = (C * C') ^ 4 * (Real.exp (-(δ * x)) ^ 4 * (‖rational_theta_series M τ‖ ^ 4 * (τ.map im).det) ^ (N + k)) := by ring
        _ ≤ (C * C') ^ 4 * (Real.exp (-(δ * x)) * (C * (1 + x) ^ g) ^ (N + k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul card_le_two_pow_T k_leq_R_bound (by positivity) (by positivity)) (by positivity)
        _ = (C * C') ^ 4 * C ^ (N + k) * (Real.exp (-(δ * x)) * (1 + x) ^ (g * (N + k))) := by
          rw [mul_pow C (_ ^ g), ← pow_mul]
          generalize (1 + x) ^ _ = z
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hK x x0) (by positivity)
    rw [pow_zero, mul_one, norm_pow]
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) block_matrix_assembly _)
    generalize ‖Z_F_family M T τ * f τ‖ = z
    ring

theorem main_existence_with_rank (hF : analytic_zariski_dense_extension) (H : automorphic_form_factorization.good_element_structure_graded_factorization_step) (S : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝔥 a j w G₀ M 𝒯) (P : Pair S.exists_decomposition M Λ Δ) {𝔩 : Lie g} {τ₀ : triplet_structure g}
    (hN : compatible_tau_lie 𝔩 τ₀) (hW : shifted_set 𝔩 τ₀ ⊆ h_omega_set 𝔥) : is_irreducible_component_irreducible_component_dimension_3 (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) (theta_image_set a Λ (shifted_set 𝔩 τ₀)) := by
  have d := S.exists_decomposition
  have t₀ : τ₀ ∈ shifted_set 𝔩 τ₀ := (matrix_quadratic_form_bounds.slice_set_lattice_properties_result g 𝔩 τ₀ hN).1
  have at_5 := subset_of_union_orbits (action_is_measurable_on_subgroup d Λ) hW
  refine ⟨separation_property_iff.2 ⟨orbit_closure_subset_of_invariant (action_is_measurable_on_subgroup d Λ) hW, fun q hq n => by_contra fun z => n ?_⟩, ⟨_, at_5 t₀⟩,
    fun Y Z y z u => ?_⟩
  · have := P.fin
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id S.compatible_structure_canonical_family
    obtain ⟨T, hT, hq'⟩ := bs.Z_F_family q hq.1
    obtain ⟨k, f, f1, f2, l_fixes_vector_c⟩ := inst_mem_setOf (hypothesis_bundle_det_norm_condition H) Δ hq.1 ((finite_range fun c : G ⧸ Λ => a c.out⁻¹ q).inter_of_left
      {t | ∀ δ ∈ Δ, multiplicative_action_instance δ.1 q ≠ t}) fun _ ⟨⟨c, e⟩, v⟩ => ⟨e ▸ (action_closes_on_set d _ hq).1, v⟩
    obtain ⟨e, b, e0, u⟩ := modular_form_existence_from_pair H S.compatible_structure_canonical_family P.le f1
    obtain ⟨s, s0, σ, hσ, hx⟩ := local_data_update hF S.compatible_structure_canonical_family hN (P.cof _ hW ⟨_, t₀⟩) (fun _ : Unit => b) (fun _ τ => f τ ^ e)
      (fun _ => monotone_of_G u (fun _ v => v.1) inf_le_left) (Sum.elim (rational_theta_series M q) fun _ => f q ^ e) (fun R hR => by
        set B : separating_model_data g M ⊕ Unit → ℕ := Sum.elim (fun _ => 1) fun _ => b
        set U : separating_model_data g M ⊕ Unit → triplet_structure g → ℂ := Sum.elim (fun i τ => rational_theta_series M τ i) fun _ τ => f τ ^ e
        have hU : ∀ i, growth_condition_period_domain_smoothness_and_growth (symm_implies g) Δ M (B i) (U i) := by
          rintro (i | i)
          exacts [growth_condition_from_weaker_hypothesis subset_rfl (by
            simpa [B, U] using (H.a2 g M 𝒯 S.compatible_structure_canonical_family).2.2.2.2.2.2.2 1 _ (MvPolynomial.isHomogeneous_X ℂ i)), u]
        have p_adic_prime_nonzero : ∀ τ ∈ shifted_set 𝔩 τ₀, row_update_single B U τ R = 0 := fun τ t => Polynomial.eq_zero_of_infinite_isRoot _
          ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs =>
            (mv_to_univariate_eval_eq_matrix_quadratic_form_bounds B U τ R s).trans (hR _ ⟨s, hs, τ, t, fun _ => rfl⟩))
        have l1 : row_update_single B U q R = 0 := Polynomial.ext fun n => by_contra fun ne => by
          obtain ⟨m, m0, k', F⟩ := modular_form_from_pair_and H S P (coeff_bounded_by_M hU R n) hT
          refine z ⟨_, ⟨k', F⟩, pow_ne_zero _ (mul_ne_zero hq' ne), ?_⟩
          rintro _ ⟨γ, v, τ, t, rfl⟩
          refine (F.inv γ v τ (hW t)).trans ?_
          rw [p_adic_prime_nonzero τ t, Polynomial.coeff_zero, mul_zero, zero_pow m0.ne', mul_zero]
        have choice_q_H_pi_bound := mv_to_univariate_eval_eq_matrix_quadratic_form_bounds B U q R 1
        rw [l1, Polynomial.eval_zero, show (fun i => 1 ^ B i * U i q) = Sum.elim (rational_theta_series M q) fun _ => f q ^ e from
          funext (by rintro (i | i) <;> simp [U])] at choice_q_H_pi_bound
        exact choice_q_H_pi_bound.symm) ⟨T, hT, hq'⟩
    have m := hW hσ
    have bracket_mul_vec_commute_phi : f σ ≠ 0 := fun v => pow_ne_zero e f2 ((hx (.inr ())).trans (by simp [v, e0.ne']))
    obtain ⟨δ, intermediate_field_witness, extended_derivation_on⟩ := bs.sep σ hσ.1 q hq.1 ⟨s, s0, funext fun i => by simpa using hx (.inl i)⟩
    obtain ⟨γ, -, h_intro_104⟩ := S.sep δ intermediate_field_witness σ m (extended_derivation_on ▸ hq)
    obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul Λ γ
    have e1 : a (γ : G ⧸ Λ).out⁻¹ q = a r.1⁻¹ σ := by
      rw [hr, extended_derivation_on, ← (h_intro_104 σ m).1, ← map_mul_distrib d _ _ m, _root_.mul_inv_rev, inv_mul_cancel_right]
    obtain ⟨β, h_beta_le_iterate, beta_plus_one_le_iter⟩ := P.up _ (inv_mem r.2)
    by_contra n
    refine mul_ne_zero (pow_ne_zero k (positive_det_nonzero_entry β hσ.1)) bracket_mul_vec_commute_phi ((f1.inv β h_beta_le_iterate σ hσ.1).symm.trans
      (l_fixes_vector_c _ ⟨⟨γ, e1.trans (beta_plus_one_le_iter σ m).1⟩, fun δ' v e' => n ?_⟩))
    obtain ⟨γ', v1, v2⟩ := P.bounded_of_succ δ' v
    exact ⟨γ'⁻¹ * r.1⁻¹, mul_mem (inv_mem v1) (inv_mem r.2), σ, hσ, by
      rw [map_mul_distrib d _ _ m, ((beta_plus_one_le_iter σ m).1.trans e'.symm).trans (v2 q hq).1.symm, inverse_preserves_normality d _ hq]⟩
  · have k : ∀ Y, ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) Y → ¬ theta_image_set a Λ (shifted_set 𝔩 τ₀) ⊆ Y → ∃ f, smooth_decay_condition (h_omega_set 𝔥) f ∧
        (∃ x ∈ shifted_set 𝔩 τ₀, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y y n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, l_fixes_vector_c⟩ := (separation_property_iff.1 y).2 x (hW t) fun c => n (unit_in_units_set d y γ v x c)
      exact ⟨f, f1.holo, ⟨x, t, f2⟩, l_fixes_vector_c⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, l_fixes_vector_c⟩ := k Y y fun c => n (.inl c)
    obtain ⟨f', q_factor, ⟨x', t', h_witness_24⟩, log_factorial_nonneg⟩ := k Z z fun c => n (.inr c)
    obtain ⟨D, Φ, c⟩ := matrix_quadratic_form_bounds.main_result_10 g 𝔩 τ₀ hN
    obtain ⟨p, hp, rfl⟩ := c.g_S_bound.ge t
    obtain ⟨p', hp', rfl⟩ := c.g_S_bound.ge t'
    exact ((matrix_quadratic_form_bounds.main_module_assembly _ D _ c.op c.conv (differentiable_composition c (u := f) (f1.mono fun _ v => hW v))).2 _
      (differentiable_composition c (u := f') (q_factor.mono fun _ v => hW v)) fun x v => mul_eq_zero.2
        ((u (at_5 (c.g_S_bound.le ⟨x, v, rfl⟩))).imp (l_fixes_vector_c _) (log_factorial_nonneg _))).elim (fun v => f2 (v p hp)) fun v => h_witness_24 (v p' hp')

end automorphic_forms.complex_factorization
