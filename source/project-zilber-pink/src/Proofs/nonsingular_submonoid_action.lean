import Proofs.holomorphic_domain_equivalence
import Proofs.matrix_measurable_topology
import Proofs.lie_group_action_analytic
import Proofs.arc_relation_property
import Proofs.adjugate_matrix_idempotent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.local_approximation_and_group_action
open Matrix Complex Metric Filter Topology
open W (height_growth_structure p_adic_norm_formula compatible_subring_structure symplectic_structure approx_pair_polynomial_approximation_bounds_2 covering_pair_data isomorphism_intertwining)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound coercion_difference t_pow_r_eq real_part_of_2i_mu lie_algebra_padic_definitions domain_regular_axiom gl_n_over_l ackermann_growth_bounds_3 matrix_inverse_data self_referential_bounded_existence_a type_one_condition uniform_bound_existence_matrix_determinant_diophantine_approximation_3)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up proj_second_component image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (evaluation_map_well_defined unit_element_one)
variable {D : data_bundle_almost_complex_lattice_automorphic}

def nonsingular_submonoid (gp : gl_n_over_l) (D : data_bundle_almost_complex_lattice_automorphic) : Submonoid (sq_matrix D.n ℝ) where
  carrier := height_growth_structure D
  mul_mem' ha hb := ((gp D).2.2.1 _ ha).2.2 _ hb
  one_mem' := by simpa [L.ad_zero_simultaneous_diagonalization_lie] using (gp D).2.1 0
theorem submonoid_element_is_nonsingular {gp : gl_n_over_l} (g : nonsingular_submonoid gp D) : uniformly_expressible_family D g.1 := ((gp D).2.2.1 _ g.2).1
instance (gp : gl_n_over_l) : Group (nonsingular_submonoid gp D) := { (inferInstance : Monoid (nonsingular_submonoid gp D)) with
  inv g := ⟨g.1⁻¹, ((gp D).2.2.1 _ g.2).2.1⟩
  inv_mul_cancel g := Subtype.ext (nonsing_inv_mul _ (submonoid_element_is_nonsingular g).1.1) }
instance (gp : gl_n_over_l) : MulAction (nonsingular_submonoid gp D) D.X where
  smul g x := ⟨g.1 *ᵥ x.1, (submonoid_element_is_nonsingular g).2 _ x.2⟩
  one_smul _ := Subtype.ext (one_mulVec _)
  mul_smul g h x := Subtype.ext (mulVec_mulVec x.1 g.1 h.1).symm
def y0_in_domain_X (D : data_bundle_almost_complex_lattice_automorphic) : D.X := ⟨D.y₀, mem_connectedComponentIn D.mem⟩

theorem distance_positive_for_nonzero (x : D.X) {v : vec_2 D.n ℝ} (h : v ≠ 0) : 0 < evaluation_norm_bound D x v :=
  (connectedComponentIn_subset _ _ x.2).2.dotProduct_mulVec_pos h
theorem distance_nonneg_local_approximation_and_group_action (x : D.X) (v : vec_2 D.n ℝ) : 0 ≤ evaluation_norm_bound D x v := by
  by_cases h : v = 0
  · simp [h, evaluation_norm_bound]
  · exact (distance_positive_for_nonzero x h).le
theorem theta_proportionality (y a b : vec_2 D.n ℝ) : evaluation_norm_bound D y (a + b) + evaluation_norm_bound D y (a - b) = 2 * evaluation_norm_bound D y a + 2 * evaluation_norm_bound D y b := by
  simp only [evaluation_norm_bound, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
  ring
theorem reflection_fixes_v {g : sq_matrix D.n ℝ} (h : uniformly_expressible_family D g) : isomorphism_intertwining D D g :=
  ⟨(rank_of_isUnit g ((isUnit_iff_isUnit_det g).2 h.1.1)).trans (Fintype.card_fin _), rfl, h.1.2, h.2 _ (y0_in_domain_X D).2⟩
theorem inj_on_cayley_transform {x z : D.X} (h : D.co D.y₀ x = D.co D.y₀ z) : x = z := by
  obtain ⟨a, b, -⟩ := ((L.arc_relation_property_instance D).1 D.y₀ (y0_in_domain_X D).2).2 _ x.2
  obtain ⟨-, c, -⟩ := ((L.arc_relation_property_instance D).1 D.y₀ (y0_in_domain_X D).2).2 _ z.2
  obtain ⟨-, u, -, v⟩ := (L.eventual_algebraicity_holds D).2.2 D.y₀ (y0_in_domain_X D).2
  rw [← h] at c
  exact Subtype.ext ((v (D.e2 (D.co D.y₀ x)) z ((L.eventual_algebraicity_holds D).1 _ (u _ a)) ⟨c.1, c.2⟩).1 x ⟨b.1, b.2⟩)
theorem of_lb_and {gp : gl_n_over_l} (g : nonsingular_submonoid gp D) {l t : sq_matrix D.n ℝ} (h : l * g.1 = g.1 * t) (x : D.X) : (g • x).1 ∈ symplectic_structure D l ↔ x.1 ∈ symplectic_structure D t := by
  refine and_congr (iff_of_true (g • x).2 x.2) ?_
  change l *ᵥ g.1 *ᵥ x.1 = g.1 *ᵥ x.1 ↔ _
  rw [mulVec_mulVec, h, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (submonoid_element_is_nonsingular g).1.1)).eq_iff

theorem p_adic_lift_bound {c d : ℕ} {t : sq_matrix D.n ℝ} {β χ} (h : matrix_inverse_data c D t D.y₀ (d := d) β χ) {C : ℝ} (h1 : 1 ≤ C) (hc : c ≤ C) :
    ∃ ψ : (Fin d → ℂ) → D.X, ψ 0 = y0_in_domain_X D ∧ (∀ a ∈ ball 0 1, (ψ a).1 ∈ symplectic_structure D t ∧ D.co D.y₀ (ψ a) = β a ∧ ∀ b ∈ ball 0 1,
      ‖a - b‖ ≤ C * √(coercion_difference D (ψ a) (ψ b)) ∧ √(coercion_difference D (ψ a) (ψ b)) ≤ ‖a - b‖) ∧
      (∀ x : D.X, x.1 ∈ symplectic_structure D t → C * √(coercion_difference D D.y₀ x) < 1 → x ∈ ψ '' ball 0 1) ∧
      ∀ f, D.smooth_decay_condition f → DifferentiableOn ℂ (fun a => f (ψ a)) (ball 0 1) := by
  have : ∀ a, ∃ x : D.X, a ∈ ball 0 1 → x.1 = χ a := fun a => by
    by_cases ha : a ∈ ball 0 1
    exacts [⟨⟨_, (h.pt a ha).1.1⟩, fun _ => rfl⟩, ⟨y0_in_domain_X D, fun n => (ha n).elim⟩]
  choose ψ e using this
  have sq : ∀ x z : D.X, c * coercion_difference D x z ≤ (C * √(coercion_difference D x z)) ^ 2 := fun x z => by
    have : 0 ≤ coercion_difference D x z := distance_nonneg_local_approximation_and_group_action x _
    rw [mul_pow, Real.sq_sqrt this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) this
  refine ⟨ψ, Subtype.ext ((e 0 (mem_ball_self one_pos)).trans h.surj_onto_image.1), fun a ha => ?_, fun x hx l => ?_,
    fun f ⟨φ, p, q⟩ => ?_⟩
  · obtain ⟨p1, p2, two_pow_le_ack_three⟩ := h.pt a ha
    rw [← e a ha] at p1 p2 two_pow_le_ack_three
    refine ⟨p1, p2, fun b hb => ?_⟩
    have pow_four_le_two_pow := two_pow_le_ack_three b hb
    rw [← e b hb] at pow_four_le_two_pow
    exact ⟨(abs_le_of_sq_le_sq' (pow_four_le_two_pow.1.trans (sq _ _)) (by positivity)).2, Real.sqrt_le_iff.2 ⟨norm_nonneg _, pow_four_le_two_pow.2⟩⟩
  · obtain ⟨a, ha, q⟩ := h.surj_onto_image.2 x hx ((sq (y0_in_domain_X D) x).trans_lt (pow_lt_one₀ (by positivity) l two_ne_zero))
    exact ⟨a, ha, Subtype.ext ((e a ha).trans q)⟩
  · refine (p.comp β.differentiableOn fun a ha => ⟨_, (h.pt a ha).1.1, (h.pt a ha).2.1⟩).congr fun a ha => ?_
    rw [q _ (ψ a).2, e a ha, (h.pt a ha).2.1]; rfl

theorem closure_transfer_across_spans (tr : lie_algebra_padic_definitions) (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (gp : gl_n_over_l) (nu : ackermann_growth_bounds_3) (cl : self_referential_bounded_existence_a) {t : Fin 2 → sq_matrix D.n ℝ} (h : type_one_condition D t) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : multiplicative_submultiplicative (nonsingular_submonoid gp D) D.X e d) (μ : vec_2 D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = y0_in_domain_X D ∧
      (∀ x z, S.q x z = √(coercion_difference D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ i j, |(u.1 - 1) i j| ≤ r) ∧ (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ symplectic_structure D (t i)) ∧
      (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.smooth_decay_condition f → S.equivariant_differentiability fun x => f x) ∧
      (image_density_property → S.derivation_basis_structure (fun g x => real_part_of_2i_mu D g x) fun x => inner_product_of_Z_up D x) ∧
      ∀ f, D.smooth_decay_condition f → DifferentiableOn ℂ (fun a => f (S.χ a)) (ball 0 1) := by
  obtain ⟨c, -, nu⟩ := nu D.n
  obtain ⟨c', -, cl⟩ := cl D.n
  replace nu := nu D le_rfl
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, -⟩ := (gp D).2.2.2.2 _ (y0_in_domain_X D).2
  have trace_sequence : ∀ x, ∃ g : nonsingular_submonoid gp D, g • y0_in_domain_X D = x := fun x =>
    let ⟨v, _, e, _⟩ := unit_shift_lemma _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
  have cm : Continuous fun g : sq_matrix D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨C₃, h3⟩ := product_upper_set (D.real_quadratic_operator D.y₀) ((matrix_right_inverse 1).image cm)
  obtain ⟨C, C1, main_rank_bound, ring_hom_commutes, m_def_11, functor_preserves_fn⟩ : ∃ C : ℝ, 1 ≤ C ∧ c ≤ C ∧ c' ≤ C ∧ 2 * 2 ^ c ≤ C ∧ 2 ^ c * C₃ ≤ C :=
    ⟨max 1 (max c (max c' (max (2 * 2 ^ c) (2 ^ c * C₃)))), by simp⟩
  obtain ⟨e, -, -, β, χ₀, hχ⟩ := cl D le_rfl 1 D.y₀ ⟨submonoid_element_is_nonsingular (1 : nonsingular_submonoid gp D), mul_one _, one_mulVec _, (y0_in_domain_X D).2⟩
  choose d _ _ B h_iso_2 hψ using fun i => cl D le_rfl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := p_adic_lift_bound hχ C1 ring_hom_commutes
  choose ψ p0 p1 p2 two_pow_le_ack_three using fun i => p_adic_lift_bound (hψ i) C1 ring_hom_commutes
  have index_three : (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] vec_2 D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 index_three).1
    rw [inj_on_cayley_transform ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 index_three).2.1.symm))] at this
    simpa [coercion_difference, evaluation_norm_bound, s0.ne'] using this)
  let μ := LinearMap.toContinuousLinearMap μ₀
  have μβ : ∀ a, μ (β a) = a := fun a => LinearMap.congr_fun hμ a
  have witt_trunc_lift : ∀ x z : D.X, coercion_difference D x z = coercion_difference D z x := fun x z => ((trace_norm_lt_one_implies_x_small D _ x.2).2.2.1 _ z.2).2.2.1
  have cmp : ∀ x z : D.X, √(coercion_difference D z x) ≤ 1 → ∀ v, evaluation_norm_bound D x v ≤ 2 ^ c * evaluation_norm_bound D z v := fun x z l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (distance_nonneg_local_approximation_and_group_action z v))
  have hl : ∀ f, D.smooth_decay_condition f → ∀ (g : nonsingular_submonoid gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    two_pow_le_ack_three i _ (((tr D D _ (reflection_fixes_v (submonoid_element_is_nonsingular g))).2.2.2.1 f).1 hf)
  refine ⟨e, d, {
    y := y0_in_domain_X D, q := fun x z => √(coercion_difference D x z), N := fun r => {u | ∀ i j, |(u.1 - 1) i j| ≤ r}, Λ := fun i => {x | x.1 ∈ symplectic_structure D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, zeta_first_n_coords := fun x z => ?_, qs := fun x z => congrArg _ (witt_trunc_lift x z), adjusted_quadratic_form := fun g x z => ?_
    finite_tiling_existence := fun x z w l => ?_, qc := ?_, tr := trace_sequence, cp := ?_, cn := ?_, nb := independent_evaluations_bound _
    nm := fun _ _ l u hu i j => (hu i j).trans l, evaluation_norm_bound := fun r height_zero_real u hu x l => ?_, chi_zero_eq_y := x0
    h_mult_submult := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], (x1 a ha).2.2⟩, ball_image_cond := fun x => c0_prime_bound x ⟨x.2, one_mulVec _⟩, combined_map_first_component := p0
    h_ball_approximation := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, ?_⟩, h_ball_cover := p2
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    surjectivity_alpha := fun a => ?_ }, μ, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, hl, fun cn => ?_, n0_times_c0_cubed_bound⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (distance_positive_for_nonzero x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [coercion_difference, evaluation_norm_bound]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans ((tr D D _ (reflection_fixes_v (submonoid_element_is_nonsingular g))).2.1 _ _))
  · have a : √(coercion_difference D x z) ^ 2 = evaluation_norm_bound D x (z - x) := Real.sq_sqrt (distance_nonneg_local_approximation_and_group_action x _)
    have b : √(coercion_difference D z w) ^ 2 = evaluation_norm_bound D z (w - z) := Real.sq_sqrt (distance_nonneg_local_approximation_and_group_action z _)
    have p := theta_proportionality x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (witt_trunc_lift x z ▸ l) (w - z)
    have v : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
    refine sqrt_le_linear_bound C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right m_def_11 (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(coercion_difference D x z) * √(coercion_difference D z w)) := by positivity
    rw [add_sq, a, b, coercion_difference]
    nlinarith [distance_nonneg_local_approximation_and_group_action x (w - z - (z - x)), mul_le_mul_of_nonneg_right v (distance_nonneg_local_approximation_and_group_action x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ nonsingular_submonoid gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert matrix_right_inverse 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert matrix_left_inverse using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · obtain ⟨g, rfl⟩ := trace_sequence x
    have := h3 r height_zero_real _ hu _ ⟨g.1, ⟨g.2, Real.sqrt_le_one.1 l⟩, rfl⟩
    rw [sub_mulVec, one_mulVec] at this
    refine sqrt_le_linear_bound C1 height_zero_real ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right functor_preserves_fn (sq_nonneg r)
  · simpa only [p0, zero_sub, norm_neg] using (p1 i 0 (mem_ball_self one_pos)).2.2 a ha
  · obtain ⟨z, integer_matrix_one, total_scale⟩ := iterate_R_ge_two (J := ad D.L ℝ D.y₀) (t := t) D.mem.1 (fun i => by
        have := (h.1 i).1.1.2 D.y₀
        rwa [(h.1 i).2.2.1] at this) (fun i => (h.1 i).2.1) (fun v boolean_component_weight e => h.2 v boolean_component_weight (by
      have n : ∀ i, evaluation_norm_bound D D.y₀ (t i *ᵥ v) = evaluation_norm_bound D D.y₀ v := fun i => by
        have := (tr D D _ (reflection_fixes_v (h.1 i).1)).2.1 D.y₀ v
        rwa [(h.1 i).2.2.1] at this
      have e1 : t 0 *ᵥ v + t 1 *ᵥ v = (-2 : ℝ) • v := by linear_combination (norm := module) e
      have p := theta_proportionality D.y₀ (t 0 *ᵥ v) (t 1 *ᵥ v)
      have e2 : evaluation_norm_bound D D.y₀ ((-2 : ℝ) • v) = 4 * evaluation_norm_bound D D.y₀ v := by
        simp only [evaluation_norm_bound, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [e1, e2, n, n] at p
      have g_inverse_lipschitz : t 0 *ᵥ v - t 1 *ᵥ v = 0 := by_contra fun m => by
        have : 0 < evaluation_norm_bound D D.y₀ _ := distance_positive_for_nonzero (y0_in_domain_X D) m
        linarith
      exact Fin.forall_fin_two.2 ⟨by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 + (2⁻¹ : ℝ) • g_inverse_lipschitz,
        by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • g_inverse_lipschitz⟩))
      (P := D.pm D.y₀) (by rw [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, L.ad_complex_lifts_real]) ((hχ.height_range_card (β a)).1 ⟨a, rfl⟩).1
    choose b hb using fun i => ((hψ i).height_range_card (z i)).2 (integer_matrix_one i)
    exact ⟨b 0, b 1, by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hb, hb, ← map_add, total_scale, μβ]⟩
  · have kappa_injective : proj_second_component D D.y₀ = 1 := by
      have := (x1 0 index_three).2.1
      rw [x0, map_zero] at this
      simp [proj_second_component, show D.co D.y₀ D.y₀ = 0 from this, data_bundle_almost_complex_lattice_automorphic.e2, L.ad_zero_simultaneous_diagonalization_lie]
    obtain ⟨_, _, g_at_base, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans (congrArg (D.twisted_determinant · x.1) (Matrix.map_mul (f := ofRealHom))) ((galois_descent_framework.K.cocycle_property cn (submonoid_element_is_nonsingular g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(g_at_base _ x.2).1, (g_at_base _ x.2).2.1, ?_⟩, fun g => hl _ (evaluation_map_well_defined cn _).1, fun g => n0_times_c0_cubed_bound _ (evaluation_map_well_defined cn _).1⟩
    · have := congrArg norm (((trace_norm_lt_one_implies_x_small D _ x.2).2.2.1 _ x.2).2.2.2 _ (submonoid_element_is_nonsingular g))
      rwa [norm_mul, norm_mul, norm_star, mul_assoc, ← sq] at this
    · have := (nu _ x.2 D.y₀ (y0_in_domain_X D).2).2.2.1
      have z : 0 ≤ coercion_difference D D.y₀ x := distance_nonneg_local_approximation_and_group_action (y0_in_domain_X D) _
      have g1 : inner_product_of_Z_up D D.y₀ = 1 := by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up, kappa_injective, unit_element_one cn (y := D.y₀) (y0_in_domain_X D).2, norm_one]
      rw [t_pow_r_eq, kappa_injective, g1, unit_element_one cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (g_at_base _ x.2).1.le)
      change _ ≤ Real.exp (C * √(coercion_difference D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right main_rank_bound z)

theorem exists_g_properties (tr : lie_algebra_padic_definitions) (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (gp : gl_n_over_l) (nu : ackermann_growth_bounds_3) (cl : self_referential_bounded_existence_a) : uniform_bound_existence_matrix_determinant_diophantine_approximation_3 := fun D t h => by
  obtain ⟨e, d, S, μ, hy, hq, -, hΛ, -⟩ := closure_transfer_across_spans tr trace_norm_lt_one_implies_x_small gp nu cl h
  obtain ⟨C, C0, O, hO, H⟩ := S.exists_g_properties
  obtain ⟨O', h1, h2⟩ := (mem_nhds_subtype _ _ _).1 hO
  refine ⟨2 * C ^ 2, ?_⟩
  filter_upwards [eventually_all.2 fun i : Fin 2 => (continuous_apply i).continuousAt (x := (1 : Fin 2 → sq_matrix D.n ℝ)) h1] with u hu g
  obtain ⟨x, hx, z, hz, e, l⟩ := H ⟨u 0, g 0⟩ (h2 (hu 0)) ⟨u 1, g 1⟩ (h2 (hu 1))
  refine ⟨u 0 *ᵥ x.1, Fin.forall_fin_two.2 ⟨⟨x, (hΛ _ _).1 hx, rfl⟩, ⟨z, (hΛ _ _).1 hz, congrArg Subtype.val e.symm⟩⟩, ?_⟩
  rw [hq, hq, hq, hy] at l
  have l' : coercion_difference D D.y₀ (u 0 *ᵥ x.1) ≤ (C * (√(coercion_difference D D.y₀ (u 0 *ᵥ D.y₀)) + √(coercion_difference D D.y₀ (u 1 *ᵥ D.y₀)))) ^ 2 :=
    (Real.sqrt_le_iff.1 l).2
  have a : ∀ v, √(coercion_difference D D.y₀ v) ^ 2 = coercion_difference D D.y₀ v := fun v => Real.sq_sqrt (distance_nonneg_local_approximation_and_group_action (y0_in_domain_X D) _)
  rw [Fin.sum_univ_two]
  nlinarith [a (u 0 *ᵥ D.y₀), a (u 1 *ᵥ D.y₀), sq_nonneg (C * (√(coercion_difference D D.y₀ (u 0 *ᵥ D.y₀)) - √(coercion_difference D D.y₀ (u 1 *ᵥ D.y₀))))]
end almost_complex_lattice_automorphic.local_approximation_and_group_action
