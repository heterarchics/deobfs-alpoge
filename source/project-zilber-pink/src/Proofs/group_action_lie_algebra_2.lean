import Proofs.orbit_separation_action

set_option autoImplicit false
namespace automorphic_forms.Top
open Matrix automorphic_forms.sl2_triple_structure_analytic_structural_axioms Set
open matrix_quadratic_form_bounds hiding ring_like_structure_on_relation is_irreducible_component_irreducible_component_dimension_3 irreducible_chain_indices dim codimension_irreducible_component_dimension_3 is_maximal_irreducible_in finite_witness_set finite_cover_exists_irreducible_component_dimension_3 eval_family_on_support schneider_transcendence_height modular_form_structure smooth_decay_condition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → triplet_structure g → triplet_structure g} {j : G → triplet_structure g → ℂ} {w : ℕ}

open automorphic_forms.prop_canonical_bound

theorem int_to_rat_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B := by
  simpa [omega_is_good] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem group_action_identity_group_action_lie_algebra_3 (hL2 : symplectic_action_axiom) (τ : triplet_structure g) : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  rw [(hL2 g).1, show omega_is_good ((1 : multiplicative_submultiplicative g) : matrix_over g ℤ) = 1 by simp [omega_is_good]]
  exact ((hL2 g).2.2.1 τ).1

theorem group_action_preserves_subset (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
  obtain ⟨hq, exists_integer_valued_element_sharing_kernel, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).1

theorem group_action_mul_compat_group_action_lie_algebra (hL2 : symplectic_action_axiom) (δ γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (δ * γ).1 τ = multiplicative_action_instance δ.1 (multiplicative_action_instance γ.1 τ) := by
  obtain ⟨hq, exists_integer_valued_element_sharing_kernel, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, int_to_rat_mul]
  exact ((hα _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).2.2 _ (exists_integer_valued_element_sharing_kernel δ).1

theorem group_action_neg_invariant_group_action_lie_algebra (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (-γ.1) τ = multiplicative_action_instance γ.1 τ := by
  obtain ⟨hq, exists_integer_valued_element_sharing_kernel, h1, hα⟩ := hL2 g
  have hm : (-1 : matrix_over g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : omega_is_good (-γ.1) = -1 * omega_is_good γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem den_neg_antisymmetric (γ : matrix_over g ℤ) (τ : triplet_structure g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

theorem action_inv_right (choice_q_H_pi_bound : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : multiplicative_action_instance (γ⁻¹).1 (multiplicative_action_instance γ.1 τ) = τ := by
  rw [← group_action_mul_compat_group_action_lie_algebra choice_q_H_pi_bound _ _ h, inv_mul_cancel, group_action_identity_group_action_lie_algebra_3 choice_q_H_pi_bound]

structure symplectic_structure : Prop where
  l1 : inverse_sq_list
  choice_q_H_pi_bound : symplectic_action_axiom
  choice_cp_log_q_bound : analytic_coordinate_subalgebra
  lie_algebra_decomp : axiom_dimension_formula
  action_preserves_subspace_and_rank : axiom_equivariance
  a2 : differential_order
  derive_transcendence_axioms_from_chain : axiom_compact_finiteness
  alg : primality_on_support
  t0 : spec_condition_b
  n1 : F.height_bound_implications
  shift_two : F.range_el_three_inr
  q : F.group_action_dimension_transfer_irreducible_component_dimension_3
  zp : ∀ g, chain_threshold_structure fun M => ∃ 𝒯, filtration_pair g M 𝒯 ∧ F.filter_structure_irreducible_component_dimension_3 (symm_implies g) (unrestricted_homogeneous_eval_set M) ∧
    F.least_witness_exists (symm_implies g) (unrestricted_homogeneous_eval_set M) (matrix_quadratic_form_bounds.schneider_transcendence_height (lift_matrix_invariance g M)) ∧ matrix_quadratic_form_bounds.finite_witness_set (unrestricted_homogeneous_eval_set M) (lift_matrix_invariance g M)

theorem existence_of_G0_under_T (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (del : galois_coercion_approximation) (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) :
    chain_threshold_structure fun M => ∀ 𝒯, filtration_pair g M 𝒯 → ∃ G₀, good_tuple_structure_polynomial_representation_and_determinant_solvers 𝔥 a j w G₀ M 𝒯 := by
  obtain ⟨τ₀, h₀⟩ := d.ne
  obtain ⟨M₀, m0, hd⟩ := del g 𝔥 τ₀ (good_filter l1 d h₀)
  obtain ⟨G₀, N, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := d.arith
  refine ⟨M₀ * N, Nat.mul_pos m0 degree_triple, fun M _ hM 𝒯 l => ⟨G₀, d, l, n1, shift_two, square_cubic_bound, fun δ hδ τ h h' => ?_⟩⟩
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := l
  obtain ⟨t, t1, t2⟩ : ∃ t : multiplicative_submultiplicative g, approx_mod_integer (2 * M) t.1 1 ∧ ∀ σ ∈ symm_implies g, multiplicative_action_instance t.1 σ = multiplicative_action_instance δ.1 σ ∧
      (den t.1 σ).det ^ 2 = (den δ.1 σ).det ^ 2 := by
    rcases hB.gamma_component_divisibility δ hδ with u | u
    · exact ⟨δ, u, fun _ _ => ⟨rfl, rfl⟩⟩
    refine ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun p q => ?_, fun σ v => ⟨group_action_neg_invariant_group_action_lie_algebra choice_q_H_pi_bound δ v, ?_⟩⟩
    · have e : (-δ.1 - 1) p q = -((δ.1 - -1) p q) := by
        simp only [Matrix.sub_apply, Matrix.neg_apply]
        ring
      exact e.symm ▸ dvd_neg.2 (u p q)
    · show (den (-δ.1) σ).det ^ 2 = _
      rw [den_neg_antisymmetric, det_neg, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have dvd_map : ∀ n : ℕ, n ∣ M₀ * N → approx_mod_integer n t.1 1 := fun n u p q =>
    (Int.natCast_dvd_natCast.2 ((u.trans hM).mul_left 2)).trans (t1 p q)
  obtain ⟨γ, u, v⟩ := triple_product_cubic_bound t (dvd_map N (dvd_mul_left _ _)) (hd t (dvd_map M₀ (dvd_mul_right _ _)) τ h ((t2 τ h.1).1.symm ▸ h'))
  exact ⟨γ, u, fun σ x => ⟨(v σ x).1.trans (t2 σ x.1).1, by
    rw [(v σ x).2, ← pow_mul, mul_comm w, pow_mul, (t2 σ x.1).2, ← pow_mul]⟩⟩

theorem orbit_finiteness_top (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) {Λ : Subgroup G} (proper_subgroup_existence : Λ.FiniteIndex) {W : Set (triplet_structure g)} (h : W ⊆ h_omega_set 𝔥)
    (hW : ∀ s ∈ Λ, ∀ τ ∈ W, a s τ ∈ W) (Γ : Subgroup G) : {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite := by
  refine (finite_range fun q : G ⧸ Λ => a q.out '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  refine ⟨(γ : G ⧸ Λ), ?_⟩
  simp only [hs]
  exact Subset.antisymm (fun _ ⟨τ, u, e⟩ => ⟨_, hW s s.2 τ u, (map_mul_distrib d γ s (h u)).symm.trans e⟩) fun _ ⟨τ, u, e⟩ =>
    ⟨_, hW _ (Λ.inv_mem s.2) τ u, (map_mul_distrib d _ _ (h u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩

theorem orbit_closure_idempotent_orbit_closure_filter (d : theta_structure_torus_fourier_theta_series 𝔥 a j w) (Γ : Subgroup G) {W : Set (triplet_structure g)} (h : W ⊆ h_omega_set 𝔥) :
    theta_image_set a ⊤ (theta_image_set a Γ W) = theta_image_set a ⊤ W :=
  Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, τ, u, e⟩, e'⟩ => ⟨γ * δ, trivial, τ, u, by rw [map_mul_distrib d _ _ (h u), ← e, e']⟩)
    fun _ ⟨γ, _, τ, u, e⟩ => ⟨γ, trivial, τ, ⟨1, Γ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩

theorem monotonicity_in_bound {𝔨 h_finite_sub : Lie g} (h : 𝔨 ≤ h_finite_sub) : h_omega_set 𝔨 ⊆ h_omega_set h_finite_sub := fun _ ⟨u, Y, v, x⟩ =>
  ⟨u, Y, Submodule.span_mono (image_mono h) v, x⟩

theorem main_theorem_27 (o : symplectic_structure) : goal_g := by
  intro del symplectic_period_domain_finite_index_correspondence p_adic_norm_formula cl dom res g 𝔥 G _ a j w d τ hτ Y hY
  have choice_q_H_pi_bound := o.choice_q_H_pi_bound
  obtain ⟨M, m0, hM⟩ := (o.zp g).tower_le_prod (existence_of_G0_under_T o.l1 choice_q_H_pi_bound del d)
  obtain ⟨⟨𝒯, l, hN, hS, hO⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨-, top_divides_y0, -, -, mv, inv, -⟩ := o.a2 g M 𝒯 l
  obtain ⟨fiber_norm_scaling, def_adjoint_commutator, -⟩ := (o.lie_algebra_decomp g τ).2.1 𝔥 (good_filter o.l1 d hτ)
  obtain ⟨Λ, proper_subgroup_existence, hΛ, -⟩ := symplectic_period_domain_finite_index_correspondence g 𝔥 G a j w G₀ M 𝒯 st
  replace cl := cl g 𝔥 G a j w G₀ M 𝒯 st
  have alg := (o.alg g M 𝒯 l).1
  have group_span_via_action : ∀ E : Set (triplet_structure g), E ⊆ jet_universe_contains_special_set (lift_matrix_invariance g M) E := fun E x u => ⟨1, one_mem _, x, u, (group_action_identity_group_action_lie_algebra_3 choice_q_H_pi_bound x).symm⟩
  have om : ∀ E ⊆ h_omega_set 𝔥, jet_universe_contains_special_set (lift_matrix_invariance g M) E ⊆ jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔥) := fun E h _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, h v, e⟩
  have valuation_scalar_bound : jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔥) ⊆ symm_implies g := fun _ ⟨s, _, x, v, e⟩ => e ▸ group_action_preserves_subset choice_q_H_pi_bound s v.1
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, etale_lifting_2⟩ := res _ (symm_implies g) (jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔥)) (h_omega_set 𝔥) (unrestricted_homogeneous_eval_set M) _ hN hS
    ⟨𝔥, d.ne, rfl⟩ (group_span_via_action _) fun Z Z' z z' u v x hx => by
      obtain ⟨s, s1, y, one_le_y_x, rfl⟩ := u hx
      exact (inv Z' z').subset ⟨s, s1, y, v ⟨(inv Z z).subset ⟨s⁻¹, inv_mem s1, _, hx, (action_inv_right choice_q_H_pi_bound s one_le_y_x.1).symm⟩, one_le_y_x⟩, rfl⟩
  have ci : ∀ W, ring_like_structure_on_relation (h_omega_set 𝔥) (unrestricted_homogeneous_eval_set M) W ↔ ∃ Z, matrix_quadratic_form_bounds.ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) Z ∧ W = Z ∩ h_omega_set 𝔥 := fun W =>
    ⟨fun ⟨T, t, e⟩ => ⟨_, ⟨T, t, rfl⟩, e.trans (Set.ext fun x => ⟨fun u => ⟨⟨u.1.1, u.2⟩, u.1⟩, fun u => ⟨u.2, u.1.2⟩⟩)⟩,
      fun ⟨Z, ⟨T, t, e⟩, e'⟩ => ⟨T, t, e'.trans (Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩,
        fun u => ⟨e.superset ⟨u.1.1, u.2⟩, u.1⟩⟩)⟩⟩
  have g_S_bound : ∀ γ δ, structure_lt_m 𝔥 a j w γ δ → ∀ Z ⊆ symm_implies g, a γ '' (Z ∩ h_omega_set 𝔥) = multiplicative_action_instance δ.1 '' Z ∩ h_omega_set 𝔥 := fun γ δ r Z z =>
    Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨⟨x, u.1, (r x u.2).1.symm.trans e⟩, e ▸ action_closes_on_set d γ u.2⟩) fun y ⟨⟨x, u, e⟩, v⟩ => by
      have m := action_closes_on_set d γ⁻¹ v
      have e' : a γ⁻¹ y = x := by
        rw [← action_inv_right choice_q_H_pi_bound δ m.1, ← (r _ m).1, action_inverse_right_group_action_orbit_separation d γ v, ← e, action_inv_right choice_q_H_pi_bound δ (z u)]
      exact ⟨_, ⟨e'.symm ▸ u, m⟩, action_inverse_right_group_action_orbit_separation d γ v⟩
  have key : ∀ E ⊆ h_omega_set 𝔥, theta_image_set a G₀ (jet_universe_contains_special_set (lift_matrix_invariance g M) E ∩ h_omega_set 𝔥) = theta_image_set a G₀ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, u, _, ⟨⟨s, s1, x, v, e⟩, m⟩, e'⟩ => by
      obtain ⟨γ', one_le_y_x, y2⟩ := st.sep s s1 x (h v) (e ▸ m)
      exact ⟨γ * γ', mul_mem u one_le_y_x, x, v, by rw [map_mul_distrib d _ _ (h v), (y2 x (h v)).1, ← e, e']⟩)
      fun _ ⟨γ, u, x, v, e⟩ => ⟨γ, u, x, ⟨group_span_via_action E v, h v⟩, e⟩
  have ac := fun (Γ : Subgroup G) x hx => And.intro (d.mul x hx).1 fun γ (_ : γ ∈ Γ) =>
    And.intro (action_closes_on_set d γ hx) fun δ (_ : δ ∈ Γ) => map_mul_distrib d δ γ hx
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := o.q _ G a G₀ (h_omega_set 𝔥) (unrestricted_homogeneous_eval_set M) (eval_family_on_support 𝔥 a j w G₀) _ (schneider_transcendence_height 𝔥 a G₀) r1 (ac _)
    (fun W h => by
      obtain ⟨Z, z, rfl⟩ := (ci W).1 h
      refine ⟨orbit_finiteness_top d proper_subgroup_existence inter_subset_right (fun s u x v => ⟨?_, action_closes_on_set d s v.2⟩) _, fun γ u => ?_⟩
      · obtain ⟨δ, one_le_y_x, y2⟩ := hΛ s u
        exact (inv Z z).subset ⟨δ, one_le_y_x, x, v.1, y2 x v.2⟩
      · obtain ⟨δ, r⟩ := st.rep γ u
        exact (ci _).2 ⟨_, mv δ Z z, g_S_bound γ δ r Z (separation_property_iff.1 z).1⟩)
    (cl G₀ le_rfl) (by
      rintro _ ⟨T, t1, t2, rfl⟩ γ u
      obtain ⟨δ, r⟩ := st.rep γ u
      refine ⟨_, (o.t0 g M 𝒯 l).2.1 T t1 δ, ?_, g_S_bound γ δ r T (t2.trans valuation_scalar_bound)⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, s1, y, one_le_y_x, rfl⟩ := t2 hx
      exact ⟨_, top_divides_y0.conj_mem s s1 δ, _, action_closes_on_set d γ one_le_y_x, by
        rw [(r y one_le_y_x).1, ← group_action_mul_compat_group_action_lie_algebra choice_q_H_pi_bound _ _ one_le_y_x.1, ← group_action_mul_compat_group_action_lie_algebra choice_q_H_pi_bound _ _ one_le_y_x.1, inv_mul_cancel_right]⟩)
    (fun S' => ⟨fun ⟨𝔨, matrix_right_inverse, matrix_left_inverse, e⟩ => ⟨_, ⟨jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔨), ⟨𝔨, matrix_left_inverse, rfl⟩, om _ (monotonicity_in_bound matrix_right_inverse), rfl⟩,
      e.trans (key _ (monotonicity_in_bound matrix_right_inverse)).symm⟩, by
      rintro ⟨_, ⟨T, t1, t2, rfl⟩, rfl⟩
      obtain ⟨𝔨, x, matrix_right_inverse, rfl⟩ := ((o.t0 g M 𝒯 l).1 T).1 t1
      obtain ⟨s, s1, s2⟩ := ((o.derive_transcendence_axioms_from_chain g 𝔥 τ fiber_norm_scaling).2 (lift_matrix_invariance g M)).2 𝔨 x ((o.lie_algebra_decomp g x).2.1 𝔨 matrix_right_inverse).1 (def_adjoint_commutator ▸ (group_span_via_action _).trans t2)
      obtain ⟨c1, -, c2⟩ := o.action_preserves_subspace_and_rank g _ ((choice_q_H_pi_bound g).2.1 s⁻¹).1
      obtain ⟨h_finite_sub, c⟩ := c1 𝔨
      obtain ⟨-, -, bound_iterated, k_leq_R_bound, -⟩ := (c2 𝔨 h_finite_sub c).2.2 x matrix_right_inverse.1
      obtain ⟨-, card_le_two_pow_T, -, block_matrix_assembly, -⟩ := (o.lie_algebra_decomp g _).2.1 h_finite_sub (bound_iterated matrix_right_inverse)
      rw [← card_le_two_pow_T, ← funext ((choice_q_H_pi_bound g).1 (s⁻¹).1)] at k_leq_R_bound
      rw [← def_adjoint_commutator] at s2
      have le_two_pow_T : h_omega_set h_finite_sub ⊆ h_omega_set 𝔥 := fun y u => by
        obtain ⟨z, integer_matrix_one, rfl⟩ := k_leq_R_bound.superset u
        obtain ⟨z', total_scale, rfl⟩ := s2 integer_matrix_one
        rwa [action_inv_right choice_q_H_pi_bound s total_scale.1]
      have poly_struct_invariance : h_omega_set (h_finite_sub ⊓ 𝔥) = h_omega_set h_finite_sub := (monotonicity_in_bound inf_le_left).antisymm fun y u => by
        obtain ⟨m1, double_poly_map⟩ := (o.choice_cp_log_q_bound g).2.2.2.2 y u.1
        exact monotonicity_in_bound (le_inf (double_poly_map _ ((block_matrix_assembly y).1 u).2.2) (double_poly_map _ (good_filter o.l1 d (le_two_pow_T u)).2.2))
          ((((o.lie_algebra_decomp g y).2.1 _ m1).2.2.2.1 y).2 m1)
      have p_adic_quotient_comp : jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set 𝔨 x) = jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set h_finite_sub) := Subset.antisymm
        (fun _ ⟨t, t1, y, one_le_y_x, e⟩ => ⟨t * s, mul_mem t1 s1, _, k_leq_R_bound.subset ⟨y, one_le_y_x, rfl⟩, by
          rw [← group_action_mul_compat_group_action_lie_algebra choice_q_H_pi_bound _ _ one_le_y_x.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, one_le_y_x, e⟩ => by
          obtain ⟨z, integer_matrix_one, rfl⟩ := k_leq_R_bound.superset one_le_y_x
          exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, integer_matrix_one, e.trans (group_action_mul_compat_group_action_lie_algebra choice_q_H_pi_bound _ _ integer_matrix_one.1).symm⟩
      exact ⟨h_finite_sub ⊓ 𝔥, inf_le_right, poly_struct_invariance.symm ▸ ⟨_, (block_matrix_assembly _).2 (bound_iterated matrix_right_inverse)⟩, by rw [poly_struct_invariance, p_adic_quotient_comp]; exact key _ le_two_pow_T⟩⟩) fin24_to_fin4_integer_table
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := o.q _ G a ⊤ (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w G₀) (eval_family_on_support 𝔥 a j w ⊤) _ (schneider_transcendence_height 𝔥 a ⊤) p1 (ac _)
    (fun W h => by
      obtain ⟨h1, h2⟩ := separation_property_iff.1 h
      refine ⟨orbit_finiteness_top d st.fin h1 ((orbit_stabilizer_invariance_iff d h1).1 ((cl G₀ le_rfl W).1 h).2) _, fun γ _ => separation_property_iff.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ action_closes_on_set d γ (h1 u), fun x u n => ?_⟩⟩
      obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := h2 _ (action_closes_on_set d γ⁻¹ u) fun v => n ⟨_, v, action_inverse_right_group_action_orbit_separation d γ u⟩
      obtain ⟨f', v1, v2⟩ := (p_adic_norm_formula g 𝔥 G a j w d G₀ f f1).1 st.top_divides_y0 γ⁻¹
      refine ⟨f', v1, mt (v2 x u).1 f2, ?_⟩
      rintro _ ⟨y, one_le_y_x, rfl⟩
      rw [v2 _ (action_closes_on_set d γ (h1 one_le_y_x)), inverse_preserves_normality d γ (h1 one_le_y_x)]
      exact l_fixes_vector_c y one_le_y_x)
    (fun W => (cl ⊤ le_top W).trans (and_congr_left fun e => ⟨fun h => (cl G₀ le_rfl W).2 ⟨h,
      (orbit_stabilizer_invariance_iff d (separation_property_iff.1 h).1).2 fun γ _ => (orbit_stabilizer_invariance_iff d (separation_property_iff.1 h).1).1 e γ trivial⟩,
        fun h => ((cl G₀ le_rfl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, matrix_right_inverse, matrix_left_inverse, rfl⟩ γ -
      obtain ⟨h_finite_sub, bound_iterated, k_leq_R_bound⟩ := dom g 𝔥 G a j w d γ 𝔨 matrix_right_inverse
      refine ⟨h_finite_sub, bound_iterated, k_leq_R_bound ▸ matrix_left_inverse.image _, ?_⟩
      rw [← k_leq_R_bound]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
        exact ⟨_, st.top_divides_y0.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by
          rw [← map_mul_distrib d _ _ (monotonicity_in_bound matrix_right_inverse u), ← map_mul_distrib d _ _ (monotonicity_in_bound matrix_right_inverse u), inv_mul_cancel_right]⟩
      · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, st.top_divides_y0.conj_mem' s s1 γ, x, u, rfl⟩, by
          rw [← map_mul_distrib d _ _ (monotonicity_in_bound matrix_right_inverse u), ← map_mul_distrib d _ _ (monotonicity_in_bound matrix_right_inverse u), ← mul_assoc, mul_inv_cancel_left]⟩)
    (fun S' => ⟨fun ⟨𝔨, matrix_right_inverse, matrix_left_inverse, e⟩ => ⟨_, ⟨𝔨, matrix_right_inverse, matrix_left_inverse, rfl⟩, e.trans (orbit_closure_idempotent_orbit_closure_filter d G₀ (monotonicity_in_bound matrix_right_inverse)).symm⟩, by
      rintro ⟨_, ⟨𝔨, matrix_right_inverse, matrix_left_inverse, rfl⟩, rfl⟩
      exact ⟨𝔨, matrix_right_inverse, matrix_left_inverse, orbit_closure_idempotent_orbit_closure_filter d G₀ (monotonicity_in_bound matrix_right_inverse)⟩⟩) pow_four_le_two_pow
  have hu : ∀ W, relation_image_theta_series_lie_algebra (fun p q => ∃ γ, q = a γ p) W = theta_image_set a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  have op := field_extension_rational_function_closure (ad_H_is_diagonalizable (etale_lifting_2 hO))
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((cl ⊤ le_top W).1 h).2, four_arg_typed_product.1, ?_, four_arg_typed_product.2⟩, op, o.shift_two _ _ _ _ q_bracket_bound four_arg_typed_product op⟩
  · obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (o.lie_algebra_decomp g x).2.2.2 hx.1
    have b := (alg ⊥ x bound_iterated).1
    have s := singleton_subset_iff.2 hx
    rw [k_leq_R_bound] at b
    rw [hu, ← orbit_closure_idempotent_orbit_closure_filter d G₀ s, ← key _ s]
    exact pm_identity _ (p2 _ (r2 _ b (om _ s)))
  · obtain ⟨bound_iterated, k_leq_R_bound⟩ := alg 𝔥 τ fiber_norm_scaling
    rw [← def_adjoint_commutator] at bound_iterated k_leq_R_bound
    have b := ((o.n1 _ _ _ hN).2.2.2.2 _ bound_iterated).1
    obtain rfl := (((o.l1 g).1 τ hτ.1).2.2.2.2 Y).1 hY
    rw [show F.dim (symm_implies g) (unrestricted_homogeneous_eval_set M) _ = _ from k_leq_R_bound] at b
    rw [show irreducible_chain_indices _ _ _ = _ from (ev_negation_identity.trans two_pow_le_ack_three).trans minimum_exponential_sum_implies_zero_derivative]
    exact b

end automorphic_forms.Top
