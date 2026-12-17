import Proofs.lie_slice_approximation
import Proofs.subfield_coeff_rescaling

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.group_action_lie_algebra
open matrix_quadratic_form_bounds Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem group_action_mul_compat_matrix_quadratic_form_bounds (hL2 : symplectic_action_axiom) (γ δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (γ * δ).1 τ = multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 τ) ∧ multiplicative_action_instance δ.1 τ ∈ symm_implies g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : omega_is_good (γ * δ).1 = omega_is_good γ.1 * omega_is_good δ.1 := by
    ext i j
    simp [omega_is_good, Matrix.mul_apply]
  obtain ⟨h_comp_witness, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact h_comp_witness⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

theorem group_action_identity_matrix_quadratic_form_bounds (hL2 : symplectic_action_axiom) (τ : triplet_structure g) : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  have house_one_le_one_house_function_and_theta_polynomials : omega_is_good (1 : multiplicative_submultiplicative g).1 = 1 := by
    ext i j
    simp [omega_is_good, Matrix.one_apply]
  rw [(hL2 g).1, house_one_le_one_house_function_and_theta_polynomials, ((hL2 g).2.2.1 τ).1]

theorem action_inverse_cancels_orbit_closure_filter (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ⁻¹.1 (multiplicative_action_instance γ.1 τ) = τ := by
  rw [← (group_action_mul_compat_matrix_quadratic_form_bounds hL2 _ _ hτ).1, inv_mul_cancel, group_action_identity_matrix_quadratic_form_bounds hL2]

theorem group_action_image_invariance (hL2 : symplectic_action_axiom) {M : ℕ} {V : Set (triplet_structure g)} (hV : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) V)
    (hinv : jet_universe_contains_special_set (lift_matrix_invariance g M) V = V) (γ h : multiplicative_submultiplicative g) (hh : h ∈ lift_matrix_invariance g M) :
    multiplicative_action_instance (γ * h).1 '' V = multiplicative_action_instance γ.1 '' V := by
  have hVs : V ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ lift_matrix_invariance g M, ∀ τ ∈ V, multiplicative_action_instance k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨multiplicative_action_instance h.1 τ, hmem h hh τ hτ, ((group_action_mul_compat_matrix_quadratic_form_bounds hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨multiplicative_action_instance h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (group_action_mul_compat_matrix_quadratic_form_bounds hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

theorem transport_lie_algebra_structure (hL2 : symplectic_action_axiom) (axiom_equivariance_3 : axiom_equivariance) (γ : multiplicative_submultiplicative g) {p : triplet_structure g} (hp : p ∈ symm_implies g)
    {𝔥 : Lie g} {N : ℕ} (hA : good_sequence_properties 𝔥 p) (h_half_dim : product_height 𝔥 p = sd p) (hD : valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N) :
    ∃ witness_lie : Lie g, good_sequence_properties witness_lie (multiplicative_action_instance γ.1 p) ∧ product_height witness_lie (multiplicative_action_instance γ.1 p) = sd (multiplicative_action_instance γ.1 p) ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (witness_lie : Set (matrix_over g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, existence_special_eigenvector, h_prod_bound⟩ := axiom_equivariance_3 g _ hα
  obtain ⟨witness_lie, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_prod_bound 𝔥 witness_lie h'
  obtain ⟨-, -, hadm, -, h_tau_last⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨witness_lie, hadm hA, by rw [h_tau_last, h_half_dim, (existence_special_eigenvector p hp).2.1], hden γ rfl N hD⟩

theorem sd_decreases_under_group_action (hL2 : symplectic_action_axiom) (axiom_equivariance_3 : axiom_equivariance) (γ : multiplicative_submultiplicative g) {p : triplet_structure g} (hp : p ∈ symm_implies g) :
    sd (multiplicative_action_instance γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((axiom_equivariance_3 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

theorem sd_equal_implies_lie_properties (galois_gl_finite_fiber_4 : galois_gl_finite_fiber) (lie_decomp : axiom_dimension_formula) (h_integrality_lie : integrality_implies_lie_condition_matrix_quadratic_form_bounds_2) {𝔥 : Lie g} {N : ℕ} {v : indexed_function g ℤ}
    {p q : triplet_structure g} (hA : good_sequence_properties 𝔥 p) (h_half_dim : product_height 𝔥 p = sd p) (boolean_component_weight : projection_structure_step_filtration_projection 𝔥 N v) (hq : q ∈ symm_implies g)
    (hk : good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : good_sequence_properties 𝔥 q ∧ product_height 𝔥 q = sd q := by
  obtain ⟨h_dom, hdom, hdn, hda, -⟩ := (lie_decomp g p).2.1 𝔥 hA
  have hnq : compatible_tau_lie 𝔥 q := (h_integrality_lie g 𝔥 N v p h_dom boolean_component_weight q hq).1 hk
  have h_q_in_omega_set : q ∈ h_omega_set 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 h_q_in_omega_set, ?_⟩
  rw [((galois_gl_finite_fiber_4 g 𝔥 p h_dom).2.1 q (hdom ▸ h_q_in_omega_set)).2.2, h_half_dim, hs]

theorem exists_pi_witness (lie_decomp : axiom_dimension_formula) (h_integrality_lie : integrality_implies_lie_condition_matrix_quadratic_form_bounds_2) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, hermite_reduction_conditions c τ → compatible_tau_lie 𝔩 τ →
      valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over g ℚ)) N → ∃ v : indexed_function g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : matrix_over g ℤ, omega_is_good (primrec_fst_of_tuple v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • omega_is_good A - omega_is_good (primrec_fst_of_tuple v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : triplet_structure g} (hτ : hermite_reduction_conditions c τ) {𝔥 : Lie g} {N : ℕ} (h_meet_step : N ≤ T)
    (hA : good_sequence_properties 𝔥 τ) (hD : valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N) :
    ∃ v : indexed_function g ℤ, projection_structure_step_filtration_projection 𝔥 N v ∧ good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have h_dom : compatible_tau_lie 𝔥 τ := ((lie_decomp g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, boolean_component_weight⟩ := hC 𝔥 τ N hτ h_dom hD
  have hp : projection_structure_step_filtration_projection 𝔥 N v := ⟨hD.1, boolean_component_weight⟩
  refine ⟨v, hp, (h_integrality_lie g 𝔥 N v τ h_dom hp τ hA.1).2 h_dom, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast h_meet_step
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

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

theorem orbit_closure_under_level (hL2 : symplectic_action_axiom) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} (hl : filtration_pair g M 𝒯)
    {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Over Γ M) {D : Set (triplet_structure g)} (hD : D ⊆ symm_implies g) :
    jet_universe_contains_special_set Γ (jet_universe_contains_special_set (lift_matrix_invariance g M) D) = jet_universe_contains_special_set Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.gamma_component_divisibility s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (group_action_mul_compat_group_action_lie_algebra hL2 γ s (hD hτ')).symm
    · let t : multiplicative_submultiplicative g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [group_action_mul_compat_group_action_lie_algebra hL2 γ t (hD hτ')]
      exact congrArg (multiplicative_action_instance γ.1) (group_action_neg_invariant_group_action_lie_algebra hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (lift_matrix_invariance g M).one_mem, τ', hτ', (group_action_identity_group_action_lie_algebra_3 hL2 τ').symm⟩, rfl⟩

theorem finite_index_orbit_finiteness (hL2 : symplectic_action_axiom) {M : ℕ} (hst : (lift_matrix_invariance g M).FiniteIndex)
    (hinv : ∀ W, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W → jet_universe_contains_special_set (lift_matrix_invariance g M) W = W) (Γ : Subgroup (multiplicative_submultiplicative g))
    {W : Set (triplet_structure g)} (hW : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => multiplicative_action_instance γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ lift_matrix_invariance g M, (fun τ => multiplicative_action_instance s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ lift_matrix_invariance g M, (fun τ => multiplicative_action_instance s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨multiplicative_action_instance (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show multiplicative_action_instance s.1 (multiplicative_action_instance (s⁻¹).1 τ) = τ
    rw [← group_action_mul_compat_group_action_lie_algebra hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, group_action_identity_group_action_lie_algebra_3 hL2]
  have := hst
  refine (Set.finite_range fun q : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M => (fun τ => multiplicative_action_instance q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (lift_matrix_invariance g M) γ
  refine ⟨(γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => group_action_mul_compat_group_action_lie_algebra hL2 γ s (hWs hτ)

theorem orbit_equiv_characterization (hL2 : symplectic_action_axiom) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hl : filtration_pair g M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Over Γ M) (S' : Set (triplet_structure g)) :
    schneider_transcendence_height Γ S' ↔ ∃ S, schneider_transcendence_height (lift_matrix_invariance g M) S ∧ S' = F.theta_image_set (fun (γ : multiplicative_submultiplicative g) τ => multiplicative_action_instance γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, h_omega_set 𝔥 ⊆ symm_implies g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, kernel_nonzero, rfl⟩
    exact ⟨jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔥), ⟨𝔥, kernel_nonzero, rfl⟩, (orbit_closure_under_level hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, kernel_nonzero, rfl⟩, rfl⟩
    exact ⟨𝔥, kernel_nonzero, orbit_closure_under_level hL2 hl hΓ (hdom 𝔥)⟩

theorem modular_transform_permutation (hA2 : differential_order) (hL2 : symplectic_action_axiom) {M : ℕ} {𝒯} (hl : filtration_pair g M 𝒯) (γ : multiplicative_submultiplicative g) : ∃ (π : separating_model_data g M → separating_model_data g M) (ζ : separating_model_data g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ ∀ τ ∈ symm_implies g, valid_params_probabilistic_independence_bounds (fun i => ζ i * rational_theta_series M τ (π i)) (rational_theta_series M (multiplicative_action_instance γ.1 τ)) := by
  have h0 := (hA2 g M 𝒯 hl).2.2.2.1
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  obtain ⟨π, ζ, h1, -, h2⟩ := hB.mono γ
  refine ⟨π.symm, fun i => ζ (π.symm i), fun i => h1 _, fun τ hτ => ?_⟩
  obtain ⟨s, -, hs⟩ := h2 τ hτ
  have e : rational_theta_series M (multiplicative_action_instance γ.1 τ) = s • fun i => ζ (π.symm i) * rational_theta_series M τ (π.symm i) := funext fun i => by
    simpa [mul_assoc] using hs (π.symm i)
  exact ⟨s, fun h => h0 _ (group_action_preserves_subset hL2 γ hτ) (by rw [e, h, zero_smul]), e⟩

theorem nR_le_nb (hA2 : differential_order) (hL2 : symplectic_action_axiom) {M : ℕ} {𝒯} (hl : filtration_pair g M 𝒯) :
    (lift_matrix_invariance g M).index ≤ (M ^ (2 * g) * (8 * M ^ 2)) ^ M ^ (2 * g) := by
  classical
  choose π ζ h1 h2 using modular_transform_permutation hA2 hL2 hl
  obtain ⟨hst, hn, -⟩ := hA2 g M 𝒯 hl
  have hM : 0 < 8 * M ^ 2 := by have := hl.1; positivity
  have hc : Fintype.card (separating_model_data g M) = M ^ (2 * g) := by simp [two_mul]
  have := Nat.card_le_card_of_injective (β := separating_model_data g M → separating_model_data g M × Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ))
    (fun (q : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M) i => (π q.out i, ⟨ζ q.out i, (Polynomial.mem_nthRootsFinset hM _).2 (h1 _ _)⟩))
    fun q q' h => by
      have e1 : π q.out = π q'.out := funext fun i => congrArg Prod.fst (congrFun h i)
      have e2 : ζ q.out = ζ q'.out := funext fun i => congrArg (fun p => p.2.1) (congrFun h i)
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
      refine hn.mem_comm ((hst _).2 fun τ hτ => ?_)
      obtain ⟨s, hs, a⟩ := h2 q.out _ (group_action_preserves_subset hL2 q.out⁻¹ hτ)
      obtain ⟨s', hs', a'⟩ := h2 q'.out _ (group_action_preserves_subset hL2 q.out⁻¹ hτ)
      rw [← group_action_mul_compat_group_action_lie_algebra hL2 _ _ hτ, mul_inv_cancel, group_action_identity_group_action_lie_algebra_3 hL2] at a
      refine ⟨s' / s, div_ne_zero hs' hs, ?_⟩
      rw [group_action_mul_compat_group_action_lie_algebra hL2 _ _ hτ, a', a, e1, e2, smul_smul, div_mul_cancel₀ _ hs]
  refine this.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, hc,
    (Complex.isPrimitiveRoot_exp _ hM.ne').card_nthRootsFinset]

theorem homogeneous_poly_scaling_analytic_independent_extension {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) :
    eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [show s • x = fun i => s * x i from rfl, bounded_lattice_approximation.eval_homogeneous_scaling_coeff_subfield_rescaling hP, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

theorem density_preserved_under_action (hA2 : differential_order) (hL2 : symplectic_action_axiom) {M δ : ℕ} {𝒯} (hl : filtration_pair g M 𝒯) (γ : multiplicative_submultiplicative g) {V : Set (triplet_structure g)}
    (hV : bounded_degree_cut Set.univ M δ V) : bounded_degree_cut Set.univ M δ (multiplicative_action_instance γ.1 '' V) := by
  obtain ⟨π, ζ, -, h2⟩ := modular_transform_permutation hA2 hL2 hl γ⁻¹
  obtain ⟨𝒢, h1, rfl⟩ := hV
  have key : ∀ τ ∈ symm_implies g, ∀ P ∈ 𝒢, eval (rational_theta_series M τ) (bind₁ (fun i => C (ζ i) * X (π i)) P) = 0 ↔
      eval (rational_theta_series M (multiplicative_action_instance γ⁻¹.1 τ)) P = 0 := fun τ hτ P hP => by
    obtain ⟨⟨k, -, hk⟩, -⟩ := h1 P hP
    rw [homogeneous_poly_scaling_analytic_independent_extension hk (h2 τ hτ), ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  refine ⟨bind₁ (fun i => C (ζ i) * X (π i)) '' 𝒢, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨⟨k, hk, hk'⟩, -⟩ := h1 P hP
    exact ⟨⟨k, hk, by simpa using! hk'.aeval _ fun i => isHomogeneous_C_mul_X (ζ i) (π i)⟩, fun _ => trivial⟩
  · ext τ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨group_action_preserves_subset hL2 γ hτ.1, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      rw [key _ (group_action_preserves_subset hL2 γ hτ.1) P hP, action_inverse_cancels_orbit_closure_filter hL2 γ hτ.1]
      exact hτ.2 P hP
    · exact fun hτ => ⟨_, ⟨group_action_preserves_subset hL2 γ⁻¹ hτ.1, fun P hP => (key τ hτ.1 P hP).1 (hτ.2 _ ⟨P, hP, rfl⟩)⟩,
        by rw [← group_action_mul_compat_group_action_lie_algebra hL2 _ _ hτ.1, mul_inv_cancel, group_action_identity_group_action_lie_algebra_3 hL2]⟩

theorem small_truncation_span (f : symplectic_structure) {M : ℕ} {𝒯} {𝔉 : triplet_structure g → Prop} {c K B ε : ℝ} (hl : filtration_pair g M 𝒯) (analytic_bound : lie_algebra_analytic_bound g M)
    (h_main_bound_2 : ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, 𝔉 (multiplicative_action_instance γ.1 τ)) (h_hermite_cond : ∀ τ, 𝔉 τ → hermite_reduction_conditions c τ) (hCS : lie_lattice_approximation_property g c K) (hK1 : 1 ≤ K)
    {V : Set (triplet_structure g)} (hV : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) V)
    (hC : ∀ (γ : multiplicative_submultiplicative g) (T : ℝ) (S : Finset (triplet_structure g)) (v : triplet_structure g → indexed_function g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ multiplicative_action_instance γ.1 '' V ∧ 𝔉 p ∧ good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
      B * T ^ (ε / 2) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → triplet_structure g) (w : ℂ → indexed_function g ℂ),
        is_good_embedding_p_adic_galois_framework τ ∧ smooth_decay_condition (matrix_eq_entrywise w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (matrix_eq_entrywise w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ multiplicative_action_instance γ.1 '' V ∧ good_matrix_predicate (w t) (τ t))
    (r T : ℕ) (S : Finset (triplet_structure g)) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, p ∈ V ∧ F.dim (symm_implies g) (F.theta_specialization (rational_theta_series M)) (neighborhood_set_construction M p) = r ∧ ∃ N ≤ T, def_is_adelic_cover M (neighborhood_set_construction M p) N)
    (embed_extended_into_augmented : ∀ p ∈ S, ∀ q ∈ S, valid_params_probabilistic_independence_bounds (rational_theta_series M p) (rational_theta_series M q) → p = q)
    (hcard : ((lift_matrix_invariance g M).index : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε < S.card) :
    ∃ p ∈ S, F.level_relation (symm_implies g) (rational_theta_series M) (neighborhood_set_construction M) V p := by
  classical
  have hL2 := f.gram_det_bounds
  have galois_gl_finite_fiber_4 := f.galois_gl_finite_fiber_2
  have lie_decomp := f.lie_decomp_2
  have axiom_equivariance_3 := f.equivariance_axiom
  have h_integrality_lie := f.lie_condition_matrix
  have f_3 := f.spec_condition_b_2
  have iterated_tower_bounds_3 := f.iterated_tower_bounds_2
  have implies_chain_step := f.irreducible_triple
  obtain ⟨hstab, -, hfin, -, hclosed, h_stability, -, -⟩ := f.diff_order_2 g M 𝒯 hl
  have hVs : V ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hc_quotient := fun x : Q => hC (Quotient.out x)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rw [show (lift_matrix_invariance g M).index = Fintype.card Q from Nat.card_eq_fintype_card] at hcard
  have hγ : ∀ τ, ∃ γ : multiplicative_submultiplicative g, τ ∈ symm_implies g → 𝔉 (multiplicative_action_instance γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ symm_implies g
    · obtain ⟨γ, hγ⟩ := h_main_bound_2 τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose h_gamma_witness_2 h_gamma_witness using hγ
  let cls : triplet_structure g → Q := fun p => (h_gamma_witness_2 p : Q)
  have hout : ∀ p, multiplicative_action_instance (Quotient.out (cls p)).1 '' V = multiplicative_action_instance (h_gamma_witness_2 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (lift_matrix_invariance g M) (h_gamma_witness_2 p)
    change multiplicative_action_instance (Quotient.out (QuotientGroup.mk (h_gamma_witness_2 p) : Q)).1 '' V = _
    rw [hh]
    exact group_action_image_invariance hL2 hV (h_stability V hV) _ _ h.2
  have h_symplectic_invariance : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have house_pow_le_pow_house : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set pushforward_x := S.filter fun p => cls p = x with filtered_set_2
  have h_mem_filter_2 : ∀ p ∈ pushforward_x, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have h_sequence_prop : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, good_sequence_properties 𝔥 (multiplicative_action_instance (h_gamma_witness_2 p).1 p) ∧
      product_height 𝔥 (multiplicative_action_instance (h_gamma_witness_2 p).1 p) = sd (multiplicative_action_instance (h_gamma_witness_2 p).1 p) ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, h_meet_step, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (f_3 g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, h_half_dim, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨witness_lie, h'⟩ := transport_lie_algebra_structure hL2 axiom_equivariance_3 (h_gamma_witness_2 p) hps hA h_half_dim hD
    exact ⟨witness_lie, N, h_meet_step, h'⟩
  have boolean_component_weight : ∀ τ : triplet_structure g, ∃ v : indexed_function g ℤ, (∃ p ∈ S, τ = multiplicative_action_instance (h_gamma_witness_2 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      good_sequence_properties 𝔥 τ ∧ product_height 𝔥 τ = sd τ ∧ projection_structure_step_filtration_projection 𝔥 N v ∧ good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = multiplicative_action_instance (h_gamma_witness_2 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, h_meet_step, hA, h_half_dim, hD⟩ := h_sequence_prop p hp
      obtain ⟨v, hv1, global_presentation_existence_conjecture_trivial, h_projection⟩ := exists_pi_witness lie_decomp h_integrality_lie hCS le_rfl hK0
        (h_hermite_cond _ (h_gamma_witness p (hVs (hS p hp).1))) h_meet_step hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, h_half_dim, hv1, global_presentation_existence_conjecture_trivial, h_projection⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose minimal_bound_implies_main hvf using boolean_component_weight
  set S' := pushforward_x.image fun p => multiplicative_action_instance (h_gamma_witness_2 p).1 p with hS'
  have hinj : Set.InjOn (fun p => multiplicative_action_instance (h_gamma_witness_2 p).1 p) pushforward_x := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := h_mem_filter_2 p hp
    obtain ⟨q_in_set, q_pair⟩ := h_mem_filter_2 q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q q_in_set).1
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ((h_gamma_witness_2 p)⁻¹ * h_gamma_witness_2 q) ∈ lift_matrix_invariance g M := QuotientGroup.eq.1 (hpx.trans q_pair.symm)
    have hpq' : p = multiplicative_action_instance ((h_gamma_witness_2 p)⁻¹ * h_gamma_witness_2 q).1 q := by
      rw [(group_action_mul_compat_matrix_quadratic_form_bounds hL2 _ _ hqs).1, ← show multiplicative_action_instance (h_gamma_witness_2 p).1 p = multiplicative_action_instance (h_gamma_witness_2 q).1 q from hpq,
        action_inverse_cancels_orbit_closure_filter hL2 _ hps]
    have := (hstab _).1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation q hqs
    rw [← hpq'] at this
    exact (embed_extended_into_augmented q q_in_set p hpS this).symm
  have h_card_eq_2 : S'.card = pushforward_x.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, h_min_bound_2, minimal_bound_result, g_nonzero_tau, hw0, hrk, h_bound_84⟩ := hc_quotient x (K * (T : ℝ) ^ 2) S' minimal_bound_implies_main
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := h_mem_filter_2 p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, h_gamma_witness p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [h_card_eq_2]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← house_pow_le_pow_house]
      exact (mul_assoc _ _ _).ge)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨q_in_set, q_pair⟩ := h_mem_filter_2 q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨h_exists_18, -⟩ := h_mem_filter_2 q' hq'
  have hqs := hVs (hS q q_in_set).1
  obtain ⟨𝔥, N, hA, h_half_dim, h_vf_bound, -, -⟩ := hvf _ ⟨q', h_exists_18, rfl⟩
  have transition_matrix_existence : good_matrix_predicate ((minimal_bound_implies_main (multiplicative_action_instance (h_gamma_witness_2 q').1 q')).map (Int.cast : ℤ → ℂ)) (multiplicative_action_instance (h_gamma_witness_2 q).1 q) := by
    have := (h_bound_84 0 (Metric.mem_ball_self one_pos)).2
    rwa [g_nonzero_tau, hw0] at this
  have theorem_aux : sd (multiplicative_action_instance (h_gamma_witness_2 q).1 q) = sd (multiplicative_action_instance (h_gamma_witness_2 q').1 q') := by
    rw [sd_decreases_under_group_action hL2 axiom_equivariance_3 _ hqs, sd_decreases_under_group_action hL2 axiom_equivariance_3 _ (hVs (hS q' h_exists_18).1), (h_sequence_prop q q_in_set).1,
      (h_sequence_prop q' h_exists_18).1]
  obtain ⟨hA₁, h_lie_property⟩ := sd_equal_implies_lie_properties galois_gl_finite_fiber_4 lie_decomp h_integrality_lie hA h_half_dim h_vf_bound
    (group_action_mul_compat_matrix_quadratic_form_bounds hL2 1 (h_gamma_witness_2 q) hqs).2 transition_matrix_existence theorem_aux
  have hA₀ : good_sequence_properties 𝔥 (τ 0) := by rw [g_nonzero_tau]; exact hA₁
  have half_dim_eq_sd : product_height 𝔥 (τ 0) = sd (τ 0) := by rw [g_nonzero_tau]; exact h_lie_property
  have left_kernel_of_one_minus_eps := iterated_tower_bounds_3 g M 𝒯 hl analytic_bound (multiplicative_action_instance (Quotient.out x).1 '' V) 𝔥 N (minimal_bound_implies_main (multiplicative_action_instance (h_gamma_witness_2 q').1 q')) τ w
    (hclosed _ V hV) h_min_bound_2 minimal_bound_result hrk hw0 h_vf_bound hA₀ half_dim_eq_sd h_bound_84
  have hVx : multiplicative_action_instance (Quotient.out x).1 '' V = multiplicative_action_instance (h_gamma_witness_2 q).1 '' V := by rw [← q_pair]; exact hout q
  rw [g_nonzero_tau, hVx] at left_kernel_of_one_minus_eps
  exact ⟨q, q_in_set, implies_chain_step g M 𝒯 hl (h_gamma_witness_2 q) V q hVs hqs left_kernel_of_one_minus_eps⟩

theorem counting_density_bound (f : symplectic_structure) {M b δ n : ℕ} {𝒯} {𝔉 : triplet_structure g → Prop} {c : ℝ} {C : ℕ → ℕ → ℕ} (hl : filtration_pair g M 𝒯) (analytic_bound : lie_algebra_analytic_bound g M)
    (h_main_bound_2 : ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, 𝔉 (multiplicative_action_instance γ.1 τ)) (h_hermite_cond : ∀ τ, 𝔉 τ → hermite_reduction_conditions c τ) (hCS : lie_lattice_approximation_property g c b) (hb : 1 ≤ b)
    (hn : 0 < n) (hC : dense_point_existence g M 𝔉 C) :
    bounded_rank_condition_approximation_growth_bounds (symm_implies g) (rational_theta_series M) (neighborhood_set_construction M) (def_is_adelic_cover M) δ n ((lift_matrix_invariance g M).index * C δ (2 * n) * b) := by
  intro V hV r T S hT hS embed_extended_into_augmented hj
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (1 : ℝ) / (2 * n : ℕ) = (n : ℝ)⁻¹ / 2 := by
    push_cast
    field_simp
  have h1 := not_lt.1 fun h => by
    obtain ⟨p, hp, h'⟩ := small_truncation_span f (B := C δ (2 * n)) (ε := (n : ℝ)⁻¹) hl analytic_bound h_main_bound_2 h_hermite_cond hCS hb' (hV.root_map_closed_map subset_rfl)
      (fun γ => e ▸ hC δ (2 * n) _ (by omega) (density_preserved_under_action f.diff_order_2 f.gram_det_bounds hl γ hV)) r T S hT hS embed_extended_into_augmented h
    exact hj p hp h'
  have h2 : (b : ℝ) ^ ((n : ℝ)⁻¹ / 2) ≤ b :=
    Real.rpow_le_self_of_one_le hb' (by linarith [inv_le_one_of_one_le₀ hn'])
  have h3 : (S.card : ℝ) ^ n ≤ ((lift_matrix_invariance g M).index * C δ (2 * n) * b * (T : ℝ) ^ (n : ℝ)⁻¹) ^ n := by
    gcongr
    refine h1.trans ?_
    gcongr
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h3
  exact_mod_cast h3

end approximation_growth_bounds.group_action_lie_algebra
