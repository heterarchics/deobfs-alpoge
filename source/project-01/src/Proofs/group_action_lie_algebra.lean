import Proofs.lie_slice_approximation
import Proofs.subfield_coeff_rescaling

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.group_action_lie_algebra
open matrix_quadratic_form_bounds Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem action_multiplicative_compatibility (hL2 : inductive_hypothesis) (γ δ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one (γ * δ).1 τ = H_det_one γ.1 (H_det_one δ.1 τ) ∧ H_det_one δ.1 τ ∈ symm_implies g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : int_to_rat_matrix (γ * δ).1 = int_to_rat_matrix γ.1 * int_to_rat_matrix δ.1 := by
    ext i j
    simp [int_to_rat_matrix, Matrix.mul_apply]
  obtain ⟨h_comp_witness, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact h_comp_witness⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

theorem group_action_identity_group_action_lie_algebra_2 (hL2 : inductive_hypothesis) (τ : valuation_ring_structure g) : H_det_one (1 : multiplicative_submultiplicative g).1 τ = τ := by
  have house_one_le_one_house_function_and_theta_polynomials : int_to_rat_matrix (1 : multiplicative_submultiplicative g).1 = 1 := by
    ext i j
    simp [int_to_rat_matrix, Matrix.one_apply]
  rw [(hL2 g).1, house_one_le_one_house_function_and_theta_polynomials, ((hL2 g).2.2.1 τ).1]

theorem action_inverse_cancels_orbit_closure_filter (hL2 : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one γ⁻¹.1 (H_det_one γ.1 τ) = τ := by
  rw [← (action_multiplicative_compatibility hL2 _ _ hτ).1, inv_mul_cancel, group_action_identity_group_action_lie_algebra_2 hL2]

theorem group_action_image_invariance (hL2 : inductive_hypothesis) {M : ℕ} {V : Set (valuation_ring_structure g)} (hV : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) V)
    (hinv : orbit_action (stab_u g M) V = V) (γ h : multiplicative_submultiplicative g) (hh : h ∈ stab_u g M) :
    H_det_one (γ * h).1 '' V = H_det_one γ.1 '' V := by
  have hVs : V ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ stab_u g M, ∀ τ ∈ V, H_det_one k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨H_det_one h.1 τ, hmem h hh τ hτ, ((action_multiplicative_compatibility hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨H_det_one h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (action_multiplicative_compatibility hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

theorem transport_lie_algebra_structure (hL2 : inductive_hypothesis) (axiom_equivariance_3 : axiom_equivariance) (γ : multiplicative_submultiplicative g) {p : valuation_ring_structure g} (hp : p ∈ symm_implies g)
    {𝔥 : Lie g} {N : ℕ} (hA : good_sequence_properties 𝔥 p) (h_half_dim : ex_mem_degree_sum 𝔥 p = sd p) (hD : is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N) :
    ∃ witness_lie : Lie g, good_sequence_properties witness_lie (H_det_one γ.1 p) ∧ ex_mem_degree_sum witness_lie (H_det_one γ.1 p) = sd (H_det_one γ.1 p) ∧ is_dense_orbit_condition (witness_lie : Set (real_matrix g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, existence_special_eigenvector, h_prod_bound⟩ := axiom_equivariance_3 g _ hα
  obtain ⟨witness_lie, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_prod_bound 𝔥 witness_lie h'
  obtain ⟨-, -, hadm, -, h_tau_last⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨witness_lie, hadm hA, by rw [h_tau_last, h_half_dim, (existence_special_eigenvector p hp).2.1], hden γ rfl N hD⟩

theorem sd_invariant_under_group_action_group_action_lie_algebra (hL2 : inductive_hypothesis) (axiom_equivariance_3 : axiom_equivariance) (γ : multiplicative_submultiplicative g) {p : valuation_ring_structure g} (hp : p ∈ symm_implies g) :
    sd (H_det_one γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((axiom_equivariance_3 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

theorem sd_equal_implies_lie_properties (galois_gl_finite_fiber_4 : galois_gl_finite_fiber) (lie_decomp : axiom_dimension_formula) (h_integrality_lie : integrality_implies_lie_condition_matrix_quadratic_form_bounds_2) {𝔥 : Lie g} {N : ℕ} {v : indexed_function g ℤ}
    {p q : valuation_ring_structure g} (hA : good_sequence_properties 𝔥 p) (h_half_dim : ex_mem_degree_sum 𝔥 p = sd p) (ratio_le_sum_cross : projection_structure_step_filtration_projection 𝔥 N v) (hq : q ∈ symm_implies g)
    (hk : good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : good_sequence_properties 𝔥 q ∧ ex_mem_degree_sum 𝔥 q = sd q := by
  obtain ⟨h_dom, hdom, hdn, hda, -⟩ := (lie_decomp g p).2.1 𝔥 hA
  have hnq : compatible_tau_lie 𝔥 q := (h_integrality_lie g 𝔥 N v p h_dom ratio_le_sum_cross q hq).1 hk
  have h_q_in_omega_set : q ∈ h_omega_set 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 h_q_in_omega_set, ?_⟩
  rw [((galois_gl_finite_fiber_4 g 𝔥 p h_dom).2.1 q (hdom ▸ h_q_in_omega_set)).2.2, h_half_dim, hs]

theorem projection_exists (lie_decomp : axiom_dimension_formula) (h_integrality_lie : integrality_implies_lie_condition_matrix_quadratic_form_bounds_2) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, hermite_reduction_conditions c τ → compatible_tau_lie 𝔩 τ →
      is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N → ∃ v : indexed_function g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : real_matrix g ℤ, int_to_rat_matrix (primrec_fst_of_tuple v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix (primrec_fst_of_tuple v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : valuation_ring_structure g} (hτ : hermite_reduction_conditions c τ) {𝔥 : Lie g} {N : ℕ} (h_meet_step : N ≤ T)
    (hA : good_sequence_properties 𝔥 τ) (hD : is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N) :
    ∃ v : indexed_function g ℤ, projection_structure_step_filtration_projection 𝔥 N v ∧ good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have h_dom : compatible_tau_lie 𝔥 τ := ((lie_decomp g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, ratio_le_sum_cross⟩ := hC 𝔥 τ N hτ h_dom hD
  have hp : projection_structure_step_filtration_projection 𝔥 N v := ⟨hD.1, ratio_le_sum_cross⟩
  refine ⟨v, hp, (h_integrality_lie g 𝔥 N v τ h_dom hp τ hA.1).2 h_dom, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast h_meet_step
  have valuation_bound_submodule : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

theorem int_to_rat_mul (A B : real_matrix g ℤ) : int_to_rat_matrix (A * B) = int_to_rat_matrix A * int_to_rat_matrix B := by
  simpa [int_to_rat_matrix] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem matrix_linear_map_one (hL2 : inductive_hypothesis) (τ : valuation_ring_structure g) : H_det_one (1 : multiplicative_submultiplicative g).1 τ = τ := by
  rw [(hL2 g).1, show int_to_rat_matrix ((1 : multiplicative_submultiplicative g) : real_matrix g ℤ) = 1 by simp [int_to_rat_matrix]]
  exact ((hL2 g).2.2.1 τ).1

theorem action_closure (hL2 : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one γ.1 τ ∈ symm_implies g := by
  obtain ⟨hq, homogeneous_submodule_as_span, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (homogeneous_submodule_as_span γ).1).2 τ hτ).1

theorem matrix_linear_map_comp (hL2 : inductive_hypothesis) (δ γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one (δ * γ).1 τ = H_det_one δ.1 (H_det_one γ.1 τ) := by
  obtain ⟨hq, homogeneous_submodule_as_span, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, int_to_rat_mul]
  exact ((hα _ (homogeneous_submodule_as_span γ).1).2 τ hτ).2.2 _ (homogeneous_submodule_as_span δ).1

theorem matrix_toLin_neg (hL2 : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one (-γ.1) τ = H_det_one γ.1 τ := by
  obtain ⟨hq, homogeneous_submodule_as_span, h1, hα⟩ := hL2 g
  have hm : (-1 : real_matrix g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : int_to_rat_matrix (-γ.1) = -1 * int_to_rat_matrix γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (homogeneous_submodule_as_span γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem orbit_closure_under_level (hL2 : inductive_hypothesis) {M : ℕ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (hl : filtration_pair g M 𝒯)
    {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Over Γ M) {D : Set (valuation_ring_structure g)} (hD : D ⊆ symm_implies g) :
    orbit_action Γ (orbit_action (stab_u g M) D) = orbit_action Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.poly_congruent_mod_uniformizer_implies_divisibility s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (matrix_linear_map_comp hL2 γ s (hD hτ')).symm
    · let t : multiplicative_submultiplicative g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [matrix_linear_map_comp hL2 γ t (hD hτ')]
      exact congrArg (H_det_one γ.1) (matrix_toLin_neg hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (stab_u g M).one_mem, τ', hτ', (matrix_linear_map_one hL2 τ').symm⟩, rfl⟩

theorem finite_orbit_under_subgroup (hL2 : inductive_hypothesis) {M : ℕ} (hst : (stab_u g M).FiniteIndex)
    (hinv : ∀ W, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W → orbit_action (stab_u g M) W = W) (Γ : Subgroup (multiplicative_submultiplicative g))
    {W : Set (valuation_ring_structure g)} (hW : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => H_det_one γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ stab_u g M, (fun τ => H_det_one s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ stab_u g M, (fun τ => H_det_one s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨H_det_one (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show H_det_one s.1 (H_det_one (s⁻¹).1 τ) = τ
    rw [← matrix_linear_map_comp hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, matrix_linear_map_one hL2]
  have := hst
  refine (Set.finite_range fun q : multiplicative_submultiplicative g ⧸ stab_u g M => (fun τ => H_det_one q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (stab_u g M) γ
  refine ⟨(γ : multiplicative_submultiplicative g ⧸ stab_u g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => matrix_linear_map_comp hL2 γ s (hWs hτ)

theorem orbit_equiv_characterization (hL2 : inductive_hypothesis) {M : ℕ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))}
    (hl : filtration_pair g M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Over Γ M) (S' : Set (valuation_ring_structure g)) :
    schneider_transcendence_height Γ S' ↔ ∃ S, schneider_transcendence_height (stab_u g M) S ∧ S' = F.saturation_2 (fun (γ : multiplicative_submultiplicative g) τ => H_det_one γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, h_omega_set 𝔥 ⊆ symm_implies g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, kernel_nonzero, rfl⟩
    exact ⟨orbit_action (stab_u g M) (h_omega_set 𝔥), ⟨𝔥, kernel_nonzero, rfl⟩, (orbit_closure_under_level hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, kernel_nonzero, rfl⟩, rfl⟩
    exact ⟨𝔥, kernel_nonzero, orbit_closure_under_level hL2 hl hΓ (hdom 𝔥)⟩

theorem modular_transform_permutation (hA2 : index_type_option) (hL2 : inductive_hypothesis) {M : ℕ} {𝒯} (hl : filtration_pair g M 𝒯) (γ : multiplicative_submultiplicative g) : ∃ (π : extended_index_type_sieve_bilinear_intersection_axioms g M → extended_index_type_sieve_bilinear_intersection_axioms g M) (ζ : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ ∀ τ ∈ symm_implies g, sieve_parameter_conditions (fun i => ζ i * rational_theta_series M τ (π i)) (rational_theta_series M (H_det_one γ.1 τ)) := by
  have h0 := (hA2 g M 𝒯 hl).2.2.2.1
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  obtain ⟨π, ζ, h1, -, h2⟩ := hB.mono γ
  refine ⟨π.symm, fun i => ζ (π.symm i), fun i => h1 _, fun τ hτ => ?_⟩
  obtain ⟨s, -, hs⟩ := h2 τ hτ
  have e : rational_theta_series M (H_det_one γ.1 τ) = s • fun i => ζ (π.symm i) * rational_theta_series M τ (π.symm i) := funext fun i => by
    simpa [mul_assoc] using hs (π.symm i)
  exact ⟨s, fun h => h0 _ (action_closure hL2 γ hτ) (by rw [e, h, zero_smul]), e⟩

theorem count_with_offset (hA2 : index_type_option) (hL2 : inductive_hypothesis) {M : ℕ} {𝒯} (hl : filtration_pair g M 𝒯) :
    (stab_u g M).index ≤ (M ^ (2 * g) * (8 * M ^ 2)) ^ M ^ (2 * g) := by
  classical
  choose π ζ h1 h2 using modular_transform_permutation hA2 hL2 hl
  obtain ⟨hst, hn, -⟩ := hA2 g M 𝒯 hl
  have hM : 0 < 8 * M ^ 2 := by have := hl.1; positivity
  have hc : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms g M) = M ^ (2 * g) := by simp [two_mul]
  have := Nat.card_le_card_of_injective (β := extended_index_type_sieve_bilinear_intersection_axioms g M → extended_index_type_sieve_bilinear_intersection_axioms g M × Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ))
    (fun (q : multiplicative_submultiplicative g ⧸ stab_u g M) i => (π q.out i, ⟨ζ q.out i, (Polynomial.mem_nthRootsFinset hM _).2 (h1 _ _)⟩))
    fun q q' h => by
      have e1 : π q.out = π q'.out := funext fun i => congrArg Prod.fst (congrFun h i)
      have e2 : ζ q.out = ζ q'.out := funext fun i => congrArg (fun p => p.2.1) (congrFun h i)
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
      refine hn.mem_comm ((hst _).2 fun τ hτ => ?_)
      obtain ⟨s, hs, a⟩ := h2 q.out _ (action_closure hL2 q.out⁻¹ hτ)
      obtain ⟨s', hs', a'⟩ := h2 q'.out _ (action_closure hL2 q.out⁻¹ hτ)
      rw [← matrix_linear_map_comp hL2 _ _ hτ, mul_inv_cancel, matrix_linear_map_one hL2] at a
      refine ⟨s' / s, div_ne_zero hs' hs, ?_⟩
      rw [matrix_linear_map_comp hL2 _ _ hτ, a', a, e1, e2, smul_smul, div_mul_cancel₀ _ hs]
  refine this.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, hc,
    (Complex.isPrimitiveRoot_exp _ hM.ne').card_nthRootsFinset]

theorem eval_smul_homogeneous_height_chain_conjectures {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {x y : κ → ℂ} (h : sieve_parameter_conditions x y) :
    eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [show s • x = fun i => s * x i from rfl, proper_valuation_subring.eval_homogeneous_scaling_matrix_quadratic_forms_3 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

theorem density_preserved_under_action (hA2 : index_type_option) (hL2 : inductive_hypothesis) {M δ : ℕ} {𝒯} (hl : filtration_pair g M 𝒯) (γ : multiplicative_submultiplicative g) {V : Set (valuation_ring_structure g)}
    (hV : coeff_bounded_radical_ideal Set.univ M δ V) : coeff_bounded_radical_ideal Set.univ M δ (H_det_one γ.1 '' V) := by
  obtain ⟨π, ζ, -, h2⟩ := modular_transform_permutation hA2 hL2 hl γ⁻¹
  obtain ⟨𝒢, h1, rfl⟩ := hV
  have key : ∀ τ ∈ symm_implies g, ∀ P ∈ 𝒢, eval (rational_theta_series M τ) (bind₁ (fun i => C (ζ i) * X (π i)) P) = 0 ↔
      eval (rational_theta_series M (H_det_one γ⁻¹.1 τ)) P = 0 := fun τ hτ P hP => by
    obtain ⟨⟨k, -, hk⟩, -⟩ := h1 P hP
    rw [eval_smul_homogeneous_height_chain_conjectures hk (h2 τ hτ), ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  refine ⟨bind₁ (fun i => C (ζ i) * X (π i)) '' 𝒢, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨⟨k, hk, hk'⟩, -⟩ := h1 P hP
    exact ⟨⟨k, hk, by simpa using! hk'.aeval _ fun i => isHomogeneous_C_mul_X (ζ i) (π i)⟩, fun _ => trivial⟩
  · ext τ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨action_closure hL2 γ hτ.1, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      rw [key _ (action_closure hL2 γ hτ.1) P hP, action_inverse_cancels_orbit_closure_filter hL2 γ hτ.1]
      exact hτ.2 P hP
    · exact fun hτ => ⟨_, ⟨action_closure hL2 γ⁻¹ hτ.1, fun P hP => (key τ hτ.1 P hP).1 (hτ.2 _ ⟨P, hP, rfl⟩)⟩,
        by rw [← matrix_linear_map_comp hL2 _ _ hτ.1, mul_inv_cancel, matrix_linear_map_one hL2]⟩

theorem small_truncation_span (f : lie_algebra_slice_axioms_bundle) {M : ℕ} {𝒯} {𝔉 : valuation_ring_structure g → Prop} {c K B ε : ℝ} (hl : filtration_pair g M 𝒯) (analytic_bound : lie_algebra_analytic_bound g M)
    (h_main_bound_3 : ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, 𝔉 (H_det_one γ.1 τ)) (h_hermite_cond : ∀ τ, 𝔉 τ → hermite_reduction_conditions c τ) (hCS : lie_lattice_approximation_property g c K) (hK1 : 1 ≤ K)
    {V : Set (valuation_ring_structure g)} (hV : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) V)
    (hC : ∀ (γ : multiplicative_submultiplicative g) (T : ℝ) (S : Finset (valuation_ring_structure g)) (v : valuation_ring_structure g → indexed_function g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ H_det_one γ.1 '' V ∧ 𝔉 p ∧ good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
      B * T ^ (ε / 2) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → valuation_ring_structure g) (w : ℂ → indexed_function g ℂ),
        germ_structure_main_theorem τ ∧ structure_differentiable_at_zero (zero_adjoined_range w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (zero_adjoined_range w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ H_det_one γ.1 '' V ∧ good_matrix_predicate (w t) (τ t))
    (r T : ℕ) (S : Finset (valuation_ring_structure g)) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, p ∈ V ∧ F.dim (symm_implies g) (F.G_composition (rational_theta_series M)) (neighborhood_set_construction M p) = r ∧ ∃ N ≤ T, def_is_adelic_cover M (neighborhood_set_construction M p) N)
    (embed_extended_into_augmented : ∀ p ∈ S, ∀ q ∈ S, sieve_parameter_conditions (rational_theta_series M p) (rational_theta_series M q) → p = q)
    (hcard : ((stab_u g M).index : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε < S.card) :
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
  obtain ⟨hstab, -, hfin, -, hclosed, h_stability, -, -⟩ := f.diff_order g M 𝒯 hl
  have hVs : V ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := multiplicative_submultiplicative g ⧸ stab_u g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hc_quotient := fun x : Q => hC (Quotient.out x)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rw [show (stab_u g M).index = Fintype.card Q from Nat.card_eq_fintype_card] at hcard
  have hγ : ∀ τ, ∃ γ : multiplicative_submultiplicative g, τ ∈ symm_implies g → 𝔉 (H_det_one γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ symm_implies g
    · obtain ⟨γ, hγ⟩ := h_main_bound_3 τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose h_gamma_witness_2 h_gamma_witness using hγ
  let cls : valuation_ring_structure g → Q := fun p => (h_gamma_witness_2 p : Q)
  have hout : ∀ p, H_det_one (Quotient.out (cls p)).1 '' V = H_det_one (h_gamma_witness_2 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (stab_u g M) (h_gamma_witness_2 p)
    change H_det_one (Quotient.out (QuotientGroup.mk (h_gamma_witness_2 p) : Q)).1 '' V = _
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
  set pushforward_3 := S.filter fun p => cls p = x with filtered_set_2
  have h_mem_filter_3 : ∀ p ∈ pushforward_3, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have h_sequence_prop : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, good_sequence_properties 𝔥 (H_det_one (h_gamma_witness_2 p).1 p) ∧
      ex_mem_degree_sum 𝔥 (H_det_one (h_gamma_witness_2 p).1 p) = sd (H_det_one (h_gamma_witness_2 p).1 p) ∧ is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, h_meet_step, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (f_3 g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, h_half_dim, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨witness_lie, h'⟩ := transport_lie_algebra_structure hL2 axiom_equivariance_3 (h_gamma_witness_2 p) hps hA h_half_dim hD
    exact ⟨witness_lie, N, h_meet_step, h'⟩
  have ratio_le_sum_cross : ∀ τ : valuation_ring_structure g, ∃ v : indexed_function g ℤ, (∃ p ∈ S, τ = H_det_one (h_gamma_witness_2 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      good_sequence_properties 𝔥 τ ∧ ex_mem_degree_sum 𝔥 τ = sd τ ∧ projection_structure_step_filtration_projection 𝔥 N v ∧ good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = H_det_one (h_gamma_witness_2 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, h_meet_step, hA, h_half_dim, hD⟩ := h_sequence_prop p hp
      obtain ⟨v, hv1, global_presentation_existence_conjecture_trivial, h_projection_2⟩ := projection_exists lie_decomp h_integrality_lie hCS le_rfl hK0
        (h_hermite_cond _ (h_gamma_witness p (hVs (hS p hp).1))) h_meet_step hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, h_half_dim, hv1, global_presentation_existence_conjecture_trivial, h_projection_2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose valuation_bound_polynomial_eval_matrix_transcendence hvf using ratio_le_sum_cross
  set S' := pushforward_3.image fun p => H_det_one (h_gamma_witness_2 p).1 p with hS'
  have hinj : Set.InjOn (fun p => H_det_one (h_gamma_witness_2 p).1 p) pushforward_3 := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := h_mem_filter_3 p hp
    obtain ⟨q_in_set, q_pair⟩ := h_mem_filter_3 q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q q_in_set).1
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ((h_gamma_witness_2 p)⁻¹ * h_gamma_witness_2 q) ∈ stab_u g M := QuotientGroup.eq.1 (hpx.trans q_pair.symm)
    have hpq' : p = H_det_one ((h_gamma_witness_2 p)⁻¹ * h_gamma_witness_2 q).1 q := by
      rw [(action_multiplicative_compatibility hL2 _ _ hqs).1, ← show H_det_one (h_gamma_witness_2 p).1 p = H_det_one (h_gamma_witness_2 q).1 q from hpq,
        action_inverse_cancels_orbit_closure_filter hL2 _ hps]
    have := (hstab _).1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat q hqs
    rw [← hpq'] at this
    exact (embed_extended_into_augmented q q_in_set p hpS this).symm
  have h_card_eq_2 : S'.card = pushforward_3.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, h_min_bound_2, minimal_bound_result, g_nonzero_tau, hw0, hrk, h_bound_96⟩ := hc_quotient x (K * (T : ℝ) ^ 2) S' valuation_bound_polynomial_eval_matrix_transcendence
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := h_mem_filter_3 p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, h_gamma_witness p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [h_card_eq_2]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← house_pow_le_pow_house]
      exact (mul_assoc _ _ _).ge)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨q_in_set, q_pair⟩ := h_mem_filter_3 q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨h_exists_19, -⟩ := h_mem_filter_3 q' hq'
  have hqs := hVs (hS q q_in_set).1
  obtain ⟨𝔥, N, hA, h_half_dim, h_vf_bound, -, -⟩ := hvf _ ⟨q', h_exists_19, rfl⟩
  have transition_matrix_existence : good_matrix_predicate ((valuation_bound_polynomial_eval_matrix_transcendence (H_det_one (h_gamma_witness_2 q').1 q')).map (Int.cast : ℤ → ℂ)) (H_det_one (h_gamma_witness_2 q).1 q) := by
    have := (h_bound_96 0 (Metric.mem_ball_self one_pos)).2
    rwa [g_nonzero_tau, hw0] at this
  have theorem_aux : sd (H_det_one (h_gamma_witness_2 q).1 q) = sd (H_det_one (h_gamma_witness_2 q').1 q') := by
    rw [sd_invariant_under_group_action_group_action_lie_algebra hL2 axiom_equivariance_3 _ hqs, sd_invariant_under_group_action_group_action_lie_algebra hL2 axiom_equivariance_3 _ (hVs (hS q' h_exists_19).1), (h_sequence_prop q q_in_set).1,
      (h_sequence_prop q' h_exists_19).1]
  obtain ⟨hA₁, h_lie_property⟩ := sd_equal_implies_lie_properties galois_gl_finite_fiber_4 lie_decomp h_integrality_lie hA h_half_dim h_vf_bound
    (action_multiplicative_compatibility hL2 1 (h_gamma_witness_2 q) hqs).2 transition_matrix_existence theorem_aux
  have hA₀ : good_sequence_properties 𝔥 (τ 0) := by rw [g_nonzero_tau]; exact hA₁
  have half_dim_eq_sd : ex_mem_degree_sum 𝔥 (τ 0) = sd (τ 0) := by rw [g_nonzero_tau]; exact h_lie_property
  have left_kernel_of_one_minus_eps := iterated_tower_bounds_3 g M 𝒯 hl analytic_bound (H_det_one (Quotient.out x).1 '' V) 𝔥 N (valuation_bound_polynomial_eval_matrix_transcendence (H_det_one (h_gamma_witness_2 q').1 q')) τ w
    (hclosed _ V hV) h_min_bound_2 minimal_bound_result hrk hw0 h_vf_bound hA₀ half_dim_eq_sd h_bound_96
  have hVx : H_det_one (Quotient.out x).1 '' V = H_det_one (h_gamma_witness_2 q).1 '' V := by rw [← q_pair]; exact hout q
  rw [g_nonzero_tau, hVx] at left_kernel_of_one_minus_eps
  exact ⟨q, q_in_set, implies_chain_step g M 𝒯 hl (h_gamma_witness_2 q) V q hVs hqs left_kernel_of_one_minus_eps⟩

theorem counting_density_bound (f : lie_algebra_slice_axioms_bundle) {M b δ n : ℕ} {𝒯} {𝔉 : valuation_ring_structure g → Prop} {c : ℝ} {C : ℕ → ℕ → ℕ} (hl : filtration_pair g M 𝒯) (analytic_bound : lie_algebra_analytic_bound g M)
    (h_main_bound_3 : ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, 𝔉 (H_det_one γ.1 τ)) (h_hermite_cond : ∀ τ, 𝔉 τ → hermite_reduction_conditions c τ) (hCS : lie_lattice_approximation_property g c b) (hb : 1 ≤ b)
    (hn : 0 < n) (hC : dense_point_existence g M 𝔉 C) :
    bounded_rank_condition_approximation_growth_bounds (symm_implies g) (rational_theta_series M) (neighborhood_set_construction M) (def_is_adelic_cover M) δ n ((stab_u g M).index * C δ (2 * n) * b) := by
  intro V hV r T S hT hS embed_extended_into_augmented hj
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (1 : ℝ) / (2 * n : ℕ) = (n : ℝ)⁻¹ / 2 := by
    push_cast
    field_simp
  have h1 := not_lt.1 fun h => by
    obtain ⟨p, hp, h'⟩ := small_truncation_span f (B := C δ (2 * n)) (ε := (n : ℝ)⁻¹) hl analytic_bound h_main_bound_3 h_hermite_cond hCS hb' (hV.implies_alg_closed subset_rfl)
      (fun γ => e ▸ hC δ (2 * n) _ (by omega) (density_preserved_under_action f.diff_order f.gram_det_bounds hl γ hV)) r T S hT hS embed_extended_into_augmented h
    exact hj p hp h'
  have h2 : (b : ℝ) ^ ((n : ℝ)⁻¹ / 2) ≤ b :=
    Real.rpow_le_self_of_one_le hb' (by linarith [inv_le_one_of_one_le₀ hn'])
  have h3 : (S.card : ℝ) ^ n ≤ ((stab_u g M).index * C δ (2 * n) * b * (T : ℝ) ^ (n : ℝ)⁻¹) ^ n := by
    gcongr
    refine h1.trans ?_
    gcongr
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h3
  exact_mod_cast h3

end approximation_growth_bounds.group_action_lie_algebra
