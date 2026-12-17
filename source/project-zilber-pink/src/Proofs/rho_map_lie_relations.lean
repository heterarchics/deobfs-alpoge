import Proofs.shimura_period_map
import Proofs.automorphic_transfer_hypotheses_3
import Proofs.lie_algebra_group_action

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic.Eq
open Matrix Complex almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (matrix_over triplet_structure multiplicative_submultiplicative omega_is_good anti_commutes_with_J)
open theta_series_lie_algebra (extended_siegel_domain submodule_of_sub cons_bit toC pair_well_formed is_product_function neighborhood_structure g_inverse_lipschitz fromBlocks_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {D : theta_structure_torus_fourier_theta_series n} {ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ} {T : triplet_structure (g + r)} {μ μ' : vec_2 n ℂ}

theorem rho_map_rat_cast_eq (K : Type) [Field K] [CharZero K] (x : vec_2 n ℚ) : rank_in_subset ρ K (fun i => (x i : K)) = (ρ x).map Rat.cast := by
  rw [show ρ x = ∑ i, x i • ρ (Pi.single i 1) from (congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul])]
  ext i j
  simp [rank_in_subset, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem toC_mul_real_matrices (A B : matrix_over (g + r) ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem ad_map_ofReal_compat {p} {γ : sq_matrix n ℤ} (h : local_data_structure_p_adic_valuation_galois_2 ρ ℚ p (γ.map Int.cast)) (μ : vec_2 n ℂ) :
    rank_in_subset ρ ℂ (γ.map Int.cast *ᵥ μ) * toC p = toC p * rank_in_subset ρ ℂ μ := by
  have q : ∀ x, rank_in_subset ρ ℚ x = ρ x := fun x => rho_map_rat_cast_eq ℚ x
  have k : ∀ x : vec_2 n ℚ, rank_in_subset ρ ℂ (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) * toC p = toC p * rank_in_subset ρ ℂ fun i => (x i : ℂ) := fun x => by
    rw [show (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) = fun i => (((γ.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℚ) : ℂ) from
      funext fun i => by simp [mulVec, dotProduct], rho_map_rat_cast_eq, rho_map_rat_cast_eq]
    have := congrArg toC (h.2.2 x)
    rwa [q, q, toC_mul_real_matrices, toC_mul_real_matrices] at this
  rw [pi_eq_sum_univ' μ]
  simp only [mulVec_sum, map_sum, Matrix.sum_mul, Matrix.mul_sum, mulVec_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show (Pi.single i 1 : vec_2 n ℂ) = fun j => (((Pi.single i 1 : vec_2 n ℚ) j : ℚ) : ℂ) from funext fun j => by
    simp only [Pi.single_apply]; split_ifs <;> simp]
  exact k _
theorem span_equals {U : Set (vec_2 n ℚ)} {𝔥 : matrix_quadratic_form_bounds.Lie (g + r)} (h : (𝔥 : Set (matrix_over (g + r) ℚ)) = ρ '' U) :
    cons_bit 𝔥 = (theta_series_lie_algebra.span_rational_set ℂ U).map (rank_in_subset ρ ℂ) := by
  rw [theta_series_lie_algebra.span_rational_set, Submodule.map_span, theta_series_lie_algebra.cons_bit, h, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ => (rho_map_rat_cast_eq ℂ x).symm)
theorem inv_gamma_mul_eq_one : (2 * I : ℂ) ≠ 0 := by simp
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem eq_scalar_mul_action {β : multiplicative_submultiplicative (g + r)} (i : theta_series_lie_algebra.fixes_low_vectors β) {γ : sq_matrix n ℤ} (h : local_data_structure_p_adic_valuation_galois_2 ρ ℚ (omega_is_good β.1) (γ.map Int.cast)) (u : shift_le_x ρ T μ) :
    shift_le_x ρ (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 T) (γ.map Int.cast *ᵥ μ) := by
  have d : IsUnit (toC (omega_is_good β.1)).det := isUnit_det_of_right_inverse (B := toC (omega_is_good β⁻¹.1)) (by
    rw [← toC_mul_real_matrices, ← theta_series_lie_algebra.int_to_rat_mul, mul_inv_cancel]; simp [toC, omega_is_good])
  refine ⟨theta_series_lie_algebra.group_action_preserves_subset a.G a.l i u.1, ?_⟩
  rw [(a.G.f.gram_det_bounds (g + r)).1, ((a.l.complex_conjugation_axioms_2 g r T u.1).2.2.2 _ ((a.l.symplectic_embedding_axioms_2 g r).2.2.1 β i).1).2.1, u.2, Matrix.mul_smul, Matrix.smul_mul,
    ← ad_map_ofReal_compat h, mul_nonsing_inv_cancel_right _ _ d]
theorem eq_symm_commutator_decomposition (witt_trunc_lift : ∀ S ∈ 𝔲, S.IsSymm) (hT : T ∈ extended_siegel_domain g r) (sp : anti_commutes_with_J (theta_series_lie_algebra.real_cast_bound_at_level (matrix_quadratic_form_bounds.cast_to_complex (theta_series_lie_algebra.delta_i T)))) {Y} (y : Y ∈ cons_bit (pair_well_formed g 𝔲)) :
    Y * theta_series_lie_algebra.to_onnf_abbrev T - theta_series_lie_algebra.to_onnf_abbrev T * Y = (2 * I) • Y ∧ ∃ T' ∈ extended_siegel_domain g r, theta_series_lie_algebra.to_onnf_abbrev T' = theta_series_lie_algebra.to_onnf_abbrev T + Y := by
  obtain ⟨a1, -, a3, -⟩ := a.l.seminorm_axioms_2 g r
  have z : ∀ t (S S' : neighborhood_structure r ℂ), submodule_of_sub 0 0 (0 : is_product_function g r ℂ) S + t • submodule_of_sub 0 0 (0 : is_product_function g r ℂ) S' = submodule_of_sub 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : submodule_of_sub 0 0 (0 : is_product_function g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, bound_iterated, rfl⟩ : ∃ S : neighborhood_structure r ℂ, S.IsSymm ∧ Y = submodule_of_sub 0 0 0 S := by
    induction y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (witt_trunc_lift S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective j <;>
        simp [toC, submodule_of_sub, fromBlocks_2]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (a.l.orbit_decomposition_axioms_2 g r).2.1 (theta_series_lie_algebra.delta_i T) hT.2 (theta_series_lie_algebra.abs_ev T) _ (((a.l.orbit_decomposition_axioms_2 g r).1 T hT).2.1.add (bound_iterated.smul (-I / 2)))
  have k := fun c a v S' => (a1 ℂ c 0 1 a 0 v 0 S' S).1
  simp only [one_smul, mul_zero, smul_zero, add_zero] at k
  refine ⟨?_, _, c1, ?_⟩
  · have := z (2 * I) 0 S
    rw [z0, zero_add, zero_add] at this
    rw [(a.l.complex_conjugation_axioms_2 g r T hT).2.2.1, (a1 ℂ 0 I 0 0 _ 0 _ S _).2.2.2.2 (by simp [anti_commutes_with_J]) sp, this]
    simp only [theta_series_lie_algebra.make_tuple, Matrix.zero_mul, Matrix.mul_zero, mul_zero, sub_self, smul_zero, zero_smul, add_zero, sub_zero, zero_add, transpose_zero]
  · rw [(a.l.complex_conjugation_axioms_2 g r _ c1).2.2.1, c2, abs_le_one_cases, main_result_step_three, (a.l.complex_conjugation_axioms_2 g r T hT).2.2.1, k, smul_add, smul_smul,
      show 2 * I * (-I / 2) = 1 by linear_combination (-1 : ℂ) * I_sq, one_smul, add_sub_right_comm]

theorem lt_def_2 (quarter_min : theta_functoriality) (pt : hodge_locus_property) : definable_set_for_groups := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ M _ _ Γ _ im => by
  obtain ⟨inj, t_is_divisible_by_p, commutator_x, -⟩ := quarter_min n g r 𝔲 D ρ P ℂ
  have imaginary_part_real_matrix_bilinear : ∀ 𝔥 : matrix_quadratic_form_bounds.Lie (g + r), (∀ A ∈ 𝔥, theta_series_lie_algebra.is_block_upper_triangular A) → ∀ U : nat_le_mul_class n, (∀ x, x ∈ U ↔ ρ x ∈ 𝔥) → (𝔥 : Set (matrix_over (g + r) ℚ)) = ρ '' U :=
    fun 𝔥 p U e => Set.ext fun A => ⟨fun m => let ⟨x, u⟩ := (P.height_range_card A).1 (p A m); ⟨x, (e x).2 (u ▸ m), u⟩, fun ⟨x, u, v⟩ => v ▸ (e x).1 u⟩
  have u0 := imaginary_part_real_matrix_bilinear _ (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ h₀.1).2.2.2.2.2 𝔲 P.u.1).2.1.2.1 _ P.u.2
  have nonunit_shift_preserves_nonunit := fun T μ (h : shift_le_x ρ T μ) Y => eq_symm_commutator_decomposition (Y := Y) a P.u.1 h.1 (by
    obtain ⟨c, b, v, S, u, -, e⟩ := (t_is_divisible_by_p _).1 ⟨_, (map_smul _ _ _).trans h.2.symm⟩
    rw [(a.l.complex_conjugation_axioms_2 g r T h.1).2.2.1] at e
    rwa [((((a.l.seminorm_axioms_2 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1).1 e).2.1])
  have st : ∀ T μ, shift_le_x ρ T μ → ∀ s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ)), ∀ γ : sq_matrix n ℂ, (γ * (1 + ad D.L ℂ s)) *ᵥ μ = γ *ᵥ (μ + s) :=
    fun T μ h s m γ => by
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, show ad D.L ℂ s *ᵥ μ = s from inj (smul_right_injective _ inv_gamma_mul_eq_one (by
        show (2 * I) • _ = (2 * I) • _
        rw [commutator_x, smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, ← h.2]
        exact (nonunit_shift_preserves_nonunit T μ h _ ((span_equals u0).ge ⟨s, m, rfl⟩)).1))]
  have e1 : ∀ T μ μ', shift_le_x ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) T), shift_le_x ρ T' μ') := fun T μ μ' h => by
    constructor
    · rintro ⟨γ, m, s, m', rfl⟩
      obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := im.1 γ m
      have y := Submodule.smul_mem _ (2 * I) ((span_equals u0).ge ⟨s, m', rfl⟩)
      obtain ⟨T₁, t1, t2⟩ := (nonunit_shift_preserves_nonunit T μ h _ y).2
      rw [st T μ h s m']
      exact ⟨_, ⟨β, bound_iterated, T₁, ⟨t1, by rwa [t2, add_sub_cancel_left]⟩, rfl⟩,
        eq_scalar_mul_action a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l bound_iterated) k_leq_R_bound ⟨t1, by rw [t2, h.2, map_add, smul_add]⟩⟩
    · rintro ⟨_, ⟨β, m, T₁, w, rfl⟩, h'⟩
      obtain ⟨γ, bound_iterated, k_leq_R_bound⟩ := im.2 β m
      obtain ⟨s, m', e⟩ := (span_equals u0).le (Submodule.smul_mem _ (2 * I)⁻¹ w.2)
      refine ⟨γ, bound_iterated, s, m', ?_⟩
      rw [st T μ h s m']
      exact inj (smul_right_injective _ inv_gamma_mul_eq_one (h'.2.symm.trans (eq_scalar_mul_action a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l m) k_leq_R_bound
        ⟨w.1, by rw [map_add, smul_add, ← h.2, e, smul_inv_smul₀ inv_gamma_mul_eq_one, add_sub_cancel]⟩).2))
  have good_dim : ∀ (𝔥 : matrix_quadratic_form_bounds.Lie (g + r)) (U : nat_le_mul_class n), (𝔥 : Set (matrix_over (g + r) ℚ)) = ρ '' U → (∀ μ ∈ h_omega_set D μ₀ U, ∃ T, shift_le_x ρ T μ ∧ theta_series_lie_algebra.good_sequence_properties 𝔥 T) ∧
      ∀ T, theta_series_lie_algebra.good_sequence_properties 𝔥 T → ∃ μ ∈ h_omega_set D μ₀ U, shift_le_x ρ T μ := fun 𝔥 U e => ⟨fun μ m =>
    (((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).1 m.1).imp fun T h => ⟨h, h.1, fun A u => (P.height_range_card A).2 ((e.le u).imp fun _ v => v.2),
      h.2 ▸ Submodule.smul_mem _ _ ((span_equals e).ge ⟨μ, m.2, rfl⟩)⟩, fun T h => by
    obtain ⟨μ, m, v⟩ := (span_equals e).le (Submodule.smul_mem _ (2 * I)⁻¹ h.2.2)
    have : shift_le_x ρ T μ := ⟨h.1, by rw [v, smul_inv_smul₀ inv_gamma_mul_eq_one]⟩
    exact ⟨μ, ⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, this⟩, m⟩, this⟩⟩
  have e2 : ∀ (𝔥 : matrix_quadratic_form_bounds.Lie (g + r)) (U : nat_le_mul_class n), (𝔥 : Set (matrix_over (g + r) ℚ)) = ρ '' U → ∀ T, theta_series_lie_algebra.good_sequence_properties 𝔥 T → pair_well_formed g 𝔲 ≤ 𝔥 →
      theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) (h_omega_set D μ₀ U) = {μ | ∃ T' ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set 𝔥 T), shift_le_x ρ T' μ} := fun 𝔥 U e T h u =>
    Set.ext fun μ' => ⟨fun ⟨μ, m, v⟩ => let ⟨T₁, t1, t2⟩ := (good_dim 𝔥 U e).1 μ m
      ((e1 T₁ μ μ' t1).1 v).imp fun _ w => ⟨theta_series_lie_algebra.orbit_map_monotone _ ((theta_series_lie_algebra.lie_ideal_kernel_subset u _).trans (h.equivalence_of_members t2).le) w.1, w.2⟩,
      fun ⟨T', ⟨β, m, T₁, w, v⟩, h'⟩ => let ⟨μ, t1, t2⟩ := (good_dim 𝔥 U e).2 T₁ (h.kernel_membership_iff_stability.1 w)
        ⟨μ, t1, (e1 T₁ μ μ' t2).2 ⟨T', ⟨β, m, T₁, theta_series_lie_algebra.y_in _ w.1, v⟩, h'⟩⟩⟩
  refine ⟨e1, fun S' => ⟨?_, ?_⟩⟩
  · rintro ⟨U, s, u, ⟨μ, m⟩, rfl⟩
    obtain ⟨𝔥, e⟩ : ∃ 𝔥 : matrix_quadratic_form_bounds.Lie (g + r), (𝔥 : Set (matrix_over (g + r) ℚ)) = ρ '' U := ⟨⟨U.map ρ, by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨_, s x hx y hy, P.commutator_x x y⟩⟩, rfl⟩
    obtain ⟨T, -, h⟩ := (good_dim 𝔥 U e).1 μ m
    have le : pair_well_formed g 𝔲 ≤ 𝔥 := fun A v => e.ge (Set.image_mono u (u0.le v))
    exact ⟨𝔥, T, h, le, e2 𝔥 U e T h le⟩
  · rintro ⟨𝔥, T, h, u, rfl⟩
    have e := imaginary_part_real_matrix_bilinear 𝔥 h.2.1 (𝔥.toSubmodule.comap ρ) fun _ => Iff.rfl
    exact ⟨_, fun x m y m' => show ρ _ ∈ 𝔥 from P.commutator_x x y ▸ 𝔥.lie_mem m m', fun x m => u ((P.u.2 x).1 m),
      ((good_dim 𝔥 _ e).2 T h).imp fun _ v => v.1, (e2 𝔥 _ e T h u).symm⟩

end automorphic_transfer_framework.analytic_matrix_symplectic.Eq
