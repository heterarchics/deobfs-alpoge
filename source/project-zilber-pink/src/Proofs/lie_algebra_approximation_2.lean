import Proofs.lie_algebra_approximation
import Proofs.block_matrix_assembly
import Proofs.valuation_frobenius_approx
set_option autoImplicit false
noncomputable section

section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem matrix_in_span_bounded_integer {A : matrix_over (g + r) ℚ} (h : is_block_upper_triangular A) :
    A ∈ Submodule.span ℚ {x | is_block_upper_triangular x ∧ ∃ B : matrix_over (g + r) ℤ, (∀ i j, |B i j| ≤ 2) ∧ omega_is_good B = x} := by
  obtain ⟨h1, c, h2⟩ := h
  let W : matrix_over (g + r) ℤ := diagonal (Sum.elim 1 (-1))
  have w_of_EE_identity : anti_commutes_with_J (omega_is_good W) := by
    ext (i | i) (j | j) <;> simp [W, omega_is_good, J, diagonal_map, one_apply] <;> split_ifs <;> simp
  have w_of_WEx_identity : ∀ j, omega_is_good W *ᵥ low ℚ g j = low ℚ g j := fun j => by simp [W, omega_is_good, low, diagonal_map]
  have W_cubed_zero : ∀ i j, |W i j| ≤ 2 := by
    rintro (i | i) (j | j) <;> simp only [W, diagonal_apply] <;> split_ifs <;> simp
  have flat_up_to_order := J_squared (Fin (g + r)) ℚ
  have eval_nonvanishing : omega_is_good (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by ext (i | i) (j | j) <;> simp [omega_is_good, J, one_apply]
  obtain ⟨s, hs⟩ : ∃ s, J (Fin (g + r)) ℚ * (A - c • omega_is_good W) = s := ⟨_, rfl⟩
  have s1 : sᵀ = s := by
    rw [← hs, transpose_mul, J_transpose, transpose_sub, transpose_smul, mul_neg, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left w_of_EE_identity]
    module
  have s2 : ∀ p j, s p (.inl (Fin.natAdd g j)) = 0 := fun p j => by
    have : s *ᵥ low ℚ g j = 0 := by rw [← hs, ← mulVec_mulVec, sub_mulVec, smul_mulVec, h2, w_of_WEx_identity, sub_self, mulVec_zero]
    rw [low, mulVec_single_one] at this
    exact congrFun this p
  have e1 : s = ∑ p, ∑ q, s p q • single p q (1 : ℚ) := (matrix_eq_sum_single s).trans (by simp)
  have e : s + s = ∑ p, ∑ q, s p q • (single p q (1 : ℚ) + single q p 1) := by
    have e2 := congrArg transpose e1
    simp only [transpose_sum, transpose_smul, transpose_single, s1] at e2
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← e1, ← e2]
  have eA : A = c • omega_is_good W + (-2⁻¹ : ℚ) • (J (Fin (g + r)) ℚ * (s + s)) := by
    rw [← hs, mul_add, ← mul_assoc, flat_up_to_order, neg_mul, one_mul]; module
  rw [eA, e, Finset.mul_sum]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨w_of_EE_identity, 1, fun j => by rw [w_of_WEx_identity, one_smul]⟩, W, W_cubed_zero, rfl⟩))
    (Submodule.smul_mem _ _ (sum_mem fun p _ => ?_))
  rw [Finset.mul_sum]
  refine sum_mem fun q _ => ?_
  rw [mul_smul_comm]
  by_cases z : s p q = 0
  · rw [z, zero_smul]; exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨?_, 0, fun j => ?_⟩,
    J (Fin (g + r)) ℤ * (single p q 1 + single q p 1), fun a b => ?_, ?_⟩)
  · unfold anti_commutes_with_J
    rw [transpose_mul, J_transpose, transpose_add, transpose_single, transpose_single, add_comm (single q p _), mul_assoc,
      neg_mul, flat_up_to_order, ← mul_assoc, flat_up_to_order]
    simp
  · have a : q ≠ .inl (Fin.natAdd g j) := fun e => z (e ▸ s2 p j)
    have b : p ≠ .inl (Fin.natAdd g j) := fun e => z ((congrFun (congrFun s1 p) q).symm.trans (e ▸ s2 q j))
    have z0 : (single p q (1 : ℚ) + single q p 1) *ᵥ low ℚ g j = 0 := by
      rw [low, mulVec_single_one]
      funext x
      simp [single_apply, a, b]
    rw [← mulVec_mulVec, zero_smul, z0, mulVec_zero]
  · have k : ∀ p q, |(J (Fin (g + r)) ℤ * single p q (1 : ℤ) : matrix_over (g + r) ℤ) a b| ≤ 1 := fun p q => by
      by_cases e : b = q
      · rw [e, mul_single_apply_same, mul_one]
        rcases a with a | a <;> rcases p with p | p <;> simp [J, one_apply] <;> split_ifs <;> simp
      · simp [e]
    rw [mul_add, Matrix.add_apply]
    linarith [abs_add_le ((J (Fin (g + r)) ℤ * single p q (1 : ℤ) : matrix_over (g + r) ℤ) a b)
      ((J (Fin (g + r)) ℤ * single q p (1 : ℤ) : matrix_over (g + r) ℤ) a b), k p q, k q p]
  · rw [show omega_is_good (J (Fin (g + r)) ℤ * (single p q 1 + single q p 1)) = omega_is_good (J (Fin (g + r)) ℤ) *
      omega_is_good (single p q 1 + single q p 1) from Matrix.map_mul (f := Int.castRingHom ℚ), eval_nonvanishing]
    congr 1
    ext x y
    simp [omega_is_good, single_apply, apply_ite (Int.cast : ℤ → ℚ)]
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G in
theorem q_selfadjoint_factorization (l : symplectic_orbit_axioms_bundle) (g r : ℕ) : ∃ 𝔥 : Lie ((g + g) + (r + r)), spectral_gap_data 𝔥 2 ∧ (∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals T T)) ∧
    ∀ S ∈ extended_siegel_domain g r, ∀ S' ∈ extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals S S') → S' ∈ theta_series_lie_algebra.shifted_set ⊥ S := by
  obtain ⟨𝔭, p1, p2⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  let d : matrix_over (g + r) ℚ →ₗ[ℚ] matrix_over ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun a => block_diag fun _ => a, fun a b => block_matrix_ext fun s t => by simp only [block_add, block_diag_extract]; split_ifs <;> simp⟩,
      fun c a => block_matrix_ext fun s t => by simp only [block_smul, block_diag_extract]; split_ifs <;> simp⟩
  have good_dim : ∀ a b, d (a * b) = d a * d b := fun a b => block_matrix_ext fun s t => by
    change block_extract_lower_right s t (block_diag fun _ => a * b) = block_extract_lower_right s t ((block_diag fun _ => a) * block_diag fun _ => b)
    rw [block_diag_mul_left, block_diag_extract, block_diag_extract]; split_ifs <;> simp
  have gb : ∀ {S S' : triplet_structure (g + r)}, S ∈ extended_siegel_domain g r → S' ∈ extended_siegel_domain g r →
      combine_integrals S S' ∈ extended_siegel_domain _ _ ∧ to_onnf_abbrev (combine_integrals S S') = block_diag fun j => cond j (to_onnf_abbrev S') (to_onnf_abbrev S) := fun x y =>
    ⟨((l.pair_product_compat _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((l.pair_product_compat _ r _ r).1 _ _).2.2 (((l.pair_product_compat _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  refine ⟨lie_subalgebra_of_predicate (fun A => ∃ a ∈ 𝔭, A = d a) ⟨0, zero_mem _, (map_zero d).symm⟩
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (map_add d a b).symm⟩)
    (by rintro c _ ⟨a, h, rfl⟩; exact ⟨_, 𝔭.smul_mem c h, (map_smul d c a).symm⟩)
    (by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨a * b - b * a, 𝔭.lie_mem h k, by rw [map_sub, good_dim, good_dim]⟩),
    ⟨1, identity_satisfies_galois_action_height_bounds, ?_⟩, fun T hT => ⟨(gb hT hT).1, ?_, lie_complex_extension_criterion.2 fun f => ?_⟩, fun S hS S' hS' h => ⟨hS', lie_complex_extension_criterion.2 fun f => ?_⟩⟩
  · rintro _ ⟨a, h, rfl⟩
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap d _)).2 ?_ (matrix_in_span_bounded_integer ((p1 a).1 h)))
    rintro _ ⟨h1, B, h2, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.subset_span ?_)
    refine ⟨⟨_, (p1 _).2 h1, rfl⟩, block_diag fun _ => B, fun x y => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (G.grid_pair g r).surjective x
      obtain ⟨y, rfl⟩ := (G.grid_pair g r).surjective y
      have k : ∀ s t x y, |block_diag (fun _ => B) (block_index_injection s x) (block_index_injection t y)| ≤ (2 : ℕ) := fun s t x y => by
        rw [show block_diag (fun _ => B) (block_index_injection s x) (block_index_injection t y) = _ from congrFun (congrFun (block_diag_extract s t fun _ => B) x) y]
        split_ifs
        exacts [h2 x y, by simp]
      rcases x with x | x <;> rcases y with y | y
      exacts [k false false x y, k false true x y, k true false x y, k true true x y]
    · rw [_root_.inv_one, show omega_is_good (1 : multiplicative_submultiplicative ((g + g) + (r + r))).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
        one_mul, mul_one]
      exact graded_pair_map _ Int.cast_zero _
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨c, hc⟩ := G.iff_decomposition.1 ((p1 a).1 h)
    exact (G.iff_decomposition (g := g + g) (r := r + r)).2 ⟨c, block_diag_is_scalar_of_components (A := fun _ => a) fun _ => hc⟩
  · rw [(gb hT hT).2, graded_pair_map _ (map_zero f)]
    exact ⟨_, lie_complex_extension_criterion.1 (p2 T hT).1.2.2 f, rfl⟩
  · obtain ⟨a, -, e⟩ := lie_complex_extension_criterion.1 h.2.2 f
    rw [(gb hS hS').2, graded_pair_map _ (map_zero f)] at e
    have k : ∀ s, (cond s (to_onnf_abbrev S') (to_onnf_abbrev S)).map f = a := fun s =>
      ((block_diag_extract s s _).trans (if_pos rfl)).symm.trans ((congrArg (block_extract_lower_right s s) e).trans ((block_diag_extract s s fun _ => a).trans (if_pos rfl)))
    rw [Matrix.map_sub _ (map_sub f), show (to_onnf_abbrev S').map f = a from k true, show (to_onnf_abbrev S).map f = a from k false, sub_self]
    exact zero_mem _
theorem uniform_bound_existence_valuation_equivalence_asymptotics (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (g r : ℕ) : ∃ N : ℕ, N = 2 ∧ ∀ (𝔲 : Sub r) (γ : multiplicative_submultiplicative (g + r)) (X : ℝ), fixes_low_vectors γ →
    N ≤ X → ∀ T ∈ extended_siegel_domain g r, lie_algebra_approximation_property 𝔲 X T (multiplicative_action_instance γ.1 T) := by
  obtain ⟨𝔥, hN, a0, hh⟩ := q_selfadjoint_factorization l g r
  refine ⟨2, rfl, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.pair_product_compat g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [gl_rep_one] at d2
  obtain ⟨witness_lie, matrix_conjugate⟩ := exists_equivariant_conjugate (g := g + g) (r := r + r) dominates_via δ 𝔥
  obtain ⟨s1, -, cancellation_mod_three⟩ := approx_trace_zero dominates_via l d1 matrix_conjugate
  refine ⟨witness_lie, 2, hX, d2 T hT T hT ▸ (cancellation_mod_three _ (a0 T hT).1).2.1 (a0 T hT), s1 2 hN, fun T₀ h₀ T'' h1 h => ?_⟩
  have i := units_inv l hγ
  have m := group_action_preserves_subset dominates_via l i h1
  have e := action_inv_right dominates_via l i h1
  rw [inv_inv] at e
  generalize multiplicative_action_instance γ⁻¹.1 T'' = S' at m e
  subst e
  have b := ((approx_trace_zero dominates_via l (units_inv l d1) (divisibility_symmetry δ matrix_conjugate)).2.2 _ h.1).2.1 h
  rw [← d2 T₀ h₀.1 S' m, action_inv_right dominates_via l d1 (((l.pair_product_compat g r g r).1 _ _).1.2 ⟨h₀.1, m⟩)] at b
  refine ((approx_trace_zero dominates_via l hγ (subalgebra_action_compatibility dominates_via l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨m, ?_⟩)
  rw [← sub_add_sub_cancel _ (to_onnf_abbrev T₀)]
  exact add_mem (orthogonal_antitone bot_le (hh T₀ h₀.1 S' m b).2) (orthogonal_antitone le_sup_right h₀.2)
theorem finite_indexing_existence (g r M : ℕ) : ∃ (m : ℕ) (I : extended_configuration_data g r M m), m = 4 * (Fintype.card (coefficient_sum_type g r M) + 1) ∧
    ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : coefficient_sum_type g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (coefficient_sum_type g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩,
    by rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem ceiling_power_bound_valuation_equivalence_asymptotics {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, a = ⌈A⌉₊ ∧ 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, rfl, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
end
