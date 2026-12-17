module
public import Proofs.admissible_family
public import Proofs.frame_polynomial_bounds
public import Proofs.trace_frame_map_poly
public import Proofs.fiber_subring_polynomial
public import Proofs.minkowski_torsion_module

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type}

private theorem reduced_basis_structure.monotone_in_Q_in_lattice_condition {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : reduced_basis_structure E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    reduced_basis_structure E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  coordinate_norm_upper_bound v c a := (h.coordinate_norm_upper_bound v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem admissible_family_structure.tower_extension_exists (hT : combined_properties_bundle_structure) (V : admissible_family_structure s d Ω) :
    ∃ W : reduced_family_structure hT s d Ω, W.toadmissible_family_structure = V := by
  classical
  have hg := s.σ.two_le
  have hcov : ∀ o, ∃ G G', (V.X o).good_polynomial_condition_diophantine_approximation_bounds_5 (V.e o) (V.clamped_quantized_step (s.σ.base 0)) G ∧
      (V.X o).good_polynomial_condition_diophantine_approximation_bounds_5 (V.e o) (V.clamped_quantized_step (s.σ.base 1)) G' ∧
      (V.X o).locally_factorable (V.e o) (V.clamped_quantized_step (s.σ.base 0)) (V.clamped_quantized_step (s.σ.base 1)) G G' := fun o =>
    ⟨_, _, (V.C o).affine_open_contains_evaluation_range _, (V.C o).affine_open_contains_evaluation_range _, (V.C o).covers⟩
  have hdisc : ∀ o, (1 : ℝ) ≤ ((discr (V.X o).F).natAbs : ℝ) := fun o => by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have nonvanishing_log_representation : ∀ o, Real.log ((discr (V.X o).F).natAbs : ℝ) ≤ 1 * max 1 (V.J o) := fun o => by
    have h1 := (V.X o).degree_le_size
    have h2 := V.size_le o
    simp only [bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system] at h1
    rw [Nat.cast_natAbs, one_mul]
    push_cast
    linarith [le_max_right 1 (V.J o)]
  have key : ∀ k : valuation_subring_structure s.σ.g, ∃ (c : ℕ) (f : ∀ o, Fin (fiber_dim_formula s.σ.g k.1) → (V.X o).K)
      (lam : Ω → Fin (fiber_dim_formula s.σ.g k.1) → ℝ) (C : ℝ),
        (∀ a, bounded_section_structure V.X V.J V.e (V.clamped_quantized_step s.σ.base_point_of_sigma) k.1 fun o => f o a) ∧ ∀ o,
        reduced_basis_structure ((V.X o).core_K_indexed k.1) (((V.C o).build_covering_data hT).closure_system_sublattice ((V.X o).core_K_indexed k.1) k.1)
          (((V.C o).build_covering_data hT).norm s.local_height_error_bound k.1) (c * ((discr (V.X o).F).natAbs : ℝ) ^ c) (f o) (lam o) ∧
        ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * V.J o := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    obtain ⟨b, hb, hbo⟩ := linear_independent_basis_of_bounded_sections hg V.fiber_property_J hcov (k := k.1) (by omega)
    obtain ⟨c, hc⟩ := frame_indexing_data.main_approximation_theorem_linear_recurrence_and_polynomial_bounds (fiber_dim_formula s.σ.g k.1) d
    have h_n_le_d : s.σ.degree_param_map_ring_hom_group * s.β.d * (k.1 * s.auxiliary_degree_sq_plus_r) ≤ s.local_height_error_bound := by
      have hk' : k.1 ≤ 8 * s.σ.degree_param_map_ring_hom_group + 2 := by
        unfold hyperbolic_graph_data.degree_param_map_ring_hom_group
        omega
      have hF : 0 < Fintype.card (extended_fiber_index s.σ.g) := Fintype.card_pos
      unfold graph_data_with_weight_condition.local_height_error_bound graph_data_with_weight_condition.degree_bound_extended_vertex_fiber_types
      calc s.σ.degree_param_map_ring_hom_group * s.β.d * (k.1 * s.auxiliary_degree_sq_plus_r)
          ≤ (s.σ.degree_param_map_ring_hom_group * s.β.d + 1) * ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r) :=
            Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
        _ ≤ Fintype.card (extended_fiber_index s.σ.g) * (s.σ.degree_param_map_ring_hom_group * s.β.d + 1) *
            ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r) := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ hF
    obtain ⟨f, lam, P, -, C, -, h⟩ := hc s.extended_vertex_type _ _ s.local_height_error_bound k.1 Ω (fun o => (V.X o).F)
      (fun o => (V.X o).K) V.J (fun o => (V.C o).build_covering_data hT) (fun o => (V.X o).core_K_indexed k.1) (fun o a => b a o) 1 h_n_le_d
      (fun o => (V.X o).finrank_eq) nonvanishing_log_representation (fun o => (V.C o).filtration_bound hT k.1) (fun o => (hbo o).1)
      (fun o => (hbo o).2) fun c₀ γ _ i => V.frame_product_coeff_in_span hT c₀ hb γ i
    refine ⟨c, f, lam, C, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨(h o).1, fun a => ?_⟩⟩
    · rw [← (h o).1.span_eq]
      exact Submodule.subset_span ⟨a, rfl⟩
    · convert sum_mem fun i (_ : i ∈ Finset.univ) => localized_ring_of_ratios.smul_by_constant_in_ring (P a i) (hb i).bounded using 1
      funext o
      rw [(h o).2.1 a, Finset.sum_div]
      simp [Finset.sum_apply, smul_div_assoc]
    · obtain ⟨h1, h2⟩ := (h o).2.2 a
      exact ⟨h1, by rwa [max_eq_right (V.lam_ge_1 o)] at h2⟩
  choose c f lam C homogeneous_poly_eval_bound_galois_valuation_analytic_structure v_le_bound_expr using key
  refine ⟨{ toadmissible_family_structure := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            ev_join_meet_defect := ∑ k, c k
            lift_to_QD := ∑ k, |C k|
            reduced := fun o k => ?_
            bounded := fun i => homogeneous_poly_eval_bound_galois_valuation_analytic_structure i.1 i.2
            sieve_lambda_positive := fun o i => ((v_le_bound_expr i.1 o).2 i.2).1
            log_lam_le_T := fun o i => ?_ }, rfl⟩
  · have hle : c k ≤ ∑ k, c k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    refine (v_le_bound_expr k o).1.monotone_in_Q_in_lattice_condition ?_ fun v x => frame_indexing_data.norm_nonneg_schneider_lakserman_estimate x
    exact mul_le_mul (by exact_mod_cast hle) (pow_le_pow_right₀ (hdisc o) hle) (by positivity) (by positivity)
  · have hC : C i.1 ≤ ∑ k, |C k| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ i.1))
    exact ((v_le_bound_expr i.1 o).2 i.2).2.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans (V.lam_ge_1 o)))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
