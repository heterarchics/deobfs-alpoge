module
public import Proofs.valuation_polynomial_approx
public import Proofs.height_composition_algebra_map
public import Proofs.injective_avoidance_core

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace admissible_family_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type} (V : admissible_family_structure s d Ω)

abbrev composed_algebra_map_ring_hom (o : Ω) : V.admissible_family_coefficient_space →+* (V.X o).convex_closure :=
  (algebraMap (V.X o).F (V.X o).convex_closure).comp (V.gen_element_of_index_schanuel_main_existence o)

theorem polynomial_map_composition (o : Ω) (p : V.admissible_family_coefficient_space[X][Y]) :
    p.map (mapRingHom (V.composed_algebra_map_ring_hom o)) =
      (p.map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).convex_closure)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

end admissible_family_structure

namespace reduced_family_structure

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type}

theorem core_existence_with_valuation_data (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (V : reduced_family_structure hT s d Ω) :
    ∃ (x : s.σ.constraint_type_map_ring_hom_group → V.admissible_family_coefficient_space) (y : s.β.tower_index → V.admissible_family_coefficient_space)
      (morphism_data_spectral_diophantine_framework : ∀ k : valuation_subring_structure s.σ.g, Fin (fiber_dim_formula s.σ.g k.1) → bounded_degree_index (k.1 * s.σ.degree_param_map_ring_hom_group ^ 2) → V.admissible_family_coefficient_space)
      (t : ∀ o, (V.X o).F) (W : s.σ.poly_degree_bound_structure → ∀ o, (V.X o).K),
      hyperbolic_graph_data.Core x ∧ tower_data_linear_recurrence_and_polynomial_bounds.tower_solution y x ∧ (∀ k, hyperbolic_graph_data.modular_pairing_condition x (fun a => s.basis ⟨k, a⟩) (morphism_data_spectral_diophantine_framework k)) ∧
      (∀ c o, (hyperbolic_graph_data.eqn_poly x c).map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)) = (V.C o).G c) ∧
      (∀ o, (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi y).map (V.gen_element_of_index_schanuel_main_existence o) = (V.C o).π) ∧
      (∀ o i, V.gen_element_of_index_schanuel_main_existence o (tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map y i) = (V.C o).a i) ∧ (∀ o, t o ≠ 0) ∧
      (∀ o i, W (s.basis i) o = V.f o i) ∧ (∀ o c j, W (s.σ.s c j) o = t o • triple_weighted_sum_linear_recurrence_and_polynomial_bounds (V.e o) (V.clamped_quantized_step c) j) ∧
      ∀ o c u, u ∉ Set.range s.β.index_to_element_map →
        aevalAeval ((V.C o).eval_at_gamma c) ((V.C o).eval2_at_gamma c) ((hyperbolic_graph_data.index_zero_index_type_constructors_3 x c u).map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o))) *
          dual_derivation (V.X o).F (V.X o).x ((V.C o).eval_at_gamma c) ^ s.σ.wt u =
        W u o * (V.C o).jensen_bihomomorphism c ^ (s.σ.wt u * s.σ.degree_param_map_ring_hom_group) := by
  classical
  obtain ⟨G, -, h_order_monotone⟩ := V.spec_map_zero_factorization
  obtain ⟨t, height_of_finite_family_nonneg, product_valuation_bound_relation_valuation_construction⟩ := V.unique_threshold_index
  choose star_direction_dichotomy h_n_ne_zero using fun multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : s.σ.Γ × Fin 3 => V.polynomial_approximation_with_degree_bound h_order_monotone (by norm_num : 0 < 4) (product_valuation_bound_relation_valuation_construction multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.1 multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.2)
  choose frobenius_element h_sc_reaches using fun i : fiber_index_type s.σ.g =>
    V.polynomial_approximation_with_degree_bound h_order_monotone (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1) (V.bounded i)
  have hinj : Function.Injective (Sum.elim (fun multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : s.σ.Γ × Fin 3 => s.σ.s multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.1 multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.2) s.basis) := hs.injective
  obtain ⟨W, hW⟩ : ∃ W : s.σ.poly_degree_bound_structure → ∀ o, (V.X o).K, W = Function.extend
      (Sum.elim (fun multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : s.σ.Γ × Fin 3 => s.σ.s multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.1 multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.2) s.basis)
      (Sum.elim (fun multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 o => t o • triple_weighted_sum_linear_recurrence_and_polynomial_bounds (V.e o) (V.clamped_quantized_step multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.1) multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.2) fun i o => V.f o i) 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : s.σ.poly_degree_bound_structure → V.admissible_family_coefficient_space[X][Y], N = Function.extend
      (Sum.elim (fun multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : s.σ.Γ × Fin 3 => s.σ.s multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.1 multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.2) s.basis) (Sum.elim star_direction_dichotomy frobenius_element) 0 := ⟨_, rfl⟩
  have h_bound_99 : ∀ o i, W (s.basis i) o = V.f o i := fun o i => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inr i)) o
  have w_continuous_on : ∀ o c j, W (s.σ.s c j) o = t o • triple_weighted_sum_linear_recurrence_and_polynomial_bounds (V.e o) (V.clamped_quantized_step c) j := fun o c j => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inl (c, j))) o
  have h_size_component_2 : ∀ u, poly_degree_le (s.σ.wt u * s.σ.degree_param_map_ring_hom_group ^ 2) (N u) ∧ ∀ o, W u o ∈ (V.X o).core_K_indexed (s.σ.wt u) ∧
      (V.X o).auxiliary_polynomial_structure_diophantine_approximation_bounds_5 ((V.C o).eval_at_gamma s.σ.base_point_of_sigma) ((V.C o).eval2_at_gamma s.σ.base_point_of_sigma)
        ((V.C o).G s.σ.base_point_of_sigma) (s.σ.wt u) (W u o) ((N u).map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o))) := by
    intro u
    by_cases hu : ∃ z, Sum.elim (fun multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : s.σ.Γ × Fin 3 => s.σ.s multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.1 multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.2) s.basis z = u
    · obtain ⟨z, rfl⟩ := hu
      rw [hW, hN, hinj.extend_apply, hinj.extend_apply]
      rcases z with ⟨c, j⟩ | i
      · simp only [Sum.elim_inl, s.σ.weight_eq_four]
        exact ⟨(h_n_ne_zero (c, j)).1, fun o => ⟨(product_valuation_bound_relation_valuation_construction c j).mem o, (h_n_ne_zero (c, j)).2 o⟩⟩
      · simp only [Sum.elim_inr, s.wt_basis_eq_index]
        exact ⟨(h_sc_reaches i).1, fun o => ⟨(V.bounded i).mem o, (h_sc_reaches i).2 o⟩⟩
    · rw [hW, hN, Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
      refine ⟨fun i j h => absurd (by simp) h, fun o => ⟨zero_mem _, ⟨by simp, fun i j h => absurd (by simp) h,
        by simp⟩⟩⟩
  have hat := fun o => (V.C o).finite_cover_decomposition (height_of_finite_family_nonneg o) (fun u => ((h_size_component_2 u).2 o).1) (fun u => ((h_size_component_2 u).2 o).2)
    (fun c j => w_continuous_on o c j)
  have h_analytic_6 : s.σ.cone_specialization_condition V.composed_algebra_map_ring_hom (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).eval_at_gamma s.σ.base_point_of_sigma))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).eval2_at_gamma s.σ.base_point_of_sigma)) G N := by
    intro o
    simp only [V.polynomial_map_composition, h_order_monotone]
    exact (hat o).1
  have hB : has_effective_solution_property V.composed_algebra_map_ring_hom := height_composition_with_algebra_map (fun o => (V.X o).F) V.J (fun o => (V.X o).convex_closure)
  obtain ⟨π, -, hπ⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.exists_polynomial_lift (fun o => (V.C o).π) s.β.d (fun o => (V.C o).monic.2)
    V.aeval_mem_iff_coeff_mem
  have h_degree_le_3 : coeff_one_and_degree_le s.β.d π := bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective.degree_le_bounded_by_family fun o => by
    rw [hπ o]; exact (V.C o).monic
  have h_witness_117 := V.compatibility_of_pi_and_coefficients hπ (a := fun i => ⟨fun o => (V.C o).a i, V.scaled_element_in_ring i⟩) fun o i => rfl
  obtain ⟨x, y, construction_bound, h_branch, h_separation_5, hnum, coefficients_realizable_as_mvpolynomials, complex_sign_to_zmod2, h_remaining_10⟩ :=
    tower_data_linear_recurrence_and_polynomial_bounds.core_extension_existence s.β hs.cubic_growth_dominance hs.exists_independent_single_family h_analytic_6 hB (fun u => (h_size_component_2 u).1) h_degree_le_3.1 h_degree_le_3.2 h_witness_117
  have hbasis : ∀ i, s.basis i ∉ Set.range s.β.index_to_element_map := fun i ⟨l, hl⟩ => hs.ne l i hl
  have cone_witt_cond : ∀ c j, s.σ.s c j ∉ Set.range s.β.index_to_element_map := fun c j ⟨l, hl⟩ => hs.exists_independent_single_family.ne c j l hl
  have hind : ∀ k : valuation_subring_structure s.σ.g, ∃ L : Fin (fiber_dim_formula s.σ.g k.1) → bounded_degree_index (k.1 * s.σ.degree_param_map_ring_hom_group ^ 2) → V.admissible_family_coefficient_space,
      hyperbolic_graph_data.modular_pairing_condition x (fun a => s.basis ⟨k, a⟩) L := by
    intro k
    refine h_remaining_10.existence_of_linear_independent_family hB (fun a => s.wt_basis_eq_index ⟨k, a⟩) le_rfl fun o => ?_
    have hδ := left_ne_zero_of_mul_eq_one ((V.C o).derivative_inverse_identity s.σ.base_point_of_sigma)
    have hli := linear_independent_preserved_under_algebraMap (V.X o).convex_closure (V.X o).L
      (V.reduced o k).linearIndependent
    have e : ∀ a, s.σ.cone_evaluation_at_point V.composed_algebra_map_ring_hom
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).eval_at_gamma s.σ.base_point_of_sigma))
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).eval2_at_gamma s.σ.base_point_of_sigma)) (hyperbolic_graph_data.eqn_poly x) o k.1
        (hyperbolic_graph_data.num_poly_base x (s.basis ⟨k, a⟩)) = algebraMap (V.X o).K (V.X o).L (V.f o ⟨k, a⟩) *
          dual_derivation (V.X o).convex_closure (algebraMap (V.X o).K (V.X o).L ((V.C o).eval_at_gamma s.σ.base_point_of_sigma))
            (algebraMap (V.X o).K (V.X o).L (V.X o).x) ^ k.1 := by
      intro a
      have hN' := ((h_size_component_2 (s.basis ⟨k, a⟩)).2 o).2
      rw [s.wt_basis_eq_index, h_bound_99] at hN'
      simp only [hyperbolic_graph_data.cone_evaluation_at_point, hyperbolic_graph_data.specialized_aeval_ratio]
      rw [hnum _ (hbasis _), h_separation_5, V.polynomial_map_composition, V.polynomial_map_composition, h_order_monotone]
      exact (V.C o).evaluation_identity_under_extension _ hN'
    simp only [e]
    exact hli.map' (LinearMap.mulRight (V.X o).convex_closure _)
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (pow_ne_zero _ hδ)))
  choose morphism_data_spectral_diophantine_framework spectral_diophantine_witness using hind
  have h_valuation_data : ∀ o c u, u ∉ Set.range s.β.index_to_element_map →
      aevalAeval ((V.C o).eval_at_gamma c) ((V.C o).eval2_at_gamma c) ((hyperbolic_graph_data.index_zero_index_type_constructors_3 x c u).map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o))) *
        dual_derivation (V.X o).F (V.X o).x ((V.C o).eval_at_gamma c) ^ s.σ.wt u =
      W u o * (V.C o).jensen_bihomomorphism c ^ (s.σ.wt u * s.σ.degree_param_map_ring_hom_group) := by
    intro o c u hu
    have e1 : ∀ c, hyperbolic_graph_data.eqn_poly (fun l => V.composed_algebra_map_ring_hom o (x l)) c =
        ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).convex_closure)) := fun c => by
      rw [hyperbolic_graph_data.poly_c_map_ring_hom, h_separation_5, V.polynomial_map_composition, h_order_monotone]
    have e2 : ∀ u, u ∉ Set.range s.β.index_to_element_map → hyperbolic_graph_data.num_poly_base (fun l => V.composed_algebra_map_ring_hom o (x l)) u =
        ((N u).map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).convex_closure)) :=
      fun u hu => by rw [hyperbolic_graph_data.num_poly_base, hyperbolic_graph_data.poly_cs_map_ring_hom, ← hyperbolic_graph_data.num_poly_base, hnum u hu, V.polynomial_map_composition]
    have h_finrank_sum_eq : hyperbolic_graph_data.eqn_poly (fun l => V.composed_algebra_map_ring_hom o (x l)) =
        fun c => (hyperbolic_graph_data.eqn_poly x c).map (mapRingHom (V.composed_algebra_map_ring_hom o)) :=
      funext fun c => hyperbolic_graph_data.poly_c_map_ring_hom _ _ _
    have finrank_dual_sum : hyperbolic_graph_data.num_poly_base (fun l => V.composed_algebra_map_ring_hom o (x l)) =
        fun u => (hyperbolic_graph_data.num_poly_base x u).map (mapRingHom (V.composed_algebra_map_ring_hom o)) :=
      funext fun u => hyperbolic_graph_data.poly_cs_map_ring_hom _ _ _ _
    have hA := h_remaining_10 o
    rw [← h_finrank_sum_eq, ← finrank_dual_sum] at hA
    have h_core_implies_map := (construction_bound.map (V.composed_algebra_map_ring_hom o)).core_implies_map_ring_hom_group hA
    have hcs : ∀ c, s.σ.triple_section_aeval_ratio (algebraMap (V.X o).K (V.X o).L ((V.C o).eval_at_gamma s.σ.base_point_of_sigma))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).eval2_at_gamma s.σ.base_point_of_sigma))
        (hyperbolic_graph_data.eqn_poly (fun l => V.composed_algebra_map_ring_hom o (x l))) (hyperbolic_graph_data.num_poly_base (fun l => V.composed_algebra_map_ring_hom o (x l))) c =
        s.σ.triple_section_aeval_ratio (algebraMap (V.X o).K (V.X o).L ((V.C o).eval_at_gamma s.σ.base_point_of_sigma))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).eval2_at_gamma s.σ.base_point_of_sigma))
        (fun c => ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).convex_closure)))
        (fun u => ((N u).map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).convex_closure))) c :=
      fun c => funext fun j => by
        simp only [hyperbolic_graph_data.triple_section_aeval_ratio, hyperbolic_graph_data.specialized_aeval_ratio]
        rw [e1, e2 _ (cone_witt_cond c j)]
    refine (V.C o).aeval_monomial_weight_identity h_core_implies_map e1 (fun c => ?_) (fun c => ?_) (e2 u hu) ((h_size_component_2 u).2 o).2 c
      (by rw [hyperbolic_graph_data.poly_cs_map_ring_hom, V.polynomial_map_composition])
    · simp only [hyperbolic_graph_data.eval_at_gamma]
      rw [hcs]
      exact (hat o).2.1 c
    · simp only [hyperbolic_graph_data.eval2_at_gamma]
      rw [hcs]
      exact (hat o).2.2 c
  exact ⟨x, y, morphism_data_spectral_diophantine_framework, t, W, construction_bound, h_branch, spectral_diophantine_witness, fun c o => by rw [h_separation_5, h_order_monotone], fun o => by rw [coefficients_realizable_as_mvpolynomials, hπ],
    fun o i => by rw [complex_sign_to_zmod2]; rfl, height_of_finite_family_nonneg, h_bound_99, w_continuous_on, h_valuation_data⟩

end reduced_family_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
