module
public import Proofs.poly_eval_transcendence
public import Proofs.polynomial_lifting_pointwise
public import Proofs.weight_ring_hom_compat

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace admissible_family_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type} (V : admissible_family_structure s d Ω)

theorem valuation_property_of_X_at_o (o : Ω) : (V.X o).bounded_generation_structure (V.J o) (V.e o) := (V.admissible o).tobounded_generation_structure

theorem spec_map_zero_factorization : ∃ G : s.σ.Γ → V.admissible_family_coefficient_space[X][Y], (∀ c, (G c).Monic ∧ poly_degree_le s.σ.degree_param_map_ring_hom_group (G c)) ∧
    ∀ c o, (G c).map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)) = (V.C o).G c := by
  choose G hG using fun c => existence_monic_polynomial_family (X := V.X) (J := V.J) (e := V.e) (la := V.clamped_quantized_step c)
    s.σ.two_le V.valuation_property_of_X_at_o (fun o => ⟨_, (V.C o).affine_open_contains_evaluation_range c⟩)
  exact ⟨G, fun c => ⟨(hG c).1, (hG c).2.1⟩,
    fun c o => ((hG c).2.2 o).poly_c_g_satisfies_condition.unique_2 ((V.C o).affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition⟩

theorem unique_threshold_index : ∃ t : ∀ o, (V.X o).F, (∀ o, t o ≠ 0) ∧ ∀ c j,
    bounded_section_structure V.X V.J V.e (V.clamped_quantized_step s.σ.base_point_of_sigma) 4 fun o => t o • triple_weighted_sum_linear_recurrence_and_polynomial_bounds (V.e o) (V.clamped_quantized_step c) j := by
  obtain ⟨t, ht, hb⟩ := scaling_to_bounded_sections (la := V.clamped_quantized_step (s.σ.base 0)) (la' := V.clamped_quantized_step (s.σ.base 1))
    s.σ.two_le V.valuation_property_of_X_at_o
    (fun o => ⟨_, _, (V.C o).affine_open_contains_evaluation_range _, (V.C o).affine_open_contains_evaluation_range _, (V.C o).covers⟩)
  refine ⟨t, ht, fun c j => ⟨fun o => ?_, ?_⟩⟩
  · refine Submodule.smul_mem _ _ ?_
    simp only [triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ ((V.valuation_property_of_X_at_o o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
  · have e : (fun o => t o • triple_weighted_sum_linear_recurrence_and_polynomial_bounds (V.e o) (V.clamped_quantized_step c) j /
        dual_derivation (V.X o).F (V.X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (V.e o) (V.clamped_quantized_step s.σ.base_point_of_sigma))) ^ 4) =
        ∑ a, ((V.clamped_quantized_step c j a : ℕ) : ∀ o, (V.X o).K) * fun o => t o • V.e o a /
          dual_derivation (V.X o).F (V.X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (V.e o) (V.clamped_quantized_step s.σ.base_point_of_sigma))) ^ 4 := by
      funext o
      simp only [triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds, Finset.smul_sum, Finset.sum_div, Finset.sum_apply, Pi.mul_apply,
        Pi.natCast_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [← mul_smul_comm, mul_div_assoc]
    rw [e]
    exact Subring.sum_mem _ fun a _ => Subring.mul_mem _ (natCast_mem _ _) (hb a).bounded

theorem polynomial_approximation_with_degree_bound {G : s.σ.Γ → V.admissible_family_coefficient_space[X][Y]} (hG : ∀ c o, (G c).map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)) = (V.C o).G c)
    {k : ℕ} (hk : 0 < k) {w : ∀ o, (V.X o).K} (hw : bounded_section_structure V.X V.J V.e (V.clamped_quantized_step s.σ.base_point_of_sigma) k w) :
    ∃ N : V.admissible_family_coefficient_space[X][Y], poly_degree_le (k * s.σ.degree_param_map_ring_hom_group ^ 2) N ∧ ∀ o,
      (V.X o).auxiliary_polynomial_structure_diophantine_approximation_bounds_5 ((V.C o).eval_at_gamma s.σ.base_point_of_sigma) ((V.C o).eval2_at_gamma s.σ.base_point_of_sigma) ((V.C o).G s.σ.base_point_of_sigma)
        k (w o) (N.map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o))) := by
  obtain ⟨N, -, hN, hN'⟩ := hw.bounded_section_degree_bound s.σ.two_le V.valuation_property_of_X_at_o (fun o => ⟨_, (V.C o).affine_open_contains_evaluation_range _⟩)
    (G' := G s.σ.base_point_of_sigma) (fun o => by rw [hG]; exact (V.C o).affine_open_contains_evaluation_range _) hk
  refine ⟨N, hN, fun o => ?_⟩
  have := hN' o
  rwa [hG] at this

theorem compatibility_of_pi_and_coefficients {π : V.admissible_family_coefficient_space[X]} (hπ : ∀ o, π.map (V.gen_element_of_index_schanuel_main_existence o) = (V.C o).π) {a : Fin s.β.r → V.admissible_family_coefficient_space}
    (ha : ∀ o i, V.gen_element_of_index_schanuel_main_existence o (a i) = (V.C o).a i) :
    tower_data_linear_recurrence_and_polynomial_bounds.separated_polynomial_condition (fun o => (algebraMap (V.X o).F (V.X o).convex_closure).comp (V.gen_element_of_index_schanuel_main_existence o))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).eval_at_gamma s.σ.base_point_of_sigma)) π a := by
  intro o
  have homogeneous_form_eval_diophantine_approximation_main_2 : aeval (algebraMap (V.X o).K (V.X o).L ((V.C o).eval_at_gamma s.σ.base_point_of_sigma))
      (π.map ((algebraMap (V.X o).F (V.X o).convex_closure).comp (V.gen_element_of_index_schanuel_main_existence o))) =
      algebraMap (V.X o).K (V.X o).L (aeval ((V.C o).eval_at_gamma s.σ.base_point_of_sigma) (V.C o).π) := by
    rw [← Polynomial.map_map, hπ, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hai : ∀ i, ((algebraMap (V.X o).F (V.X o).convex_closure).comp (V.gen_element_of_index_schanuel_main_existence o)) (a i) =
      algebraMap (V.X o).F (V.X o).convex_closure ((V.C o).a i) := fun i => by rw [RingHom.comp_apply, ha]
  refine ⟨fun i j hij => (V.C o).injective ((algebraMap (V.X o).F (V.X o).convex_closure).injective (by
    simpa only [hai] using hij)), fun P hP kernel_nonzero => ?_⟩
  rw [homogeneous_form_eval_diophantine_approximation_main_2] at kernel_nonzero ⊢
  exact (V.C o).branch _ rfl P hP fun i => by rw [← hai]; exact kernel_nonzero i

theorem derivative_divisibility_result (b : coefficient_data s V.admissible_family_coefficient_space)
    (hG : ∀ c o, (b.eqn_poly c).map (mapRingHom (V.gen_element_of_index_schanuel_main_existence o)) = (V.C o).G c)
    (hπ : ∀ o, (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi b.branch).map (V.gen_element_of_index_schanuel_main_existence o) = (V.C o).π)
    (commutator_in_r : tower_data_linear_recurrence_and_polynomial_bounds.tower_solution b.branch b.core) (η : s.extended_vertex_type) :
    ∃ (U : V.admissible_family_coefficient_space[X][Y]) (D : V.admissible_family_coefficient_space[X]), (∀ o, D.map (V.gen_element_of_index_schanuel_main_existence o) ≠ 0) ∧ b.eqn_poly (s.vertex_projection η) ∣
      U * (derivative (b.eqn_poly (s.vertex_projection η)) ^ s.σ.degree_param_map_ring_hom_group * Polynomial.C (derivative (b.branch_polynomial_map η))) -
        Polynomial.C (D.comp (b.shifted_branch_polynomial η)) := by
  have hρ : b.aux_diameter_fn η * b.branch_inverse_value η = 1 := by
    rcases η with c | v
    · simp [coefficient_data.aux_diameter_fn, coefficient_data.branch_inverse_value]
    · exact commutator_in_r.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.degree_param_map_ring_hom_group := lt_of_lt_of_le (by norm_num) s.σ.sigma_field_degree_at_least_eight
  refine bounded_subring_linear_recurrence_and_polynomial_bounds.exists_divisibility_factorization (x := fun o => (V.C o).eval_at_gamma (s.vertex_projection η))
    (y := fun o => (V.C o).eval2_at_gamma (s.vertex_projection η)) hn (s.weight_positive_linear_recurrence_and_polynomial_bounds η) (b.core_satisfies_condition _)
    (fun o => by rw [hG]; exact ((V.C o).affine_open_contains_evaluation_range _).poly_c_g_satisfies_condition) (b.branch_satisfies_condition η) hρ _ fun o => ?_
  have hP := ((V.C o).affine_open_contains_evaluation_range (s.vertex_projection η)).map_ne_zero_2.2.1
  rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hG, map_mul, map_pow, Polynomial.map_C,
    aevalAeval_C]
  refine mul_ne_zero (pow_ne_zero _ hP) ?_
  rcases η with c | v
  · simp [coefficient_data.branch_polynomial_map]
  · have branch_map_eval : (b.branch_polynomial_map (.inr v)).map (V.gen_element_of_index_schanuel_main_existence o) = (V.C o).π := hπ o
    rw [coe_mapRingHom, ← derivative_map, branch_map_eval]
    intro h0
    have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
      (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
    have hD : derivative (V.C o).π = 0 :=
      transcendental_iff.1 ((V.C o).transcendental_element_perturbed_var_map_bounds s.σ.base_point_of_sigma) _ h0
    have := derivative_eq_zero.1 hD
    have := s.β.d_pos
    omega

end admissible_family_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
