module
public import Proofs.admissible_family
public import Proofs.cross_ratio_discriminant_identity
public import Proofs.trace_frame_map_poly
import Proofs.weight_ring_hom_compat
import Proofs.frame_embedding_norm
import Proofs.frame_integral_closure
import Proofs.finite_place_height_bound_3

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ}

structure hilbert_iancu_auxiliary_data.weight_function_structure {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ}
    (t : hilbert_iancu_auxiliary_data κ N F) (η : Frame F K) (u : κ → K) : Prop where
  eqn : ∀ c, t.χ c = η.charpoly_monomial_sum (u c)
  trace : ∀ γ, t.τ γ = η.trace_polynomial (∏ c, u c ^ (γ c : ℕ))

theorem reduced_family_structure.existence_of_scaled_table {Ω φ : Type} (V : reduced_family_structure hT s d Ω) {b : coefficient_data s V.admissible_family_coefficient_space}
    (hb : ∀ o, (V.C o).ring_aut_extension_structure (V.f o) (b.pair_data_map (V.gen_element_of_index_schanuel_main_existence o))) (sc : φ → extended_fiber_index s.σ.g → V.admissible_family_coefficient_space) :
    ∃ t : table_data s φ V.admissible_family_coefficient_space, t.scale = sc ∧
      (∀ o (c : covering_data_linear_recurrence_and_polynomial_bounds s φ), (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).validity_conditions_ring_homomorphism_compatibility c (b.pair_data_map (V.gen_element_of_index_schanuel_main_existence o))) ∧
      ∀ o f η, ((t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).table f η).weight_function_structure ((V.C o).build_frame η)
        fun c => V.gen_element_of_index_schanuel_main_existence o (sc f c) • (V.C o).scalar_family_evaluation (V.f o) η c := by
  have h_base_param_eq : b.validity_conditions_ring_homomorphism_compatibility :=
    coefficient_data.validity_conditions_ring_homomorphism_compatibility.t_condition_local_global bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective fun o => (hb o).cone_membership_from_bound
  have hn : 0 < s.σ.degree_param_map_ring_hom_group := by have := s.σ.sigma_field_degree_at_least_eight; omega
  have key := fun (f : φ) (η : s.extended_vertex_type) =>
    exists_tower_with_frame_data (F := fun o => (V.X o).F) (K := fun o => (V.X o).K) (J := V.J)
      (x := fun o => (V.C o).eval_at_gamma (s.vertex_projection η)) (y := fun o => (V.C o).eval2_at_gamma (s.vertex_projection η))
      (η := fun o => (V.C o).build_frame η) (D := (8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r) s.degree_bound_extended_vertex_fiber_types hn
      (s.weight_positive_linear_recurrence_and_polynomial_bounds η) (coefficient_data.scaled_branch_condition h_base_param_eq.branch (sc f) η)
      (fun o => by rw [← coefficient_data.map_scaled_eq]; exact (hb o).poly_c_g_satisfies_condition _ η)
      (fun o => by rw [← coefficient_data.map_scaled_eq]; exact (hb o).denom_ne_zero_2 _ η)
      (fun o => by rw [← coefficient_data.map_scaled_eq]; exact ((hb o).of_s_eq_c _ η).symm)
      (fun o c => by
        rw [← coefficient_data.map_scaled_eq, (hb o).eq_sum_products]
        exact ((V.C o).combined_filtration_bound (fun i => (V.bounded i).mem o) η c).smul _)
  choose tb product_valuation_bound_relation_valuation_construction using key
  refine ⟨⟨sc, tb⟩, rfl, fun o c f η _ => ?_, fun o f η => ⟨fun c => ?_, fun γ => ?_⟩⟩
  · change ((tb f η).pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).triple_lattice_condition
      ((b.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).build_frame (fun i => V.gen_element_of_index_schanuel_main_existence o (sc f i)) η) _ _
    rw [coefficient_data.map_scaled_eq]
    exact (product_valuation_bound_relation_valuation_construction f η o).1
  · change ((tb f η).pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).χ c = _
    rw [(product_valuation_bound_relation_valuation_construction f η o).2.1 c, ← coefficient_data.map_scaled_eq, (hb o).eq_sum_products]
  · change ((tb f η).pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).τ γ = _
    rw [(product_valuation_bound_relation_valuation_construction f η o).2.2 γ, ← coefficient_data.map_scaled_eq]
    simp only [(hb o).eq_sum_products]

variable {F K κ : Type} [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype κ] {N : ℕ} {t : hilbert_iancu_auxiliary_data κ N F}
  {η : Frame F K} {u : κ → K}

theorem hilbert_iancu_auxiliary_data.weight_function_structure.entry_le_one (h : t.weight_function_structure η u) {l : HeightOneSpectrum (𝓞 F)}
    (hu : ∀ c, u c ∈ η.finite_place_valuation_ring l) : ∀ z ∈ t.bad_prime_set, FinitePlace.mk l z ≤ 1 := by
  rintro z (hz | hz)
  · obtain ⟨c, nat_log_eval, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    exact (finite_place_mk_le_one_iff_valuation_le_one l _).2 (Frame.integral_extension_poly_coeff_integral (hu c) nat_log_eval.2 nat_log_eval.1)
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    exact (finite_place_mk_le_one_iff_valuation_le_one l _).2
      (Frame.integral_extension_minpoly_integral_coeff (prod_mem fun c _ => pow_mem (hu c) _) i)

theorem hilbert_iancu_auxiliary_data.weight_function_structure.infinite_place_bound_from_frame (h : t.weight_function_structure η u) {v : InfinitePlace F} {B D n : ℕ}
    (hD : ∀ c, η.frame_condition_D D (u c)) (hn : η.frame_degree ≤ n) (hB : n * D ≤ B) (hB' : Fintype.card κ * N * D ≤ B) {M : ℝ}
    (hM : 1 ≤ M) (hu : ∀ c, η.matrix_max_abs_entry v B (u c) ≤ M) :
    ∀ z ∈ t.bad_prime_set, v z ≤ lagrange_coeff_norm_sum B * 2 ^ n * M ^ (n + Fintype.card κ * N) := by
  have hC : (0 : ℝ) ≤ lagrange_coeff_norm_sum B := zero_le_one.trans (lagrange_coeff_norm_sum_ge_one B)
  rintro z (hz | hz)
  · obtain ⟨c, nat_log_eval, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.eqn c]
    refine ((hD c).coeff_bound_two_level ((Nat.mul_le_mul_right D hn).trans hB) nat_log_eval.1 nat_log_eval.2).trans ?_
    have h1 : max 1 (η.matrix_max_abs_entry v B (u c)) ≤ M := max_le hM (hu c)
    have h2 : max 1 (η.matrix_max_abs_entry v B (u c)) ^ η.frame_degree ≤ M ^ (n + Fintype.card κ * N) :=
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) h1 _).trans (pow_le_pow_right₀ hM (by omega))
    have h3 : (2 : ℝ) ^ η.frame_degree ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    gcongr
  · obtain ⟨γ, i, rfl⟩ := Set.mem_iUnion.1 hz
    rw [h.trace γ]
    have hsum : ∑ c, (γ c : ℕ) ≤ Fintype.card κ * N := by
      calc ∑ c, (γ c : ℕ) ≤ ∑ _c : κ, N := Finset.sum_le_sum fun c _ => (γ c).isLt.le
        _ = Fintype.card κ * N := by simp
    have hb : η.frame_condition_D B (∏ c, u c ^ (γ c : ℕ)) :=
      (Frame.valuation_fintype_prod_pow hD _).mono ((Nat.mul_le_mul_right D hsum).trans hB')
    have hs : η.matrix_max_abs_entry v B (∏ c, u c ^ (γ c : ℕ)) ≤ M ^ (n + Fintype.card κ * N) := by
      refine (Frame.valuation_submultiplicative_finset_prod _ _).trans ?_
      simp only [Frame.valuation_pow_eq_pow_Frame]
      calc ∏ c, η.matrix_max_abs_entry v B (u c) ^ (γ c : ℕ) ≤ ∏ c, M ^ (γ c : ℕ) := by
            gcongr
            all_goals first | exact hu _ | exact Frame.frame_sup_norm_nonneg (η := η) (v := v) (B := B) _ |
              exact fun c _ => pow_nonneg (Frame.frame_sup_norm_nonneg (η := η) (v := v) (B := B) _) _
        _ = M ^ (∑ c, (γ c : ℕ)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ M ^ (n + Fintype.card κ * N) := pow_le_pow_right₀ hM (by omega)
    have total_coeff_degree : (η.frame_degree : ℝ) ≤ 2 ^ n := by exact_mod_cast hn.trans Nat.lt_two_pow_self.le
    refine (hb.coeff_bound_single_level i).trans ?_
    gcongr
    exact Frame.frame_sup_norm_nonneg _

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
