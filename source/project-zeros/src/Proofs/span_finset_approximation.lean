module

public import Proofs.truncated_product_moment
public import Proofs.backward_iteration_injective
public import Proofs.pairwise_independence_sum
public import Proofs.galois_approximation
public import Proofs.galois_valuation_combining
public import Proofs.zmod_approximation_lift
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds.span_finset_pairwise_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.lattice_approximation_and_height_bounds spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem congr_span_finset_pairwise_properties {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} {s : Finset σ} {u v : σ → X}
    (h : ∀ i ∈ s, u i = v i) : span_of_finset_pairwise s u = span_of_finset_pairwise s v := by
  unfold span_of_finset_pairwise
  rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]

theorem sum_vanishing_preservation {w : main_construction_data_additive_combinatorics_sieve L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).step_mean = 0) : (span_of_finset_pairwise s u).step_mean = 0 := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).step_mean = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).step_mean = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).step_mean = 0
      rw [← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 (0 : w.W.M.F), step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem fin_range_equiv {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {K : Set X} (hK : convex_hull_like_set K)
    (n : ℕ) (u : ℕ → X) (hu : ∀ j < n, u j ∈ K) :
    (span_of_finset_pairwise Finset.univ fun i : Fin n => u i) = span_of_finset_pairwise (Finset.range n) u := by
  classical
  let v : ℕ → X := fun j => if j < n then u j else 0
  have boolean_component_weight : ∀ j, v j ∈ K := fun j => by
    by_cases h : j < n
    · simp only [v, if_pos h]; exact hu j h
    · simp only [v, if_neg h]; exact hK.zero
  have h1 : (span_of_finset_pairwise Finset.univ fun i : Fin n => u i) = span_of_finset_pairwise Finset.univ fun i : Fin n => v (Fin.val i) :=
    congr_span_finset_pairwise_properties fun i _ => by simp only [v, if_pos i.2]
  have h2 := additive_combinatorics_sieve.injective_reindex_sum hK v boolean_component_weight (Fin.val : Fin n → ℕ) (Finset.univ : Finset (Fin n))
    fun i _ j _ h => Fin.ext h
  have h3 : (Finset.univ : Finset (Fin n)).image Fin.val = Finset.range n := by
    ext j
    constructor
    · intro h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 i.2
    · intro h
      exact Finset.mem_image.2 ⟨⟨j, Finset.mem_range.1 h⟩, Finset.mem_univ _, rfl⟩
  rw [h1, h2, h3]
  exact congr_span_finset_pairwise_properties fun j hj => by simp only [v, if_pos (Finset.mem_range.1 hj)]

end spectral_character_approximation.lattice_approximation_and_height_bounds.span_finset_pairwise_properties

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.lattice_approximation_and_height_bounds spectral_character_approximation.lattice_approximation_and_height_bounds.span_finset_pairwise_properties

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_approximation_bound_recursive_approximation_distance (c : ℕ) (w : main_construction_data_additive_combinatorics_sieve L) (cp : ext_group_action_structure w.toExt) (p₀ : place_type_measure_minkowski_constructions L)
    (S : dense_embedding_data w.tomasking_structure cp p₀) (sc : sieve_parameter_context) (g : Parameters) (approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (m : ℕ)
    (C : sieve_data_structure_lattice_approximation_and_height_bounds g m G.n approximation_step_frobenius_approximation_convergence (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (nat_matrix_to_real : ℕ) (B : ℝ) (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) :
    1 ≤ m → m ≤ sc.n → auxiliary_hypotheses_structure w G c (sieve_parameter_context.depth sc m) g p₀ approximation_step_frobenius_approximation_convergence → (∀ r ≤ G.n, chain_and_tails_property w sc nat_matrix_to_real B m (C.weighted_step_function r)) →
    (∀ k < G.n, is_admissible_packing w sc m (G.modulus_exponent_shifted k) ∧ is_admissible_packing w sc m (G.M k)) → 0 < G.n →
    ∀ weakly_in_subalgebra : product_finite_type → vec_mod_q w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (weakly_in_subalgebra = G.R ∨ ∃ j < G.N, weakly_in_subalgebra = G.sign_order_encard_bounds j) →
    ∀ γ γ₀ : equiv_relabeling_as_monodromy_matrix, (∀ k < G.n, loc_action γ (G.X k) = w.elementary_row_map 1 (G.X k) fun o => G.weighted_sum_motive k * w.twisted_module_map 1 weakly_in_subalgebra o) →
    (∀ k < G.n, probability_x (fun o => w.twisted_module_map 1 (loc_action γ₀ (w.elementary_row_map 1 (G.X k) fun o => G.weighted_sum_motive k * w.twisted_module_map 1 weakly_in_subalgebra o)) o ≠
      G.small (w.twisted_module_map 1 weakly_in_subalgebra) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) →
      dist (S.base_point (g.β.toNNReal • span_of_finset_pairwise (Finset.range G.n) fun j =>
          ℛ.sieve_map_definition (C.weighted_step_function (G.n - j)) (G.modulus_exponent_shifted j) (loc_action γ₀ (loc_action γ (G.X j)))))
        (S.base_point (g.β.toNNReal • truncated_product_def ℛ G C.weighted_step_function G.modulus_exponent_shifted (G.small (quotient_mod_v w 1 weakly_in_subalgebra)) 0)) ≤ g.β * (20 * sc.e) := by
  classical
  intro hm1 hmn hF hT hA hnpos weakly_in_subalgebra mul_inv_cancel_2 γ γ₀ hγ bdd_above_cond
  have last_component_8 : ∀ k : Fin G.n, chain_and_tails_property w sc nat_matrix_to_real B m (C.weighted_step_function (G.n - k)) := fun k => hT _ (Nat.sub_le _ _)
  have normalized_cross_term : ∀ k : Fin G.n, is_admissible_packing w sc m (G.modulus_exponent_shifted k) := fun k => (hA k k.2).1
  have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_D_at_least_one
  have hcard : (Fintype.card (Fin G.n) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin]
    have h := hF.card_le
    have hT' : (sieve_parameter_context.depth sc m).T = sc.T := rfl
    rw [hT'] at h
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have witt_vector_exists : uniform_random_variable fun o (k : Fin G.n) => G.X k o := by
    have h0 := G.unit_interval_measure.comp (surjective_add_hom_is_measurable (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  have extension_defect : uniform_random_variable fun o (k : Fin G.n) => loc_action γ₀ (loc_action γ (G.X k)) o := (witt_vector_exists.loc_action γ).loc_action γ₀
  have threshold_bound_indexing_construction : uniform_random_variable fun o (k : Fin G.n) => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted k) (G.small (quotient_mod_v w 1 weakly_in_subalgebra) k o) :=
    small_solution_existence_span_finset_pairwise_properties w G weakly_in_subalgebra mul_inv_cancel_2 1
  obtain ⟨hu1, hI1⟩ := (indep_pi_iff (E := fun k : Fin G.n => loc_action γ₀ (loc_action γ (G.X k)))).1 extension_defect
  obtain ⟨hu2, hI2⟩ := (indep_pi_iff
    (E := fun (k : Fin G.n) o => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted k) (G.small (quotient_mod_v w 1 weakly_in_subalgebra) k o))).1 threshold_bound_indexing_construction
  have trace_preserves_adic_condition := ℛ.h_main_bound_8 m (fun k : Fin G.n => C.weighted_step_function (G.n - k)) (fun k => G.modulus_exponent_shifted k)
    (fun k => loc_action γ₀ (loc_action γ (G.X k))) (fun _ => 1) hcard last_component_8 normalized_cross_term hu1 (fun _ => le_rfl)
  have membership_transfer_between_jets := ℛ.h_main_bound_8 m (fun k : Fin G.n => C.weighted_step_function (G.n - k)) (fun k => G.modulus_exponent_shifted k)
    (fun (k : Fin G.n) o => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted k) (G.small (quotient_mod_v w 1 weakly_in_subalgebra) k o)) (fun _ => 1) hcard last_component_8 normalized_cross_term hu2
    (fun _ => le_rfl)
  have hω : w.tendsto_to_zero_transverse_tendsto sc.ω := hF.beta_T_bounds.2.2.1.2.1
  have supported_by_k_3 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans w.card_D_le_bound
  have hc : w.supported_by_K_only ≤ sc.T := by
    have eval_sum_result : w.supported_by_K_only ^ 10 ≤ sc.T := hF.beta_T_bounds.2.2.2
    have : w.supported_by_K_only ≤ w.supported_by_K_only ^ 10 := le_self_pow₀ supported_by_k_3 (by norm_num)
    linarith
  have htop : quotient_mod_v w 1 weakly_in_subalgebra = w.twisted_module_map 1 weakly_in_subalgebra := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have h_exp_v_ge_one : ∀ α : Fin G.n, probability_x (fun o => w.twisted_module_map 1 (loc_action γ₀ (loc_action γ (G.X α))) o ≠
      w.twisted_module_map 1 (fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted α) (G.small (quotient_mod_v w 1 weakly_in_subalgebra) α o)) o) ≤ (sieve_parameter_context.depth sc m).τ / 2 := by
    intro α
    have hiv : w.twisted_module_map 1 (fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted α) (G.small (quotient_mod_v w 1 weakly_in_subalgebra) α o)) =
        G.small (w.twisted_module_map 1 weakly_in_subalgebra) α := by
      funext o
      show lift_vec_to_O (w.basis_poly_term 1) (basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted α) (G.small (quotient_mod_v w 1 weakly_in_subalgebra) α o)) = _
      rw [htop, field_data_structure_field_valuation_galois.digit_representation.small_recursive_formula_digit_representation G _ α.2 o, coeff_reduction_divisor (w.basis_poly_term 1)]
    show probability_x (fun o => w.twisted_module_map 1 (loc_action γ₀ (loc_action γ (G.X α))) o ≠
      w.twisted_module_map 1 (fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted α) (G.small (quotient_mod_v w 1 weakly_in_subalgebra) α o)) o) ≤ sc.τ / 2
    rw [hγ α α.2, hiv]
    refine (bdd_above_cond α α.2).trans ?_
    have h_u_tau_zero : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.cubic_bound_inequality_2
    rw [div_le_iff₀ hu]
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith [mul_nonneg quadratic_form_real_part_nonnegativity (le_trans zero_le_one moller_column_decomposition)]
  have exists_good_approximation : ∀ P ∈ (sieve_parameter_context.depth sc m).ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n),
      w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n ((sieve_parameter_context.depth sc m).τ / 4) E fun α => w.twisted_module_map 1 (loc_action γ₀ (loc_action γ (G.X α))) := by
    intro P hP
    have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hω hP
    have hQR : (0 : ℝ) < (G.field_R_bound : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.field_R_bound)
    have sesquilinear_le_b0 : (G.field_R_bound : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.h_bound_ineq_4
      have h4 : (1 : ℝ) ≤ w.supported_by_K_only ^ 4 * G.field_val := one_le_mul_of_one_le_of_one_le (one_le_pow₀ supported_by_k_3) G.h_valuation_bound_20
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.field_R_bound : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.exists_good_approximation P hP
    have h_find_spec : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n / (G.field_R_bound : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n / (G.field_R_bound : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n / (G.field_R_bound : ℝ)) := by
        ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n / (G.field_R_bound : ℝ) := by positivity
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      have hτ' : (sieve_parameter_context.depth sc m).τ = sc.τ := rfl
      rw [hτ'] at hh
      nlinarith
    have theta_in_nonunits : (P : ℕ) ^ (sieve_parameter_context.depth sc m).n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n ≤ (G.field_R_bound : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n ≤ sc.τ / 32 * G.field_R_bound :=
          (div_le_iff₀ hQR).1 hX
        have hτ1 : sc.τ ≤ 1 := by
          have hT : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
          have h_ramification_tower : sc.e / sc.T ≤ 1 := by
            rw [div_le_one hT]
            have : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
            have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.sc_T_lower_bound]
            linarith [sc.sc_T_lower_bound]
          exact sc.tau_le_bound_2.trans (pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le hT.le) h_ramification_tower)
        nlinarith
      exact_mod_cast this.trans sesquilinear_le_b0
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.modulus_exponent_shifted α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    obtain ⟨E, hE⟩ := w.existence_of_modular_bound h_weighted_homog_sum (sieve_parameter_context.depth sc m).n (q := fun α : Fin G.n => G.modulus_exponent_shifted α) G.B₀ theta_in_nonunits hBN
      (fun α => loc_action γ₀ (loc_action γ (G.X α))) extension_defect
    have h_sum_bound_3 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤
        (sieve_parameter_context.depth sc m).τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le sesquilinear_le_b0
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (sieve_parameter_context.depth sc m).n / (G.field_R_bound : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR sesquilinear_le_b0
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.tau_positive_2]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans h_sum_bound_3⟩
  have hdist := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.good_reduction_element.limit_is_lipschitz w trace_preserves_adic_condition membership_transfer_between_jets hω hc h_exp_v_ge_one exists_good_approximation
  ·
    haveI : w.W.IsDense := w.tomasking_structure.toExt.is_dense_field_ext
    obtain ⟨K1, hK1, h_pair_in_s, -⟩ := exists_normed_set_containing_family (W := w.W) hI1
      (x := fun k : Fin G.n => ℛ.sieve_map_definition (C.weighted_step_function (G.n - k)) (G.modulus_exponent_shifted k) (loc_action γ₀ (loc_action γ (G.X k))))
      fun k => ⟨ℛ.apply_satisfies _ (last_component_8 k) (normalized_cross_term k) (hu1 k), ℛ.fix _ (last_component_8 k) (normalized_cross_term k) (hu1 k)⟩
    obtain ⟨K2, hK2, pair_in_set, -⟩ := exists_normed_set_containing_family (W := w.W) hI2
      (x := fun k : Fin G.n => ℛ.sieve_map_definition (C.weighted_step_function (G.n - k)) (G.modulus_exponent_shifted k)
        fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted k) (G.small (quotient_mod_v w 1 weakly_in_subalgebra) k o))
      fun k => ⟨ℛ.apply_satisfies _ (last_component_8 k) (normalized_cross_term k) (hu2 k), ℛ.fix _ (last_component_8 k) (normalized_cross_term k) (hu2 k)⟩
    have hb1 : (span_of_finset_pairwise Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.sieve_map_definition (C.weighted_step_function (G.n - k)) (G.modulus_exponent_shifted k) (loc_action γ₀ (loc_action γ (G.X k)))) =
        span_of_finset_pairwise (Finset.range G.n) fun j => ℛ.sieve_map_definition (C.weighted_step_function (G.n - j)) (G.modulus_exponent_shifted j) (loc_action γ₀ (loc_action γ (G.X j))) := by
      rw [congr_span_finset_pairwise_properties fun k _ => one_smul ℝ≥0 _]
      exact fin_range_equiv hK1 G.n
        (fun j => ℛ.sieve_map_definition (C.weighted_step_function (G.n - j)) (G.modulus_exponent_shifted j) (loc_action γ₀ (loc_action γ (G.X j)))) fun j hj => h_pair_in_s ⟨j, hj⟩
    have hb2 : (span_of_finset_pairwise Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.sieve_map_definition (C.weighted_step_function (G.n - k)) (G.modulus_exponent_shifted k)
          fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted k) (G.small (quotient_mod_v w 1 weakly_in_subalgebra) k o)) =
        truncated_product_def ℛ G C.weighted_step_function G.modulus_exponent_shifted (G.small (quotient_mod_v w 1 weakly_in_subalgebra)) 0 := by
      rw [congr_span_finset_pairwise_properties fun k _ => one_smul ℝ≥0 _, truncated_product_at_zero]
      exact fin_range_equiv hK2 G.n
        (fun j => ℛ.sieve_map_definition (C.weighted_step_function (G.n - j)) (G.modulus_exponent_shifted j) fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.modulus_exponent_shifted j) (G.small (quotient_mod_v w 1 weakly_in_subalgebra) j o))
        fun j hj => pair_in_set ⟨j, hj⟩
    have hx := hdist
    rw [hb1, hb2] at hx
    have h_box_sum_3 : (span_of_finset_pairwise (Finset.range G.n) fun j =>
        ℛ.sieve_map_definition (C.weighted_step_function (G.n - j)) (G.modulus_exponent_shifted j) (loc_action γ₀ (loc_action γ (G.X j)))).step_mean = 0 :=
      sum_vanishing_preservation _ _ fun j hj => (ℛ.apply_satisfies _ (last_component_8 ⟨j, Finset.mem_range.1 hj⟩) (normalized_cross_term ⟨j, Finset.mem_range.1 hj⟩)
        (hu1 ⟨j, Finset.mem_range.1 hj⟩)).step_mean
    have h_step_mean_zero_2 : (truncated_product_def ℛ G C.weighted_step_function G.modulus_exponent_shifted (G.small (quotient_mod_v w 1 weakly_in_subalgebra)) 0).step_mean = 0 := by
      rw [truncated_product_at_zero]
      exact sum_vanishing_preservation _ _ fun j hj => (ℛ.apply_satisfies _ (last_component_8 ⟨j, Finset.mem_range.1 hj⟩)
        (normalized_cross_term ⟨j, Finset.mem_range.1 hj⟩) (hu2 ⟨j, Finset.mem_range.1 hj⟩)).step_mean
    have h_val_ideal : ∀ y : w.W.M.F, y.step_mean = 0 → y.is_rat_of = y := fun y hy => by
      unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
      rw [hy, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
    have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ y : w.W.M.F, y.step_mean = 0 → (g.β.toNNReal • y).step_mean = 0 := fun y hy => by
      rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hy, mul_zero]
    have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.beta_pos_x.le
    have h1 := (S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (g.β.toNNReal • span_of_finset_pairwise (Finset.range G.n) fun j =>
        ℛ.sieve_map_definition (C.weighted_step_function (G.n - j)) (G.modulus_exponent_shifted j) (loc_action γ₀ (loc_action γ (G.X j))))
      (g.β.toNNReal • truncated_product_def ℛ G C.weighted_step_function G.modulus_exponent_shifted (G.small (quotient_mod_v w 1 weakly_in_subalgebra)) 0)).1
    rw [h_val_ideal _ (aeval_homogeneous_scaling_span_integrality_transcendence _ h_box_sum_3), h_val_ideal _ (aeval_homogeneous_scaling_span_integrality_transcendence _ h_step_mean_zero_2), normed_smul_metric_space.dist_smul_nnreal, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hx g.beta_pos_x.le)

end spectral_character_approximation.lattice_approximation_and_height_bounds.recursive_approximation_distance
