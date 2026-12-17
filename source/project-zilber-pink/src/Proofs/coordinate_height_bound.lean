import Proofs.lie_algebra_height_independence

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds
open almost_complex_lattice_automorphic augmented_filter_structure
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (filtered_module_data homogeneous_poly_eval_set_irreducible_component_dimension_3 theta_specialization)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht normalized_log_discriminant_height_bounds_and_theta_series_approximation inner_derivation_mod p_adic_condition family_of_points lie_algebra_approximation_property exists_nontrivial_section_with_bound toroidal_decomposition_data compatible_data epsilon_M conj_implies_same_norm same_norm_implies_conj frobenius_twist_norm ht_nonneg_height_degree_bounds_3 ht_eq_sum eta_in_adjoin_extension adjoin_preserves_number_field)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {B : augmented_filter_structure g}

theorem projection_maps_to_base {x : B.P r} (h : x ∈ B.X r) : B.shifted_value x ∈ B.E.X := (B.prod_card_bound.2.1 _ _).2 ⟨B.pi_single_one_degree_bound.2.2.2.2.1.1 h.1.2, h.2⟩
theorem existence_of_height_bound_constants (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) {S : zeta_measure_structure} (cast_to_complex : trivial_spectrum S) (hu : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) : ∃ c e : ℕ, ∀ (p : B.P r) T 𝔥 N (k : vector_field_and_frame_conditions) [NumberField k],
    p ∈ B.X r → T ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) p.1 → theta_series_lie_algebra.good_sequence_properties 𝔥 T → 𝔥 ≤ theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lie_subalgebra_construction ⊥ T → theta_series_lie_algebra.spectral_gap_data 𝔥 N →
    (∀ i, scaling_factor_existence ((S.C B.E).θ 3 (B.shifted_value (T, p.2))) i ∈ k) → ∀ N', N + c * finrank ℚ k ^ e ≤ N' → bound_predicate M (closure_transfer_across_spans M 𝔲 p) N' := by
  obtain ⟨c, e, cast_to_complex⟩ := cast_to_complex B.E
  obtain ⟨wronskian_growth_bound, growth_bound_from_function⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.exists_constant_step_bound (g := g) a.l 𝔲
  refine ⟨wronskian_growth_bound + c, e, fun p T 𝔥 N k _ pm structure_equiv_lift a1 a2 a3 mk N' le => ?_⟩
  have e1 : B.shifted_value (T, p.2) = B.shifted_value p := by
    obtain ⟨s, -, rfl⟩ := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ pm.1).2.2.2.2.2 𝔲 hu).2.2.2.le structure_equiv_lift
    exact congrArg (fun τ => transfer_structure_congruence.probability_x B.e (B.π τ) p.2) (Matrix.ext fun i j => by simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.corner_pair])
  have z := projection_maps_to_base pm
  obtain ⟨N₁, n1, shift_two⟩ := cast_to_complex _ _ z (algebraic_independence_from_number_field k (e1 ▸ mk))
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := (((bounded_lattice_approximation.field_extension_property_bounded_lattice_approximation b.lv b.le_H_plus_one_times_pi b.galois_gl_finite_fiber_3 b.action_preserves_subspace_and_rank b.alg _ 3 _ _ _ three_pos dvd_rfl (Z.OpSubgroupStructure.card_le_two_pow_T (S.C B.E)) rfl).2 _ z).2.2 _).1 shift_two
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := centralizer_join_subset a.l hu pm.1 structure_equiv_lift a1 a2
  have W_cubed_zero := ((b.galois_gl_finite_fiber_3 _ _ _ (transcendence_degree.membership_gives_decomposition (b.le_H_plus_one_times_pi _ _ _ (transcendence_degree.membership_gives_decomposition u1)).2.2.2.2.1)).2.1 U (transcendence_degree.membership_gives_decomposition u1)
    fun y m => ⟨m.1, transcendence_degree.integral_form_monotone (sInf_le u1.2) m.2⟩).2 double_submodule_via_product.le
  have := Nat.le_mul_of_pos_right wronskian_growth_bound (pow_pos (Module.finrank_pos (R := ℚ) (M := k)) e)
  rw [add_mul] at le
  refine ⟨(_, U), (T, p.2), ⟨w_of_EE_identity, e1 ▸ u1⟩, ⟨theta_series_lie_algebra.counting_function_monotone_in_k (growth_bound_from_function _ _ a1.2.1 a3) (by omega), N₁, by omega, triple_product_of_t_minus_one_is_zero⟩, ?_⟩
  simp only [closure_transfer_across_spans, shifted_set, combined_lie_algebra, w_of_WEx_identity, W_cubed_zero, e1]

variable (𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (C : B.D.galois_descent_data_approximation_admissibility) (C' : B.E.galois_descent_data_approximation_admissibility)
def etale_and_subring (x : B.P r) := Sum.elim (scaling_factor_existence (theta_series_lie_algebra.co M x.1)) (Sum.elim (scaling_factor_existence (slice_by_index 𝒟.θ (C.θ M) x))
  (Sum.elim (scaling_factor_existence (C.θ M x.2)) (Sum.elim (scaling_factor_existence (C.θ 3 x.2)) (scaling_factor_existence (C'.θ 3 (B.shifted_value x))))))
structure field_containment_structure (K : vector_field_and_frame_conditions) : Prop where
  (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (p_adic_main_theorem : matrix_quadratic_form_bounds.galois_conjugation_condition g M) (z : epsilon_M M ∈ K) (power_p_minus_one_in_closure : C.ζ 3 ∈ K) (modular_filter_def : C.ζ M ∈ K) (h_z_mem_e : C'.ζ 3 ∈ K)
  fixed_element_existence : ∀ σ : ℂ ≃+* ℂ, (∀ t ∈ K, σ t = t) → ∀ x x', filtered_module_data (B.X r) (slice_by_index 𝒟.θ (C.θ M)) σ x x' → ∃ u, C'.is_Galois_equivariant_pair σ (B.shifted_value x) (B.shifted_value x') u
variable {𝒟 C C'} {K : vector_field_and_frame_conditions} (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (F : field_containment_structure 𝒟 C C' K) {x x' : B.P r}
include F
theorem field_containment_structure.c_i_in_E {σ : ℂ ≃+* ℂ} (s : ∀ t ∈ K, σ t = t) (c : filtered_module_data (B.X r) (slice_by_index 𝒟.θ (C.θ M)) σ x x') :
    scaling_factor_existence (C'.θ 3 (B.shifted_value x')) = fun i => σ (scaling_factor_existence (C'.θ 3 (B.shifted_value x)) i) :=
  (F.fixed_element_existence σ s x x' c).elim fun _ u => frobenius_twist_norm ((C'.ex 3 σ three_pos dvd_rfl (s _ F.h_z_mem_e)).2 _ _ _ u (C'.wf _ _ _ _ u).2.2.1)
include a
theorem field_containment_structure.matrix_conjugate {σ : ℂ ≃+* ℂ} (s : ∀ t ∈ K, σ t = t) (m : x ∈ B.X r) :
    ∃ x', filtered_module_data (B.X r) (slice_by_index 𝒟.θ (C.θ M)) σ x x' ∧ etale_and_subring 𝒟 C C' x' = fun i => σ (etale_and_subring 𝒟 C C' x i) := by
  obtain ⟨T', -, -, c1⟩ := a.b.galois_equivariance g r M F.M0 F.p_adic_main_theorem σ (s _ (Set.mem_of_eq_of_mem (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ex_power_identity F.M0) (zpow_mem F.z 4))) _ m.1
  obtain ⟨y', u, u1, double_submodule_via_product⟩ := (C.ex M σ F.M0 F.block_matrix_type (s _ F.modular_filter_def)).1 _ m.2
  have c2 := (C.ex M σ F.M0 F.block_matrix_type (s _ F.modular_filter_def)).2 _ _ _ u1 double_submodule_via_product
  have abs_le_one_cases : filtered_module_data (B.X r) (slice_by_index 𝒟.θ (C.θ M)) σ x (T', y') := ⟨m, ⟨c1.2.1, c2.2.1⟩,
    algebraic_independence_product_galois σ (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.frobenius_extension_to_submodule 𝒟 c1).2.2 c2.2.2⟩
  exact ⟨_, abs_le_one_cases, funext (Sum.rec (congrFun (frobenius_twist_norm c1)) (Sum.rec (congrFun (frobenius_twist_norm abs_le_one_cases)) (Sum.rec (congrFun (frobenius_twist_norm c2))
    (Sum.rec (congrFun (teichmuller_downward C F.M0 F.block_matrix_type (s _ F.power_p_minus_one_in_closure) (s _ F.modular_filter_def) m.2 c2.2.1 (frobenius_twist_norm c2))) (congrFun (F.c_i_in_E s abs_le_one_cases))))))⟩
theorem field_containment_structure.lift_zero_mem (m : x ∈ B.X r) {k : vector_field_and_frame_conditions} [NumberField k] (le : K ≤ k) (h : ∀ i, scaling_factor_existence (slice_by_index 𝒟.θ (C.θ M) x) i ∈ k) :
    (∀ i, scaling_factor_existence (𝒟.θ x.1) i ∈ k) ∧ ∀ i, etale_and_subring 𝒟 C C' x (.inr i) ∈ k := by
  have n1 := 𝒟.model.ne _ m.1
  have shift_two := (C.base M F.M0 F.block_matrix_type).1.model.ne _ m.2
  obtain ⟨h1, h2⟩ := product_sequence_property_decomposition n1 shift_two (P := (· ∈ k)) h
  refine ⟨h1, Sum.rec h (Sum.rec h2 (Sum.rec (fun i => galois_descent_complex a.G k fun σ s => (congrFun (teichmuller_downward C F.M0 F.block_matrix_type (s _ (le F.power_p_minus_one_in_closure))
    (s _ (le F.modular_filter_def)) m.2 m.2 (funext fun j => (s _ (h2 j)).symm)) i).symm) fun i => galois_descent_complex a.G k fun σ s =>
      (congrFun (F.c_i_in_E (fun t u => s t (le u)) ⟨m, m, ?_⟩) i).symm))⟩
  have p : ∀ {κ : Type} {v : κ → ℂ}, v ≠ 0 → (∀ i, scaling_factor_existence v i ∈ k) → valid_params_probabilistic_independence_bounds (fun i => σ (v i)) v := fun n u =>
    same_norm_implies_conj (fun z => n (funext fun i => by simpa using congrFun z i)) (funext fun i => (s _ (u i)).symm.trans (map_div₀ σ _ _))
  exact algebraic_independence_product_galois σ (p n1 h1) (p shift_two h2)
omit a
theorem field_containment_structure.special_mu_set (m : x ∈ B.X r) {k : vector_field_and_frame_conditions} [NumberField k] (le : K ≤ k) (h : ∀ i, etale_and_subring 𝒟 C C' x i ∈ k) :
    (family_of_points M x.1 k fun i => ⟨_, h (.inl i)⟩) ∧ conjugate_root_condition C x.2 k fun i => ⟨_, h (.inr (.inr (.inr (.inl i))))⟩ :=
  ⟨⟨m.1, le F.z, fun _ => rfl⟩, ⟨m.2, inferInstance, le F.power_p_minus_one_in_closure, fun i j => h (.inr (.inr (.inr (.inl (i, j)))))⟩, fun _ => rfl⟩
theorem field_containment_structure.tail_span (m : x ∈ B.X r) (m' : x' ∈ B.X r) (ne : scaling_factor_existence (slice_by_index 𝒟.θ (C.θ M) x') ≠ scaling_factor_existence (slice_by_index 𝒟.θ (C.θ M) x))
    (h : x'.1 ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) x.1)) : x'.2 ∉ almost_complex_lattice_automorphic.jet_universe_contains_special_set (B.D.tag_of M) {x.2} := fun ⟨γ, u, _, e, v⟩ =>
  ne (conj_implies_same_norm (matrix_kronecker_sigma ((𝒟.sep _ m.1 _ m'.1).2 h) (((C.base M F.M0 F.block_matrix_type).1.sep _ m.2 _ m'.2).2 ⟨γ, u, e ▸ v⟩)))
omit F
theorem ad_h_eigenvalue_two (wt : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber) {k : vector_field_and_frame_conditions} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {N : ℕ} (triangular_action_conditions : 0 < N) {t : ℝ} (h : p_adic_condition k P t)
    (i : ∀ O, O.valuation (N : ℂ) = 1 → Q O → P O) : p_adic_condition k Q (Real.log N + t) := by
  simpa using (wt k).1 Bool Finset.univ (fun o O => cond o (O.valuation (N : ℂ) < 1) (P O)) (fun o => cond o (Real.log N) t) Q
    (fun o _ => by cases o; exacts [h, (wt k).2.1 N triangular_action_conditions]) fun O _ q =>
      ((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq.elim (fun u => ⟨true, Finset.mem_univ _, u⟩)
        fun u => ⟨false, Finset.mem_univ _, i O u q⟩
theorem scaled_matrix {B δ : ℝ} {i I c c' : ℕ} (etale_lifting : 2 ≤ B) (doubled_fin : (2 : ℝ) ^ I ≤ 2 * δ) (hi : i ≤ I) (hc : c' ≤ c) :
    2 ≤ B * 2 ^ i ∧ B ≤ (B * 2 ^ i) ^ 2 ∧ ((B * 2 ^ i) ^ 2) ^ c' ≤ ((B * 2 ^ i) ^ 2) ^ c ∧ ∀ s, 0 ≤ s → s ≤ δ ^ 2 →
      ((B * 2 ^ i) ^ 2 + s) ^ c' ≤ (4 * B ^ 2 + 1) ^ c * δ ^ (2 * c) := by
  have a : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
  have b : B * 2 ^ i ≤ B * (2 * δ) := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ one_le_two hi).trans doubled_fin) (by linarith)
  refine ⟨by linarith, by nlinarith, pow_le_pow_right₀ (by nlinarith) hc, fun s s0 s1 => ?_⟩
  rw [pow_mul, ← mul_pow]
  exact (pow_le_pow_right₀ (by nlinarith) hc).trans (pow_le_pow_left₀ (by positivity) (by nlinarith) c)
theorem ceiling_bound_with_powers {N d δ k c e c' e' m : ℕ} {H : ℝ} (d1 : 1 ≤ d) (H0 : 0 ≤ H) (seminorm_vanishes_on_j : δ ≤ d * k) (h : (N : ℝ) ≤ (H * δ ^ e) ^ c) :
    N + c' * δ ^ e' ≤ (⌈(H * k ^ e) ^ c⌉₊ + c' * k ^ e' + m) * d ^ (e * c + e') := by
  have x : (N : ℝ) ≤ (H * k ^ e) ^ c * d ^ (e * c) := by
    rw [pow_mul (d : ℝ), ← mul_pow, mul_assoc, ← mul_pow]
    exact h.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast mul_comm d _ ▸ seminorm_vanishes_on_j) _) H0) _)
  have x' : N ≤ ⌈(H * k ^ e) ^ c⌉₊ * d ^ (e * c) := by
    exact_mod_cast x.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  rw [add_mul, add_mul, mul_assoc]
  exact le_add_right (add_le_add (x'.trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ d1 le_self_add))) (Nat.mul_le_mul_left _
    (((Nat.pow_le_pow_left seminorm_vanishes_on_j _).trans_eq (by rw [mul_pow, mul_comm])).trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ d1 le_add_self)))))

set_option maxHeartbeats 400000 in
theorem main_result_with_height_bound (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) (max_distance : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.trivial_condition_all_g) (lc : lie_algebra_height_bound) (hb : height_bound_for_varieties) (divisor_monotone_value : prop_base_change_condition) (monomial_to_poly : property_existence_and_separation) (mod_witness : fiberwise_zariski_density_condition) (auxiliary_result_J : property_cardinality_bound) (S : zeta_measure_structure)
    (mk : algebraic_point_property S) (main_existence_with_rank : def_spec_with_algebraic_point S) (placeholder_lie_algebra_identities_and_trace_bounds_4 : satisfies_height_bound S) (main_result_without_limit : satisfies_height_growth_bound S) (universal_implication_with_extra_hypotheses : sato_tate_condition_automorphic_transfer_framework S) (cast_to_complex : trivial_spectrum S) : property_diophantine_bound S := by
  classical
  intro g
  refine theta_series_lie_algebra.chain_threshold_structure.mono (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (monomial_to_poly g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (mod_witness g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (auxiliary_result_J g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (hb g)
    (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (max_distance g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (lc g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (mk g) (main_existence_with_rank g))))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, monomial_to_poly, mod_witness, auxiliary_result_J, hb, max_distance, lc, mk, main_existence_with_rank⟩ r 𝔲 𝒟 block_matrix_type B E V lift_to_zmod_p_pow hV
  have A := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift a.G.f.subfield_automorphism_ext
  have hu : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲 := 𝒟.symm
  have bs := ((S.C B.D).base M M0 block_matrix_type).1
  have hV' := theta_series_lie_algebra.uniform_eqicontinuity_widen_family (Set.subset_univ _) hV
  obtain ⟨⟨_, product_height⟩, -⟩ := monomial_to_poly r 𝔲 𝒟 block_matrix_type B _ _ _ bs
  obtain ⟨ζ, w_theta_transform, main_existence_with_rank⟩ := main_existence_with_rank r 𝔲 𝒟 block_matrix_type B
  obtain ⟨ζ', zeta_prime_is_algebraic, mk⟩ := mk r 𝔲 𝒟 block_matrix_type B
  have gaussian_sum_period_domain := (a.G.f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ product_height main_existence_with_rank).2.2
  replace mod_witness := mod_witness r 𝔲 𝒟 block_matrix_type B _ _ _ bs V hV'
  obtain ⟨K, _, transition_matrix_conjugated_identity, h_size_bound_11, F⟩ : ∃ (K : vector_field_and_frame_conditions) (_ : NumberField K), (∀ ⦃t⦄, t ∈ E → t ∈ K) ∧ ζ ∈ K ∧ field_containment_structure 𝒟 (S.C B.D) (S.C B.E) K := by
    let E₀ : vector_field_and_frame_conditions := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
    have pair_index_with_even_embedding : NumberField E := ⟨⟩
    have : NumberField E₀ := pair_index_with_even_embedding
    have m := eta_in_adjoin_extension E₀ ![epsilon_M M, ζ, ζ', (S.C B.D).ζ 3, (S.C B.D).ζ M, (S.C B.E).ζ 3]
    exact ⟨_, adjoin_preserves_number_field E₀ fun i => by
      fin_cases i
      exacts [theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ex_in_set_for_positive_M M0, w_theta_transform, zeta_prime_is_algebraic, ((S.C B.D).base 3 three_pos dvd_rfl).2, ((S.C B.D).base M M0 block_matrix_type).2,
        ((S.C B.E).base 3 three_pos dvd_rfl).2], le_sup_left (a := E₀), m 1, M0, block_matrix_type, hg.p_adic_main_theorem, m 0, m 3, m 4, m 5,
      fun σ s x x' c => (mk σ (s _ (m 2)) x c.1).2 x' c⟩
  obtain ⟨n, hn⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.every_group_element_has_lift a.G a.l a.b hg 𝒟
  obtain ⟨c1, max_distance⟩ := max_distance r
  obtain ⟨c2, placeholder_lie_algebra_identities_and_trace_bounds_4⟩ := placeholder_lie_algebra_identities_and_trace_bounds_4 B.D
  obtain ⟨abs_le_one_cases, universal_implication_with_extra_hypotheses⟩ := universal_implication_with_extra_hypotheses B.E
  obtain ⟨c, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ abs_le_one_cases ≤ c := ⟨c1 + c2 + abs_le_one_cases, by omega⟩
  obtain ⟨C_map_subtype_commutes, lc⟩ := lc r
  obtain ⟨nat_matrix_to_int, main_result_without_limit⟩ := main_result_without_limit B.D
  obtain ⟨supported_by_K_only, commute_p_n_p_l, h_zero_smul, divisor_monotone_value⟩ := divisor_monotone_value _ (S.C B.D) M M0 block_matrix_type
  obtain ⟨C, auxiliary_result_J⟩ := auxiliary_result_J r 𝔲 𝒟 block_matrix_type B _ _ _ bs V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨μ, _, α, 𝒢, g1, g2⟩ := box_sum_over_finite_set (K := K) (theta_series_lie_algebra.uniform_eqicontinuity_widen_family transition_matrix_conjugated_identity hV)
  obtain ⟨arc_relation_property, hb⟩ := hb r 𝔲 𝒟 _ 𝒢 g1
  obtain ⟨sigma_embedding_s_component, gcd_in_span_bound⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.uniformizer_structure.p_adic_norm_bound a.G.f.subfield_automorphism_ext K
  obtain ⟨N, triangular_action_conditions, galois_fixes_number_field_elements⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.uniformizer_structure.galois_fixes_number_field_elements K
  obtain ⟨variable_in_iterated_poly_has_degree_one, teichmuller_lift_zero_teichmuller_lift_aggregation, cast_to_complex⟩ := existence_of_height_bound_constants (B := B) (M := M) a b cast_to_complex hu
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 1 + |arc_relation_property| + |nat_matrix_to_int| + |supported_by_K_only| + n ^ 3 * (1 + 4 * |C|) + n := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 14 * P ^ 4 := ⟨_, rfl⟩
  have etale_lifting : 2 ≤ β := by
    linarith [one_le_pow₀ (show 1 ≤ P by rw [hP]; simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have mem_A_zero_iff : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith
  obtain ⟨integral_inverse_pair, h_max_distance_bound⟩ := max_distance _ mem_A_zero_iff
  have lam_eq := Real.log_natCast_nonneg N
  have lL := Real.log_natCast_nonneg commute_p_n_p_l
  have α0 := ht_nonneg_height_degree_bounds_3 α
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have vanishing_propagation : 0 ≤ W := by rw [hW]; positivity
  refine ⟨⌈((n + 14 * P ^ 4 * (|sigma_embedding_s_component| + Real.log N + n ^ 3 * (Real.log commute_p_n_p_l + W) + (n + 1) * W + 1 + ht α + |supported_by_K_only|) + 2) *
    finrank ℚ K ^ (2 * c + 2)) ^ C_map_subtype_commutes⌉₊ + variable_in_iterated_poly_has_degree_one * finrank ℚ K ^ teichmuller_lift_zero_teichmuller_lift_aggregation + (integral_inverse_pair + ⌈((β * 2 ^ 0) ^ 2) ^ c2⌉₊), (2 * c + 2) * C_map_subtype_commutes + teichmuller_lift_zero_teichmuller_lift_aggregation,
    fun d p hp dl excluded_index => or_iff_not_imp_right.2 fun h_not_excluded => ?_⟩
  have pm : p ∈ B.X r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, structure_equiv_lift, nm, hn⟩ := hn p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have witt_index_inl : x ∈ B.X r := ⟨structure_equiv_lift.1, ex ▸ pm.2⟩
  have zeta_norm_bounds : ∀ {κ : Type} (v : κ → ℂ), valid_params_probabilistic_independence_bounds v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have prime_ideal : valid_params_probabilistic_independence_bounds (slice_by_index 𝒟.θ ((S.C B.D).θ M) p) (slice_by_index 𝒟.θ ((S.C B.D).θ M) x) :=
    matrix_kronecker_sigma ((𝒟.sep _ pm.1 _ structure_equiv_lift.1).2 (theta_series_lie_algebra.element_in_closure _ structure_equiv_lift)) (ex ▸ zeta_norm_bounds _)
  obtain ⟨conjecture_implies_weak_conjecture, componentwise_lift⟩ := (((gaussian_sum_period_domain (RingEquiv.refl ℂ) rfl).2 p x ⟨pm, witt_index_inl, prime_ideal⟩).2 E fun _ _ => rfl).2 V hV
  obtain ⟨d1, k, _, hk, seminorm_vanishes_on_j⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.norm_le_total_norm A E K transition_matrix_conjugated_identity dl (conj_implies_same_norm prime_ideal)
  have kappa_abs_sum : K ≤ k := hk ▸ le_sup_left
  obtain ⟨m1, double_poly_map⟩ := F.lift_zero_mem a witt_index_inl kappa_abs_sum fun i => hk ▸ eta_in_adjoin_extension K _ i
  obtain ⟨h_lie_preserved, eta_natAdd_one⟩ := hn k (kappa_abs_sum F.z) m1
  have h_frobenius_approx : ∀ (σ : ℂ ≃+* ℂ) x', (∀ t ∈ K, σ t = t) → filtered_module_data (B.X r) (slice_by_index 𝒟.θ ((S.C B.D).θ M)) σ x x' →
      ¬ exists_nontrivial_section_with_bound 𝔲 integral_inverse_pair x'.1 ∧ ¬ H.choice_admissibility B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c2) := fun σ x' s matrix_conjugate => not_or.1 fun u => by
    refine h_not_excluded ⟨σ, x', fun t m => s t (transition_matrix_conjugated_identity m), ⟨pm, matrix_conjugate.2.1, same_norm_implies_conj (fun z => product_height.ne p pm (funext fun i => by
      simpa using congrFun z i)) (by rw [frobenius_twist_norm matrix_conjugate, conj_implies_same_norm prime_ideal]; ext i; simp [scaling_factor_existence])⟩, u.imp
      (fun ⟨𝔫, n1, shift_two, degree_triple, square_cubic_bound⟩ => ⟨𝔫, n1, shift_two, degree_triple, theta_series_lie_algebra.counting_function_monotone_in_k square_cubic_bound (le_add_left le_self_add)⟩) fun ⟨U, Y, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ =>
        ⟨U, Y, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_add_left le_add_self)))⟩⟩
  obtain ⟨upper_triangular_forces_zero_column, subgroup_finiteness_property_base⟩ := h_frobenius_approx (RingEquiv.refl ℂ) x (fun _ _ => rfl) ⟨witt_index_inl, witt_index_inl, zeta_norm_bounds _⟩
  clear h_not_excluded
  replace h_lie_preserved : ∀ i, IsAlgebraic ℚ (etale_and_subring 𝒟 (S.C B.D) (S.C B.E) x i) := Sum.rec h_lie_preserved fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, double_poly_map i⟩ : k))
  obtain ⟨k₁, _, h_k_one_le, h_eta_in_o, eta_natAdd_one, cylinder_in_k1⟩ : ∃ (k₁ : vector_field_and_frame_conditions) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, etale_and_subring 𝒟 (S.C B.D) (S.C B.E) x i ∈ k₁) ∧
      (compatible_data k (etale_and_subring 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n ∧ finrank ℚ k₁ ≤ n * finrank ℚ k := by
    have := adjoin_preserves_number_field k h_lie_preserved
    have u : (compatible_data k (etale_and_subring 𝒟 (S.C B.D) (S.C B.E) x)).ncard ≤ n := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (double_poly_map i)).trans (s' _ (double_poly_map i)).symm))
      (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.conjugates_finite_bounded_by_finrank k _ fun i => eta_in_adjoin_extension k (etale_and_subring 𝒟 (S.C B.D) (S.C B.E) x) (Sum.inl i)).1).trans eta_natAdd_one
    exact ⟨_, this, le_sup_left, eta_in_adjoin_extension k _, u, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.adjoin_finrank_bounded_by_conjugate_count A k h_lie_preserved u⟩
  obtain ⟨y, special_mu_set⟩ : ∃ y, family_of_points M x.1 k₁ y := ⟨_, (F.special_mu_set witt_index_inl (kappa_abs_sum.trans h_k_one_le) h_eta_in_o).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = scaling_factor_existence ((S.C B.D).θ M x.2) i := ⟨fun i => ⟨_, double_poly_map (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, smul_zero_is_zero, eventually_property_c_at_top⟩, lv⟩ := divisor_monotone_value _ witt_index_inl.2 k ω (kappa_abs_sum F.power_p_minus_one_in_closure) (kappa_abs_sum F.modular_filter_def) hω
  obtain ⟨f_pair, h_conj_bound⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.conjugates_finite_bounded_by_finrank K k fun i => double_poly_map (.inl i)
  obtain ⟨𝒮, h_reversed_hasse, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = compatible_data K (scaling_factor_existence (slice_by_index 𝒟.θ ((S.C B.D).θ M) x)) \ {scaling_factor_existence (slice_by_index 𝒟.θ ((S.C B.D).θ M) x)} ∧
      𝒮.card ≤ finrank ℚ k := ⟨f_pair.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ f_pair.diff]; exact (Set.ncard_le_ncard Set.diff_subset f_pair).trans h_conj_bound⟩
  have intermediate_field_witness : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, full_sum_bounds_and_degree_inequality, doubled_fin⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lam_and_j_bounds_eventually 𝒮 (fun i index_map_2 => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ t ∈ K, σ t = t) ∧
      filtered_module_data (B.X r) (slice_by_index 𝒟.θ ((S.C B.D).θ M)) σ x x') ∧ scaling_factor_existence (slice_by_index 𝒟.θ ((S.C B.D).θ M) x') = index_map_2 ∧
      lie_algebra_approximation_property 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ sc_reaches_class B.E (((β * 2 ^ i) ^ 2) ^ c) (B.shifted_value x') (B.shifted_value x)) |C| β I (by linarith)
    (abs_nonneg C) (fun i s _ hS => by
      have span_of_pair : 2 ≤ β * 2 ^ i := etale_lifting.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      refine few_optimal_unfold span_of_pair (fun f => auxiliary_result_J x witt_index_inl (matrix_quadratic_form_bounds.F.dim (B.X r) (theta_specialization (slice_by_index 𝒟.θ ((S.C B.D).θ M))) (closure_transfer_across_spans M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans span_of_pair)))) s fun t ht => ?_
      obtain ⟨x', ⟨σ, hσ, matrix_conjugate⟩, e, nb⟩ := hS t ht
      obtain ⟨e', c_k_in_T⟩ := (gaussian_sum_period_domain σ (hσ _ h_size_bound_11)).2 x _ matrix_conjugate
      obtain ⟨v, j⟩ := (c_k_in_T E fun t m => hσ t (transition_matrix_conjugated_identity m)).2 V hV
      exact ⟨x', ⟨v.1 (conjecture_implies_weak_conjecture.1 hp), e', nb⟩, fun u => excluded_index (componentwise_lift (j u)), e⟩)
    ((Nat.cast_le.2 cS).trans (full_sum_bounds_and_degree_inequality.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have y0_in_domain_X := ht_nonneg_height_degree_bounds_3 y
  have z0 := ht_nonneg_height_degree_bounds_3 z
  have left_right_mul : 0 ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s w_of_EE_identity w_of_WEx_identity W_cubed_zero => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right w_of_EE_identity (sq_nonneg _)) ((scaled_matrix etale_lifting doubled_fin u v).2.2.2 s w_of_WEx_identity W_cubed_zero)
  have weight_le_of_val_zero_le := fun i u c' v w w_of_EE_identity => le i u c' v w 0 w_of_EE_identity le_rfl (sq_nonneg _)
  simp only [add_zero] at weight_le_of_val_zero_le
  have e1 := gcd_in_span_bound _ _ k 𝒮 (fun t => Real.log N + n ^ 3 * ((ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log commute_p_n_p_l + Y)))
    hk h_reversed_hasse fun index_map_2 h' k' _ ceil_t_pow h_witness_69 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := h_reversed_hasse.le h'
      obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := hj fun i => σ₀ (scaling_factor_existence (slice_by_index 𝒟.θ ((S.C B.D).θ M) x) i)
      refine theta_series_lie_algebra.height_bounds_and_theta_series_approximation.height_bound_main_lemma A a.wt K k k' hk triangular_action_conditions galois_fixes_number_field_elements h_lie_preserved eta_natAdd_one s0 ceil_t_pow h_witness_69 (by positivity) fun σ s1 s2 k₃ _ hp_result ad_J_is_idempotent_cubed galois_division_valuation => ?_
      generalize j _ = i at delta_x_expansion_sum delta_eq_difference ⊢
      obtain ⟨x', matrix_conjugate, e⟩ := F.matrix_conjugate a s1 witt_index_inl
      have e' := (frobenius_twist_norm matrix_conjugate).trans (funext s2)
      obtain ⟨p1, q_bracket_bound⟩ := F.special_mu_set witt_index_inl (kappa_abs_sum.trans hp_result) ad_J_is_idempotent_cubed
      obtain ⟨p2, pm_identity⟩ := F.special_mu_set matrix_conjugate.2.1 (kappa_abs_sum.trans hp_result) (e ▸ galois_division_valuation)
      have hy := (ht_eq_sum a.h0 fun i => (p1.2.2 i).trans (special_mu_set.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k by linarith)
      have hz := (ht_eq_sum a.h0 fun i => (q_bracket_bound.2 i).trans (smul_zero_is_zero.2 i).symm).trans_le (show ht z ≤ ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k by linarith)
      have A2 := (scaled_matrix etale_lifting doubled_fin delta_x_expansion_sum l1).2.1.trans' etale_lifting
      rw [← e]
      rcases delta_eq_difference with rfl | evaluation_norm_bound
      · by_cases o : x'.1 ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) x.1)
        · refine theta_series_lie_algebra.height_bounds_and_theta_series_approximation.p_adic_condition.mono (ad_h_eigenvalue_two a.wt h_zero_smul ((placeholder_lie_algebra_identities_and_trace_bounds_4 _ mem_A_zero_iff _ _ k₃ _ q_bracket_bound pm_identity.1).resolve_left subgroup_finiteness_property_base) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨relation_preserved_under_index_map_height_bound_number_field m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.tail_span witt_index_inl matrix_conjugate.2.1 (e'.trans_ne ne) o ((lv _ matrix_conjugate.2.1.2 O v (relation_preserved_under_index_map_height_bound_number_field m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith [weight_le_of_val_zero_le 0 delta_x_expansion_sum _ choice_q_H_pi_bound _ hz]
        · exact ((h_max_distance_bound 𝔲 _ _ k₃ _ _ hu p1 p2).2.resolve_right (h_frobenius_approx _ _ s1 matrix_conjugate).1).mono (fun O m => ⟨relation_preserved_under_index_map_height_bound_number_field m .inl, trivial, .inl o⟩)
            (by linarith [weight_le_of_val_zero_le 0 delta_x_expansion_sum _ l1 _ hy])
      obtain ⟨_, reflection_fixes_v⟩ := max_distance _ A2
      rcases (reflection_fixes_v 𝔲 _ _ k₃ _ _ hu p1 p2).1 with w | ⟨𝔮, N₁, w_of_EE_identity, w⟩
      · exact w.mono (fun O m => ⟨relation_preserved_under_index_map_height_bound_number_field m .inl, trivial⟩) (by linarith [weight_le_of_val_zero_le i delta_x_expansion_sum _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := number_field_embedding_degree_bound σ hk (k₃ := k₃) (fun t u => (s1 t u).symm ▸ hp_result (kappa_abs_sum u)) fun i => galois_division_valuation (.inr (.inl i))
      rcases universal_implication_with_extra_hypotheses _ A2 _ _ k₀ (k ⊔ k₀) ⟨projection_maps_to_base matrix_conjugate.2.1, inferInstance, s1 _ F.h_z_mem_e ▸ l_fixes_vector_c _ (kappa_abs_sum F.h_z_mem_e), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.c_i_in_E s1 matrix_conjugate) (s, t)) (l_fixes_vector_c _ (double_poly_map (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨projection_maps_to_base witt_index_inl, inferInstance,
          le_sup_left (a := k) (kappa_abs_sum F.h_z_mem_e), fun s t => le_sup_left (a := k) (double_poly_map (.inr (.inr (.inr (s, t)))))⟩ with ⟨U, N₂, v⟩ | v
      · exact (evaluation_norm_bound ⟨x', ⟨σ, s1, matrix_conjugate⟩, e', ⟨𝔮, N₁, w_of_EE_identity.trans (scaled_matrix etale_lifting doubled_fin delta_x_expansion_sum l1).2.2.1, w⟩, U, N₂, v.1, v.2.1, v.2.2.1,
          v.2.2.2.1.trans (scaled_matrix etale_lifting doubled_fin delta_x_expansion_sum m_divisible_by_three).2.2.1, v.2.2.2.2⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le hp_result bracket_mul_vec_commute_phi)).1 v).mono (fun O m => relation_symmetry_height_bound_number_field (relation_preserved_under_index_map_height_bound_number_field m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith [le i delta_x_expansion_sum _ m_divisible_by_three (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀) _ (by linarith) (Nat.cast_nonneg _) f2])
  have r_le_f_r : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k) / β + Y :=
    fun c' v u w => (weight_le_of_val_zero_le 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (scaled_matrix etale_lifting doubled_fin (Nat.zero_le _) v).2.1) le_rfl)
  have e2 := main_result_without_limit _ k z _ smul_zero_is_zero (((placeholder_lie_algebra_identities_and_trace_bounds_4 _ mem_A_zero_iff _ _ k z smul_zero_is_zero smul_zero_is_zero.1).resolve_left subgroup_finiteness_property_base).mono (fun _ => .inl) (r_le_f_r _ choice_q_H_pi_bound _ (by linarith)))
  have g_inverse_lipschitz := hb k k₁ (Sum.elim (fun i => ⟨_, kappa_abs_sum (α i).2⟩) ω) {T | (T, x.2) ∈ V} ((g2 _ witt_index_inl.2 (bs.model.ne _ witt_index_inl.2)).trans (by
      rw [show Sum.elim (fun i => (α i : ℂ)) (scaling_factor_existence ((S.C B.D).θ M x.2)) = fun i => ((Sum.elim (fun i => ⟨_, kappa_abs_sum (α i).2⟩) ω : _ → k) i : ℂ)
        from funext (Sum.rec (fun _ => rfl) fun i => (hω i).symm)])) x.1 (conjecture_implies_weak_conjecture.1 hp) y _ (kappa_abs_sum F.z) m1 special_mu_set nm
    (mod_witness x (conjecture_implies_weak_conjecture.1 hp) fun u => excluded_index (componentwise_lift u)) (((a.wt k).2.2.2 k₁ _ _ n h_k_one_le).2 cylinder_in_k1 (((h_max_distance_bound 𝔲 _ _ k₁ y y hu special_mu_set special_mu_set).2.resolve_right upper_triangular_forces_zero_column).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, trivial, .inr u⟩) (r_le_f_r _ l1 _ (by linarith))))
  rw [show ht (Sum.elim (fun i => ⟨_, kappa_abs_sum (α i).2⟩) ω : _ → k) = ht α + ht ω by
    rw [← ht_eq_sum a.h0 (y := α) (y' := fun i => (⟨_, kappa_abs_sum (α i).2⟩ : k)) fun _ => rfl]
    simp only [ht, Fintype.sum_sum_type, add_div, Sum.elim_inl, Sum.elim_inr]] at g_inverse_lipschitz
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  have extended_derivation_on : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 intermediate_field_witness
  have bounded_height_and_index_main_implication := rational_num_bound (Z := (finrank ℚ k : ℝ) ^ (2 * c + 2)) (W := W) y0_in_domain_X z0 (ht_nonneg_height_degree_bounds_3 ω) left_right_mul (Nat.cast_nonneg n) extended_derivation_on lam_eq lL α0 covering_property_fast_growing_bounds_algebraic
    (Nat.cast_le.2 cS) (pow_le_pow_right₀ extended_derivation_on le_add_self) (by
      rw [hY, mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ extended_derivation_on (by omega)) vanishing_propagation) hP (sj.trans_eq (by rw [hβ])) e1 (hβ ▸ e2) eventually_property_c_at_top (hβ ▸ g_inverse_lipschitz)
  obtain ⟨𝔥, N', s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := lc _ k₁ y special_mu_set
  refine cast_to_complex p x.1 𝔥 N' k pm structure_equiv_lift s1 s2 cancellation_mod_three (fun i => ex ▸ double_poly_map (.inr (.inr (.inr i)))) _ (ceiling_bound_with_powers d1 (by positivity) seminorm_vanishes_on_j (existence_bound_nat_param.trans
    (pow_le_pow_left₀ (by positivity) (le_trans ?_ bounded_height_and_index_main_implication) _)))
  have : (finrank ℚ k₁ : ℝ) ≤ n * finrank ℚ k := by exact_mod_cast cylinder_in_k1
  linarith

theorem main_result_curried_form (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) (max_distance : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.trivial_condition_all_g) (lc : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bounded_degree_universal_property) : height_bound_for_varieties → prop_base_change_condition → property_existence_and_separation → fiberwise_zariski_density_condition → property_cardinality_bound →
    ∀ S, algebraic_point_property S → def_spec_with_algebraic_point S → satisfies_height_bound S → satisfies_height_growth_bound S → sato_tate_condition_automorphic_transfer_framework S → trivial_spectrum S → property_diophantine_bound S := main_result_with_height_bound a b max_distance (lie_height_bound_from_hypothesis_1 a.l lc)
theorem main_result_simple_form (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) : main_conclusion_automorphic_transfer_framework := fun max_distance lc hb _ lv _ _ _ monomial_to_poly _ => main_result_with_height_bound a b max_distance (lie_height_bound_from_hypothesis_2 a.l lc) hb lv monomial_to_poly

end automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds
