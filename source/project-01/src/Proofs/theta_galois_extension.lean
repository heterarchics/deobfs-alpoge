import Proofs.height_bound_galois_lift
import Proofs.number_field_duality
import Proofs.theta_periodicity_lattice
import Proofs.prime_torsion_factorial
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.bounded_field_extension_and_theta
open galois_stabilizer_arithmetic axiom_bundle ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Module Matrix
variable {K M : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l h : ℕ}

theorem power_sum_product_bound (hε : ∀ t, e (ε t) = ex t) (t : ℚ) (n : ℕ) : ε (n * t) = ε t ^ n := e.injective (by
  rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring)

theorem subfield_gen [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : axiom_bundle.dim A = g) {n : ℕ} (n0 : n ≠ 0) : ∃ (k : field_structure_def) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * (16 * n)) ∧ (∀ γ : stabilizer_of_intermediate_field k, lattice_reindexing_linear_maps.finite_cover_structure.lie_algebra_slice_axioms_bundle A ε (galois_stabilizer_arithmetic.project_x le γ)) ∧ ε (1 / n) ∈ k ∧
      ∀ γ : stabilizer_of_intermediate_field K, (∀ P : axiom_bundle.main_structure_unitary_approximation_setup A, 8 • P = 0 → γ • P = P) → (∀ ζ : algebraic_closure_Q_galois_stabilizer_arithmetic, ζ ^ (16 * n) = 1 → γ.1 ζ = ζ) → ∀ y ∈ k, γ.1 y = y := by
  have n1 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n0
  have one : ε (1 / (8 * n)) ^ (16 * n) = 1 := by
    rw [← power_sum_product_bound hε, show ((16 * n : ℕ) : ℚ) * (1 / (8 * n)) = 2 by push_cast; field_simp; norm_num]
    refine e.injective ?_
    rw [hε, map_one, ex, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, spec_map_compat⟩ := discriminant_bound_number_field.root_of_unity_extension (K := K) (mul_ne_zero (by norm_num) n0) one
  have z_sub_x_ne_zero : 8 ≠ 0 := by norm_num
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight A z_sub_x_ne_zero
  obtain ⟨K₂, i, le₂, neg_log_V2_weight, h_spec_map_comp⟩ := discriminant_bound_number_field.torsion_extension_criterion
    ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup A)).comp (galois_stabilizer_arithmetic.project_x le₁)) fin (d ▸ (vanishing_ideal_cone_geometry.summand_weight _ A _ z_sub_x_ne_zero).2.le)
    ((lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin).imp fun S k γ => k (galois_stabilizer_arithmetic.project_x le₁ γ))
  have chart_existence : ε (1 / 8) ∈ K₂ := by
    rw [show (1 / 8 : ℚ) = n * (1 / (8 * n)) by field_simp, power_sum_product_bound hε]
    exact pow_mem (le₂ hζ) n
  have extended_model : ε (1 / n) ∈ K₂ := by
    rw [show (1 / n : ℚ) = (8 : ℕ) * (1 / (8 * n)) by push_cast; field_simp, power_sum_product_bound hε]
    exact pow_mem (le₂ hζ) 8
  exact ⟨K₂, i, le₁.trans le₂, neg_log_V2_weight.trans (Nat.mul_le_mul_left _ neg_log_V1_weight), fun γ => ⟨(h_spec_map_comp (galois_stabilizer_arithmetic.project_x le₂ γ)).1 γ.2, γ.2 _ chart_existence⟩, extended_model,
    fun γ a b => (h_spec_map_comp ⟨γ.1, spec_map_compat γ (b _ one)⟩).2 a⟩

theorem tag_of {X : _root_.lattice_reindexing_linear_maps.Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin g)} (z : good_data_structure_galois_lattice_torsion X π W φ l) {k : field_structure_def} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : stabilizer_of_intermediate_field k) a, ∃ a', (∀ i, galois_stabilizer_arithmetic.project_x le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → a' ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _)) {N : ℕ} (theta_nonvanishing_bound : N ≠ 0) :
    ∃ (k' : field_structure_def) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (N ^ (2 * h)).factorial * finrank ℚ k ∧
      (∀ (γ : stabilizer_of_intermediate_field k') a a', N • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → (∀ i, galois_stabilizer_arithmetic.project_x (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _) ∧
      ∀ (γ : stabilizer_of_intermediate_field k) (p : ℕ), p.Prime → ¬ p ∣ N → (∀ (n : ℕ) (P : axiom_bundle.main_structure_unitary_approximation_setup A), ¬ p ∣ n → n • P = 0 → galois_stabilizer_arithmetic.project_x le γ • P = P) → ∀ y ∈ k', γ.1 y = y := by
  obtain ⟨w, hw⟩ := quotient_action_growth.H_det_one ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (Fin 8 → axiom_bundle.main_structure_unitary_approximation_setup A)).comp (galois_stabilizer_arithmetic.project_x le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight A (mul_ne_zero z.iso.ne theta_nonvanishing_bound)
  have kill : ∀ a, N • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → ∀ i, (l * N) • π (φ i a) = 0 := fun a m i => by
    have := z.up _ m i
    rwa [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
  obtain ⟨S, hS⟩ := lie_adjugation_intertwining.finite_set_fixed_point_via_finset (X := A) (s := {P | (l * N) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := discriminant_bound_number_field.torsion_extension_criterion w (torsion_subgroup_finiteness_and_card_bound theta_nonvanishing_bound).1 (torsion_subgroup_finiteness_and_card_bound theta_nonvanishing_bound).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact hw γ a a (funext fun i => hS (galois_stabilizer_arithmetic.project_x le γ) f (π (φ i a)) (kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_, fun γ p hp n f => (fx γ).2 fun y o => ?_⟩
  · exact (hw (galois_stabilizer_arithmetic.project_x le' γ) a a' (funext q)).symm.trans ((fx (galois_stabilizer_arithmetic.project_x le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (N • a)).2 m))
  · obtain ⟨r, l', d, q⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p hp.ne_one
    obtain ⟨t, ht⟩ := prime_power_torsion_and_factorial_bounds.frobenius_composition hp n r o
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have u : w γ (p ^ r • (a : pair_of_rational_vectors (Fin h) ⧸ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin h))) = p ^ r • (a : pair_of_rational_vectors (Fin h) ⧸ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin h)) := hw γ (p ^ r • a) (p ^ r • a) (funext fun i =>
      f (l' * N) (π (φ i (p ^ r • a))) (fun v => ((Nat.Prime.dvd_mul hp).1 v).elim d n) (by
        rw [map_nsmul, map_nsmul, ← mul_smul, show l' * N * p ^ r = l * N by rw [q]; ring]
        exact kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))
    exact (congrArg (w γ) ht).symm.trans ((map_zsmul (w γ) t _).trans ((congrArg (t • ·) u).trans ht))

theorem rational_theta_series {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r m : ℕ} {E : ℚ → k} {θ : pair_of_rational_vectors n → k} (T : theta_function_axiomatization r E θ) (m0 : m ≠ 0) {U : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n}
    (f : ∀ a, (32 * m ^ 2) • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n → U a - a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n) (b : extended_index_type_sieve_bilinear_intersection_axioms n m) : θ (U (project_to_tail b)) = θ (project_to_tail b) := by
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
  obtain ⟨a, ha⟩ : ∃ a : pair_of_rational_vectors n, 2 • m • a = project_to_tail b := ⟨(2 * m : ℚ)⁻¹ • project_to_tail b, by
    rw [← mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, Nat.cast_two, mul_inv_cancel₀ (mul_ne_zero two_ne_zero m1), one_smul]⟩
  have pm := integer_valued_sequences.smul_representative_mem m0 b
  have lm := f a (by
    rw [show 32 * m ^ 2 = 16 * (m * (2 * m)) by ring, mul_smul, mul_smul, mul_smul, ha]
    exact nsmul_mem pm 16)
  obtain ⟨z, hz⟩ := integer_valued_sequences.dot_product_integer_valued_lattice_bilinear_pairing (integer_valued_sequences.mem_2.1 (nsmul_mem lm m)).1 (integer_valued_sequences.mem_2.1 (nsmul_mem lm m)).2
  obtain ⟨y, hy⟩ := integer_valued_sequences.bilinear_form_integer_valued pm lm
  have q : U (project_to_tail b) = project_to_tail b + 2 • m • (U a - a) := by rw [smul_sub, smul_sub, ha, ← map_nsmul, ← map_nsmul, ha, add_sub_cancel]
  have s : cross_term_matrix (project_to_tail b) (m • (U a - a)) = y := by
    rw [← hy]
    simp only [antisymmetric_bilinear_lattice.bilinear_form_equals_definition, map_nsmul, LinearMap.smul_apply]
  rw [q, T.affine_transform _ _ (nsmul_mem (nsmul_mem lm m) 2), character_sum_periodicity.ev T (t := 0) (2 * z + y) ?_, antisymmetric_bilinear_lattice.e_zero_eq_one_antisymmetric_bilinear_lattice T, one_mul]
  generalize m • (U a - a) = v at hz s
  simp only [antisymmetric_bilinear_lattice.bilinear_form_equals_definition, map_nsmul, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul] at s ⊢
  push_cast
  linear_combination 4 * hz + 2 * s
end theta_abelian_variety_heights.P.bounded_field_extension_and_theta

open galois_stabilizer_arithmetic Module vanishing_ideal_cone_geometry in
theorem theta_abelian_variety_heights.P.duality_galois_fixed_point_conclusion (t : theta_abelian_variety_heights.growack_function_properties) (preliminaries_imply_period_matrix_exists : theta_abelian_variety_heights.period_matrix_exists) (sc_iterate_predicate : theta_abelian_variety_heights.abelian_variety_realization) (sh : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_main_existence) : theta_abelian_variety_heights.galois_fixed_point_via_factorial_coprime_primes := by
  intro K _ A m c
  have e : theta_abelian_variety_heights.Q →+* ℂ := (IsAlgClosed.lift : theta_abelian_variety_heights.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := preliminaries_imply_period_matrix_exists K A m c e
  obtain ⟨M, i, X, π, rfl, b, and_of_pred⟩ := sc_iterate_predicate K (theta_abelian_variety_heights.to_algebra_object A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, torus_section, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, ex_mem_degree_sum, lw⟩ := z.ad_equiv_t_scalar_action
  have q := (prime_power_torsion_and_factorial_bounds.sigma_tendsto_at_top A.dim _ _ (t.2.1 0 A.dim) rfl).trans (t.2.2.1 0 A.dim _ le_rfl)
  have v0 : theta_abelian_variety_heights.conditional_on_K_parameters (8 * A.dim) ≠ 0 := mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ theta_abelian_variety_heights.conditional_on_K_parameters (8 * A.dim) → ∀ a b, ¬ p ∣ 2 ^ a * theta_abelian_variety_heights.conditional_on_K_parameters (8 * A.dim) ^ b := fun p hp h => prime_power_torsion_and_factorial_bounds.prime_not_dividing_power_product hp h
  replace q : ((32 * theta_abelian_variety_heights.conditional_on_K_parameters (8 * A.dim) ^ 2) ^ (2 * (8 * A.dim))).factorial * ((8 ^ (2 * A.dim)).factorial * (16 * theta_abelian_variety_heights.conditional_on_K_parameters (8 * A.dim) ^ 2)) ≤ theta_abelian_variety_heights.iterated_power_tower_bounded_height_finiteness 1 A.dim := q
  generalize theta_abelian_variety_heights.conditional_on_K_parameters (8 * A.dim) = v at q v0 nd ⊢
  have theta_nonvanishing_bound : 32 * v ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 v0)
  obtain ⟨k, _, le, deg, fx, root_of_mapped_polynomial, make_tuple⟩ := bounded_field_extension_and_theta.subfield_gen hε em.tr.dim (pow_ne_zero 2 v0)
  obtain ⟨k', _, le', truncation_totalDegree_bound, fx', h_truncation_remainder⟩ := bounded_field_extension_and_theta.tag_of z le (fun γ a => by
    obtain ⟨N, theta_nonvanishing_bound, hN⟩ := vanishing_ideal_cone_geometry.integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨U, ac, hU⟩ := lw _ (torus_section _ (fx γ)) N theta_nonvanishing_bound
    exact ⟨U a, hU a hN, ac.1 a⟩) theta_nonvanishing_bound
  have c0 : κ ≠ 0 := fun z => ex_mem_degree_sum.sg.vector_x_one_ne_zero (m := 4) (by decide) (by norm_num) (replace_form 0) (funext fun b => by rw [lattice_reindexing_linear_maps.torsion_character_quotient_representation.kernel_evaluation_formula_torsion_character_quotient_representation ex_mem_degree_sum, z, zero_mul]; rfl)
  have T : theta_function_axiomatization 2 ε θ := theta_function_axiomatization.independence_descend e.injective (RingHom.id _) c0 (by simpa only [ex_mem_degree_sum.ex, ← ex_mem_degree_sum.coefficient_true_branch] using linear_form_preservation ex_mem_degree_sum.sg two_ne_zero)
  have mem : ∀ b : ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin (8 * A.dim)) v, ∃ x : k', algebraMap k' theta_abelian_variety_heights.Q x = θ (project_to_tail b) := fun b =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k') (θ (project_to_tail b))).2 fun σ => by
      obtain ⟨U, ac, hU⟩ := lw _ (torus_section _ (fx (theta_abelian_variety_heights.implies_4 le' σ))) _ theta_nonvanishing_bound
      exact (ac.2 _ (integer_valued_sequences.up ((dvd_pow_self v two_ne_zero).mul_left 32) (integer_valued_sequences.smul_representative_mem v0 b))).1.trans
        (bounded_field_extension_and_theta.rational_theta_series T v0 (fun a o => fx' (theta_abelian_variety_heights.implies_4 le_rfl σ) a _ o (hU a o)) b)
  choose x hx using mem
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, reduction_map_nonvanishing_coefficient := i, emb := em, and_of_pred := and_of_pred, un := z, shear_map := s, ex_mem_degree_sum := ex_mem_degree_sum, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (theta_abelian_variety_heights.implies_4 le' σ)).1 P o, law := fun σ N theta_nonvanishing_bound => ?_ },
    ⟨W, e.comp (algebraMap k' theta_abelian_variety_heights.Q), x, ex_mem_degree_sum.sg, ⟨⟨_, le' root_of_mapped_polynomial⟩, (hε _).trans (by push_cast; rfl)⟩, κ, c0, funext fun b => ?_⟩, rfl, rfl,
    fun γ p hp n f g => h_truncation_remainder ⟨γ.1, make_tuple γ (fun P => f 8 P (by simpa using nd p hp n 3 0)) fun ζ => g _ ζ (nd p hp n 4 2)⟩ p hp (nd p hp n 5 2) f⟩
  · refine truncation_totalDegree_bound.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ (16 * v ^ 2), ← mul_assoc _ (16 * v ^ 2), ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (torus_section _ (fx (theta_abelian_variety_heights.implies_4 le' σ))) (32 * N) (mul_ne_zero (by norm_num) theta_nonvanishing_bound)
    exact ⟨U, ac, fun a o => fx' (theta_abelian_variety_heights.implies_4 le_rfl σ) a _ (integer_valued_sequences.up (dvd_mul_right 32 _) o) (hU a (integer_valued_sequences.up (dvd_mul_right 32 N) o)),
      fun a o => hU a (integer_valued_sequences.up (dvd_mul_left N 32) o)⟩
  · have r : ring_automorphism_lifting.K.scaled_y0 b = replace_form (project_to_tail b) := by ext <;> simp [ring_automorphism_lifting.K.scaled_y0, replace_form, project_to_tail]
    show ring_automorphism_lifting.K.relation_data_fast_growing_bounds_algebraic W (ring_automorphism_lifting.K.scaled_y0 b) = κ * e (algebraMap k' theta_abelian_variety_heights.Q (x b))
    rw [r, ex_mem_degree_sum.coefficient_true_branch, hx]
