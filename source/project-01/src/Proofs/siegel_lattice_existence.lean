import Proofs.block_diagonal_complexity
import Proofs.integer_matrix_lattice_identity
import Proofs.height_integer_relations
import Proofs.lattice_subgroup_factorization
import Proofs.field_degree_discriminant_bound
import Proofs.theta_quadratic_scaling

namespace matrix_quadratic_forms_2

open discriminant_bound_number_field galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure NumberField

theorem siegel_extend_solution {K M : field_structure_def} [NumberField K] [NumberField M] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e ε g l h}
    {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : good_data_structure_galois_lattice_torsion X π W φ l) : ∃ ψ : Fin 4 × Fin 8 → _, good_data_structure_galois_lattice_torsion X π (block_diagonal_submatrix_matrix_quadratic_forms_2 W) ψ l ∧ ∀ γ, morphism_data_spectral_diophantine_framework ε π φ γ → morphism_data_spectral_diophantine_framework ε π ψ γ := by
  let q := fin_mul_four_equiv_sigma h
  have rr : ∀ a, linear_map_precompose_q q.symm (linear_map_precompose_q q a) = a := reindex_lattice_inverse_left q.symm
  have l₁ : matrix_equivalence_via_linear_map (block_diagonal_submatrix_matrix_quadratic_forms_2 W) (blockDiagonal' fun _ : Fin 4 => W) (linear_map_precompose_q q.symm) := by
    simpa [block_diagonal_submatrix_matrix_quadratic_forms_2, q] using matrix_submatrix_equiv q.symm (block_diagonal_submatrix_matrix_quadratic_forms_2 W)
  have mem : ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _, ∀ k, proj_comp_distrib k (linear_map_precompose_q q.symm a) ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ := fun a o => membership_sigma_iff_fiberwise.1 (reindex_maps_lattice_into q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ proj_comp_distrib x.1 ∘ₗ linear_map_precompose_q q.symm, ⟨z.sc_iterate_predicate, property_preserved_under_submatrix q (block_diagonal_preserves_property_sigma_decomposition_and_lattice fun _ => z.sg), ⟨fun x => composition_preserves_relation_lattice_reindexing_linear_maps
    (composition_preserves_relation_lattice_reindexing_linear_maps l₁ (block_diag_inj_is_linear_map_i x.1)) (z.iso.lin x.2), fun a b => ?_, z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ => ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← inner_preserved_under_reindex q.symm a b, bilinear_form_sigma_decomp]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.mvpoly_eq_sum_monomials_from_support fun i => x (k, i)
    exact ⟨linear_map_precompose_q q (lift_concat a), fun y => (congrArg (fun b => φ y.2 (proj_comp_distrib y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [reindex_lattice_inverse_left] using reindex_maps_lattice_into q (membership_sigma_iff_fiberwise.2 fun k => z.low (proj_comp_distrib k (linear_map_precompose_q q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, sum_problem_instance_parameters⟩ := k N U d u
  refine ⟨linear_map_precompose_q q ∘ₗ block_diagonal_linear_map_sigma_decomposition_and_lattice (fun _ => U') ∘ₗ linear_map_precompose_q q.symm, fun x a => ?_, fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, block_diag_inj_apply_linear_map, u₁]
  · have := reindex_maps_lattice_into q ((membership_sigma_iff_fiberwise (a := block_diagonal_linear_map_sigma_decomposition_and_lattice (fun _ => U') (linear_map_precompose_q q.symm a) - linear_map_precompose_q q.symm a)).2 fun k => by
      rw [map_sub, block_diag_inj_apply_linear_map]
      exact sum_problem_instance_parameters _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, reindex_lattice_inverse_left] at this

theorem log_bound_on_integer {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧ a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) : b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

theorem existence_of_dim_g_field_with_property {K L : field_structure_def} [NumberField K] [NumberField L] {e ε g n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : stabilizer_of_intermediate_field L, phi_power_extension Y.Φ (galois_stabilizer_arithmetic.project_x le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ n)
    (galois_fixed_matrix_entries : ∀ (w : rule_entry L) (E : padic_data w) (γ : stabilizer_of_intermediate_field L), n < E.p → p_adic_power_condition E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      phi_power_extension Y.Φ (galois_stabilizer_arithmetic.project_x le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : bounded_dim_predicate n P) :
    ∃ Λ, P Λ ∧ isomorphic_lattices Λ (lattice_from_period_matrix_abelian_variety_classification Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := torsion_character_quotient_representation.existence_with_galois_condition (Φ := Y.Φ.comp (galois_stabilizer_arithmetic.project_x le)) Y.ex_mem_degree_sum fun γ a _ o => by
    obtain ⟨c, q⟩ := finite_cover_structure.galois_equivariance_of_theta Y (fix γ) o
    obtain ⟨s, -, hs⟩ := torsion_character_quotient_representation.gaussian_sum_symmetry_identity Y.ex_mem_degree_sum a
    refine ⟨c, fun c0 => (torsion_character_quotient_representation.tor Y.ex_mem_degree_sum).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : axiom_bundle.dim B = g := (b₁.dim (torsion_character_quotient_representation.tor Y.ex_mem_degree_sum)).trans (by simp)
  obtain ⟨a⟩ := kz_exponential_property_holds L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨T, hT⟩ := b₁.exp (torsion_character_quotient_representation.tor Y.ex_mem_degree_sum) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hL hg (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : padic_data w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.divisibility_iff_dvd _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.divisibility_iff_dvd _).1 ((padic_data.divisibility_iff_dvd ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (galois_fixed_matrix_entries w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, ring_automorphism_lifting.K.affine_transform]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, ring_automorphism_lifting.K.affine_transform]; rfl) o⟩⟩

def bounding_function_n (n : ℕ) : ℕ := (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

theorem complexity_prop_asserted : complexity_prop := by
  have hc : Computable bounding_function_n := by
    unfold bounding_function_n
    fun_prop
  have ht := discriminant_log_bound_coefficient_is_computable
  refine ⟨fun n => bounding_function_n n + 3 ^ (discriminant_log_bound_coefficient (bounding_function_n n) * (n * n.factorial + n + 1)), by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  beta_reduce
  obtain ⟨e, rfl⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨_, _, X, π, k⟩ := number_field_bracketing_existence (g := galois_stabilizer_spec.dim A) (embed_real_vector A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_sl2_point, h_evaluation, sl2_eval_result⟩ := evaluation_of_sl2_at_point (n := Fin (8 * galois_stabilizer_spec.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := matrix_factorization_kernel_characterization k z.sg z₂ z₃ h_evaluation h_sl2_point sl2_eval_result (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (tangent_space_surjectivity_main_result K (embed_real_vector A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have homogeneous_independent_count_bound : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have exists_linear_retraction_norm_and_integral_dependence : Q * N = 1 := rectangular_lattice_product_is_identity (Λ := u.ker) homogeneous_independent_count_bound fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, exists_linear_retraction_norm_and_integral_dependence, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun P hP => ?_⟩
  obtain ⟨φ', z', torus_section⟩ := siegel_extend_solution z
  have house_one_le_one_house_function_and_theta_polynomials : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, spec_map_compat⟩ := root_of_unity_extension (K := K) (by norm_num) house_one_le_one_house_function_and_theta_polynomials
  have z_sub_x_ne_zero : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight (embed_real_vector A) z_sub_x_ne_zero
  obtain ⟨K₂, _, le₂, neg_log_V2_weight, h_spec_map_comp⟩ := torsion_extension_criterion
    ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup (embed_real_vector A))).comp (galois_stabilizer_arithmetic.project_x le₁)) fin
    ((vanishing_ideal_cone_geometry.summand_weight _ (embed_real_vector A) _ z_sub_x_ne_zero).2.le.trans (Nat.pow_le_pow_right z_sub_x_ne_zero.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin).imp fun S k γ => k (galois_stabilizer_arithmetic.project_x le₁ γ))
  obtain ⟨Y, sym_implies, hY⟩ := exists_tate_curve_reduced z' (le₁.trans le₂) fun γ =>
    torus_section _ (z₁ _ ⟨(h_spec_map_comp (galois_stabilizer_arithmetic.project_x le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, h_le_scaled, h_torsion_bound_3, torsion_ext_bound⟩ := torsion_extension_criterion Y.Φ (torsion_subgroup_finiteness_and_card_bound h32).1 ((torsion_subgroup_finiteness_and_card_bound h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * n) by omega))) (Y.to_algebra_object.cont _ h32)
  have deg : finrank ℚ L ≤ bounding_function_n n := (h_torsion_bound_3.trans (Nat.mul_le_mul_left _ (neg_log_V2_weight.trans
    (Nat.mul_le_mul_left _ (neg_log_V1_weight.trans (Nat.mul_le_mul_right _ hK.1)))))).trans le_self_add
  have sigma_tendsto_at_top : 32 * n + 2 ≤ bounding_function_n n := le_add_self
  have unit_product_from_list {w : rule_entry K} (E : padic_data w) (lt : n < E.p) {γ : stabilizer_of_intermediate_field K} (h : p_adic_power_condition E.e 1 γ.1) (a : ℕ) (R : axiom_bundle.main_structure_unitary_approximation_setup (embed_real_vector A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.divisibility_iff_dvd _).1 d))
  obtain ⟨S, s₁, s₂⟩ := finite_split_primes_bound K n
  have field_sum_sq_bound := discriminant_log_upper_bound deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : padic_data w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.divisibility_iff_dvd _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := spec_map_compat γ (grid_pair.frobenius_fixed_point_root_unity E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.divisibility_iff_dvd _).1 d))) h house_one_le_one_house_function_and_theta_polynomials)
    have h₂ := (h_spec_map_comp ⟨γ.1, h₁⟩).2 fun R => unit_product_from_list E (s₁ w hw F) h _ R (odd 3)
    exact (torsion_ext_bound ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (unit_product_from_list E (s₁ w hw F) h) _ (odd 5))
  exact sym_implies ▸ existence_of_dim_g_field_with_property Y h_le_scaled (fun γ => (torsion_ext_bound (galois_stabilizer_arithmetic.project_x h_le_scaled γ)).1 γ.2) ⟨deg.trans le_self_add,
    le_add_left (log_bound_on_integer hK s₂ field_sum_sq_bound)⟩ (le_add_right (le_trans (by omega) sigma_tendsto_at_top)) (fun w E γ lt h =>
      hY (galois_stabilizer_arithmetic.project_x h_le_scaled γ) _ E.prime.out (unit_product_from_list (w := padic_norm_roots_of_unity.height_one_ideal (E.e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right (le_trans (by omega) sigma_tendsto_at_top)) lt) h)) hP

end matrix_quadratic_forms_2
