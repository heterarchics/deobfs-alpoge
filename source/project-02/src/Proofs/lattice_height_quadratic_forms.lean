import Proofs.lattice_bilinear_integrality
import Proofs.symplectic_matrix_factorization
import Proofs.bounded_degree_kernel
import Proofs.alternating_form_decomposition
import Proofs.bounded_height_integer
import Proofs.matrix_factorization_height

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

open Matrix NumberField Module

theorem matrix_integral_factorization_condition_holds {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) : matrix_factorization_property_matrix_quadratic_forms Ω Ω 1 :=
  ⟨1, le_rfl, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
    multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms

theorem theta_series_is_kappa_times_periodic.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : theta_series_is_kappa_times_periodic H Ω) (le : H ≤ H') :
    theta_series_is_kappa_times_periodic H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open Matrix Module NumberField

theorem existence_of_lattice_with_property_P_matrix_quadratic_forms_3 {K L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField L] {e ε g D n}
    (Y : shimura_data_gaussian_sum_identities K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : field_fixing_subgroup L, fixed_by_scalar_annihilator_gaussian_sum_identities Y.Φ (restrict_embedding_to_smaller_subalgebra le γ) 32) (hL : finrank ℚ L ≤ n ∧
      (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (automorphism_separating_valuation : ∀ (w : valuation_subring_data_reduced_basis_valuation L) (E : height_one_prime_structure w) (γ : field_fixing_subgroup L), n < E.p →
      near_identity_mod_p E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      fixed_by_scalar_annihilator_gaussian_sum_identities Y.Φ (restrict_embedding_to_smaller_subalgebra le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) →
        Prop} (hP : bounded_degree_kernel_property D n P) :
    ∃ Λ, P Λ ∧ isomorphic_lattices Λ (lattice_from_matrix_cols Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ :=
    hensel_lift_transcendence.existence_of_injective_homomorphism (Φ := Y.Φ.comp (restrict_embedding_to_smaller_subalgebra le)) Y.half_dim_intersection fun γ a _ o => by
    obtain ⟨c, q⟩ := multivariate_ideal_membership.galois_equiv_quadratic_form_ratio Y (fix γ) o
    obtain ⟨s, -, hs⟩ := hensel_lift_transcendence.form_proportional_to_exponential Y.half_dim_intersection a
    refine ⟨c, fun c0 =>
      (hensel_lift_transcendence.form_preserves_polarization_subgroup Y.half_dim_intersection).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b =>
        ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : topological_krull_dim_nat_etale_derivations_galois_spectrum B = g :=
    (b₁.finrank_equals_index_count (hensel_lift_transcendence.form_preserves_polarization_subgroup Y.half_dim_intersection)).trans (by simp)
  obtain ⟨a⟩ := uniformization_conjecture_etale_derivations_galois_spectrum_3 L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L alg_closure_Q))
  obtain ⟨T, hT⟩ := b₁.continuous_equiv_from_sections (hensel_lift_transcendence.form_preserves_polarization_subgroup Y.half_dim_intersection) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F,
    h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : height_one_prime_structure w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.divisibility_iff_associated _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p :=
      (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.divisibility_iff_associated _).1 ((height_one_prime_structure.divisibility_iff_associated ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ :=
      b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _),
      y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (automorphism_separating_valuation w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by
    simp [fromCols_mulVec, shifted_momentum]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, shifted_momentum]; rfl) o⟩⟩

theorem lattice_existence_with_height_bound (b n : ℕ) : bounded_degree_kernel_property b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ,
    lattice_bijection_property Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c →
      ∃ (L : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField L) (z : height_data_structure_matrix_quadratic_forms (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ discriminant_bound_number_field.degree_bound_explicit c ∧
        Real.log |(discr L : ℝ)| ≤ (discriminant_bound_number_field.discriminant_log_bound_coefficient (discriminant_bound_number_field.degree_bound_explicit c) *
          (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, bounded_degree_kernel_property (factorial_power_bound_matrix_quadratic_forms_2 b) (aux_bn_exponential_bound b n) P →
      ∃ Λ', P Λ' ∧ isomorphic_lattices Λ' (lattice_from_matrix_cols (block_diagonal_submatrix_matrix_quadratic_forms_2 Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : alg_closure_Q →+* ℂ, e.comp (algebraMap K alg_closure_Q) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K alg_closure_Q := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : alg_closure_Q →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨_, _, X, π, k⟩ :=
    hensel_lift_transcendence.existence_of_shimura_datum (g := topological_krull_dim A) (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_sl2_point, h_evaluation, sl2_eval_result⟩ :=
    hensel_lift_transcendence.matrix_factorization_and_linear_maps_existence (n := Fin (8 * topological_krull_dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ :=
    hensel_lift_transcendence.matrix_projection_and_kernel_characterization k z.sg z₂ z₃ h_evaluation h_sl2_point sl2_eval_result (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker :=
    (uniformization_kernel_dense_etale_derivations_galois_spectrum_3 K (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have haar_measure_def : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have chart_map_choice : Q * N = 1 := countable_lattice_implies_identity (Λ := u.ker) haar_measure_def fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, chart_map_choice, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ z_sub_x_ne_zero hc hM => ?_, fun P hP =>
      ?_⟩
  · obtain ⟨S, out, size⟩ := existence_bounded_place_set K n
    obtain ⟨L, _, y, e, deg, affine_ratio_map⟩ :=
      construct_number_field_with_discriminant_bound (hb.trans hc) (hA.trans hc) M₀ hM z_sub_x_ne_zero
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by
        omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, affine_ratio_map.trans (discriminant_inequality_bound hK size).2⟩
  obtain ⟨φ', z', restrict_to_left_component⟩ := exists_extended_witness_with_invariant z
  have house_one_le_one_house_function_and_theta_polynomials : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, complex_exponential_factor, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, spec_map_compat⟩ := discriminant_bound_number_field.root_of_unity_field_extension (K := K) (by norm_num) house_one_le_one_house_function_and_theta_polynomials
  have z_sub_x_ne_zero : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := torsion_kernel_finite torsion_surjective_and_cardinality
    (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) z_sub_x_ne_zero
  obtain ⟨K₂, _, le₂, neg_log_V2_weight, h_spec_map_comp⟩ := discriminant_bound_number_field.galois_fixed_field_existence_discriminant_bound_number_field
    ((DistribMulAction.toAddMonoidEnd (field_fixing_subgroup K) (height_one_spectrum_adic (hensel_lift_transcendence.extract_abelian_variety_from_morphism A))).comp
      (restrict_embedding_to_smaller_subalgebra le₁)) fin
    ((torsion_surjective_and_cardinality _ (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) _ z_sub_x_ne_zero).2.le.trans
      (Nat.pow_le_pow_right z_sub_x_ne_zero.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((finite_set_stabilizer fin).imp fun S k γ => k (restrict_embedding_to_smaller_subalgebra le₁ γ))
  obtain ⟨Y, sym_implies, hY⟩ := abelian_lift_reduction_mod_p z' (le₁.trans le₂) fun γ =>
    restrict_to_left_component _ (z₁ _ ⟨(h_spec_map_comp (restrict_embedding_to_smaller_subalgebra le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, h_le_scaled, h_torsion_bound_2, torsion_ext_bound⟩ :=
    discriminant_bound_number_field.galois_fixed_field_existence_discriminant_bound_number_field Y.Φ (torsion_subgroup_finite_bound h32).1
    ((torsion_subgroup_finite_bound h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.valuation_to_absolute_value_valuation_norm_height_bounds.cont _ h32)
  have deg : finrank ℚ L ≤ factorial_power_bound_matrix_quadratic_forms_2 b := (h_torsion_bound_2.trans (Nat.mul_le_mul_left _ (neg_log_V2_weight.trans
    (Nat.mul_le_mul_left _ (neg_log_V1_weight.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have sigma_tendsto_at_top : 32 * b + 2 ≤ factorial_power_bound_matrix_quadratic_forms_2 b := le_add_self
  have unit_product_from_list {w : valuation_subring_data_reduced_basis_valuation K} (E : height_one_prime_structure w) (lt : n < E.p) {γ : field_fixing_subgroup K}
    (h : near_identity_mod_p E.e 1 γ.1) (a : ℕ) (R : height_one_spectrum_adic (hensel_lift_transcendence.extract_abelian_variety_from_morphism A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R :=
        good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.divisibility_iff_associated _).1 d))
  obtain ⟨S, s₁, s₂⟩ := existence_bounded_place_set K n
  have affine_ratio_map := log_discriminant_upper_bound_discriminant_bound_number_field deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : height_one_prime_structure w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j :=
      fun c => hf ((E.divisibility_iff_associated _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := spec_map_compat γ (automorphism_fixes_roots E (fun d =>
      odd 4 (Int.natCast_dvd_natCast.1 ((E.divisibility_iff_associated _).1 d))) h house_one_le_one_house_function_and_theta_polynomials)
    have h₂ := (h_spec_map_comp ⟨γ.1, h₁⟩).2 fun R => unit_product_from_list E (s₁ w hw F) h _ R (odd 3)
    exact (torsion_ext_bound ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (unit_product_from_list E (s₁ w hw F) h) _ (odd 5))
  exact sym_implies ▸ existence_of_lattice_with_property_P_matrix_quadratic_forms_3 Y h_le_scaled (fun γ => (torsion_ext_bound (restrict_embedding_to_smaller_subalgebra h_le_scaled γ)).1 γ.2)
    ⟨le_add_right (le_add_right deg),
    le_add_left (bound_integer_abs_via_log_inequality hK s₂ affine_ratio_map)⟩ (le_trans (by omega) sigma_tendsto_at_top) deg (fun w E γ lt h =>
      hY (restrict_embedding_to_smaller_subalgebra h_le_scaled γ) _ E.prime.out
        (unit_product_from_list (w := valuation_subring_data_reduced_basis_valuation.height_one_spectrum_ideal_padic_norm_valuation_ideals (E.e.comp (algebraMap K alg_closure_Q))) ⟨E.p, E.e, fun _ =>
        Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module

theorem lattice_transform_existence {a n b M : ℕ} (hM : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    bounded_degree_kernel_property a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g →
      ℂ)),
      valid_kahler_potential W → (∀ z, z ∈ lattice_from_matrix_cols W ↔ T z ∈ Λ) →
        ∃ (L : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField L) (z : height_data_structure_matrix_quadratic_forms g M L), z.Ω = W ∧
        finrank ℚ L ≤ discriminant_bound_number_field.degree_bound_explicit b ∧
          Real.log |(discr L : ℝ)| ≤ (discriminant_bound_number_field.discriminant_log_bound_coefficient (discriminant_bound_number_field.degree_bound_explicit b) *
            (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW energy_vector
  obtain ⟨S, out, size⟩ := existence_bounded_place_set K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ :=
    hensel_lift_transcendence.existence_with_torsion_condition (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (g := topological_krull_dim A)
    (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((energy_vector z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (energy_vector _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, affine_ratio_map⟩ :=
    construct_number_field_with_discriminant_bound (ha.trans hn) (hA.trans hn) hM hb z_sub_x_ne_zero
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (k.trivial_lift_construction one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.trivial_lift_galois_compatibility one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, affine_ratio_map.trans (discriminant_inequality_bound hK size).2⟩

theorem log_height_bound_matrix_quadratic_forms_4.log_height_upper_bound_matrix_quadratic_forms_5 {g M c D Y : ℕ} {C : ℕ → ℕ} (h : log_height_bound_matrix_quadratic_forms_4 g M C) {L : intermediate_field_Q_galois_automorphisms_alg_closure}
    [NumberField L]
    (z : height_data_structure_matrix_quadratic_forms g M L) (hc : C (finrank ℚ L) ≤ c) (affine_ratio_map : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

end matrix_quadratic_forms

end
