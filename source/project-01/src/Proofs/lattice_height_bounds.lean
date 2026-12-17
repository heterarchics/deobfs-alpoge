import Proofs.computable_lattice_degree_bound
import Proofs.siegel_lattice_existence
import Proofs.lattice_quadratic_forms
import Proofs.isotropic_lattice_decomp
import Proofs.computable_classification
import Proofs.bezout_auxiliary_structure

namespace matrix_quadratic_forms_2

theorem bounded_height_representation_matrix_quadratic_forms.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : bounded_height_representation_matrix_quadratic_forms H Ω) (le : H ≤ H') : bounded_height_representation_matrix_quadratic_forms H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open discriminant_bound_number_field galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure NumberField

theorem number_field_lattice_existence {K L : field_structure_def} [NumberField K] [NumberField L] {e ε g D n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : stabilizer_of_intermediate_field L, phi_power_extension Y.Φ (galois_stabilizer_arithmetic.project_x le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (galois_fixed_matrix_entries : ∀ (w : rule_entry L) (E : padic_data w) (γ : stabilizer_of_intermediate_field L), n < E.p → p_adic_power_condition E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      phi_power_extension Y.Φ (galois_stabilizer_arithmetic.project_x le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : bounded_number_field_property D n P) :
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
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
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

def auxiliary_bound_expression_matrix_quadratic_forms (b n : ℕ) : ℕ := bounding_function_n b + n + 3 ^ (discriminant_log_bound_coefficient (bounding_function_n b) * (n * n.factorial + n + 1))

theorem matrix_lattice_dichotomy (b n : ℕ) : bounded_number_field_property b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, is_polarizable_by Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c → ∃ (L : field_structure_def) (_ : NumberField L) (z : theta_data_structure (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ power_tower_base c ∧
        Real.log |(discr L : ℝ)| ≤ (discriminant_log_bound_coefficient (power_tower_base c) * (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, bounded_number_field_property (bounding_function_n b) (auxiliary_bound_expression_matrix_quadratic_forms b n) P →
      ∃ Λ', P Λ' ∧ isomorphic_lattices Λ' (lattice_from_period_matrix_abelian_variety_classification (block_diagonal_submatrix_matrix_quadratic_forms_2 Ω)) := by
  intro K _ A σ U t u hb hA hK good x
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
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ z_sub_x_ne_zero hc hM => ?_, fun P hP => ?_⟩
  · obtain ⟨S, out, size⟩ := finite_split_primes_bound K n
    obtain ⟨L, _, y, e, deg, field_sum_sq_bound⟩ := number_field_extension_with_discriminant_bound (hb.trans hc) (hA.trans hc) M₀ hM z_sub_x_ne_zero
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, field_sum_sq_bound.trans (discriminant_inequality_bound hK size).2⟩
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
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.to_algebra_object.cont _ h32)
  have deg : finrank ℚ L ≤ bounding_function_n b := (h_torsion_bound_3.trans (Nat.mul_le_mul_left _ (neg_log_V2_weight.trans
    (Nat.mul_le_mul_left _ (neg_log_V1_weight.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have sigma_tendsto_at_top : 32 * b + 2 ≤ bounding_function_n b := le_add_self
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
  exact sym_implies ▸ number_field_lattice_existence Y h_le_scaled (fun γ => (torsion_ext_bound (galois_stabilizer_arithmetic.project_x h_le_scaled γ)).1 γ.2) ⟨le_add_right (le_add_right deg),
    le_add_left (log_bound_on_integer hK s₂ field_sum_sq_bound)⟩ (le_trans (by omega) sigma_tendsto_at_top) deg (fun w E γ lt h =>
      hY (galois_stabilizer_arithmetic.project_x h_le_scaled γ) _ E.prime.out (unit_product_from_list (w := padic_norm_roots_of_unity.height_one_ideal (E.e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module discriminant_bound_number_field galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure generic_point_structure

theorem bounded_lattice_from_property {a n b M : ℕ} (hM : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    bounded_number_field_property a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      ring_automorphism_lifting.K.symmetric_positive_definite_imaginary W → (∀ z, z ∈ lattice_from_period_matrix_abelian_variety_classification W ↔ T z ∈ Λ) → ∃ (L : field_structure_def) (_ : NumberField L) (z : theta_data_structure g M L), z.Ω = W ∧
        finrank ℚ L ≤ power_tower_base b ∧
          Real.log |(discr L : ℝ)| ≤ (discriminant_log_bound_coefficient (power_tower_base b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW lattice_span
  obtain ⟨S, out, size⟩ := finite_split_primes_bound K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((lattice_span z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (lattice_span _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, field_sum_sq_bound⟩ := number_field_extension_with_discriminant_bound (ha.trans hn) (hA.trans hn) hM hb z_sub_x_ne_zero
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.unit_is_type_fn one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.torus_section one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, field_sum_sq_bound.trans (discriminant_inequality_bound hK size).2⟩

theorem height_bound_property_matrix_quadratic_forms_2.log_height_quadratic_bound {g M c D Y : ℕ} {C : ℕ → ℕ} (h : height_bound_property_matrix_quadratic_forms_2 g M C) {L : field_structure_def} [NumberField L]
    (z : theta_data_structure g M L) (hc : C (finrank ℚ L) ≤ c) (field_sum_sq_bound : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

theorem computable_height_function_existence {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : height_bound_family M C) (level : ∀ g, bounding_constant_definition g ∣ M g) (b : ℕ) :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, bounded_number_field_property b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
      is_polarizable_by Λ Ω ∧ bounded_height_representation_matrix_quadratic_forms (H n) Ω ∧ star_analytic_gauge_data (extend_omega Ω) j ∧ bounded_integral_multiples j (-J _ ℤ) (H n) := by
  obtain ⟨S, hS, s⟩ := conditional_set_family
  obtain ⟨m, hm⟩ := ((Set.finite_Iic (32 * b)).image M).bddAbove
  generalize hD : power_tower_base (bounding_function_n b + m) = D
  obtain ⟨c, hc⟩ := (((Set.finite_Iic (32 * b)).prod (Set.finite_Iic D)).image fun x => C x.1 x.2).bddAbove
  obtain ⟨e, he⟩ := ((Set.finite_Iic (32 * b)).image fun g => M g ^ g * M g ^ g * (M g ^ g * M g ^ g)).bddAbove
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map computability_bounded_lists_params (galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_list_length_computable_function_closure_5 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      discriminant_log_bound_coefficient D * (auxiliary_bound_expression_matrix_quadratic_forms b n * (auxiliary_bound_expression_matrix_quadratic_forms b n).factorial + auxiliary_bound_expression_matrix_quadratic_forms b n + 1) := by
    have : Computable (auxiliary_bound_expression_matrix_quadratic_forms b) := by
      unfold auxiliary_bound_expression_matrix_quadratic_forms
      generalize discriminant_log_bound_coefficient _ = τ
      generalize bounding_function_n b = d
      fun_prop
    generalize discriminant_log_bound_coefficient D = τ, auxiliary_bound_expression_matrix_quadratic_forms b = P at this ⊢
    exact ⟨fun n => τ * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c * (1 + Y n) + D)) + 1) ^ e + 16 * b) + 3 ^ (c * (1 + Y n) + D), by fun_prop,
    fun n K _ A σ U t u hb hA hK good x => ?_⟩
  have g₁ : 8 * galois_stabilizer_spec.dim A ≤ 32 * b := by omega
  have g₄ : 8 * galois_stabilizer_spec.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := matrix_lattice_dichotomy b n K A σ U t u hb hA hK good x
  obtain ⟨j, affine_transform, pr⟩ := polarized_implies_complex_structure_exists factor.1
  refine ⟨Ω, j, factor, ?_, affine_transform, ?_⟩
  · obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * galois_stabilizer_spec.dim A)
    obtain ⟨L, _, z, rfl, deg, field_sum_sq_bound⟩ := own _ (bounding_function_n b + m) M₀ z_sub_x_ne_zero
      (le_add_right (le_add_left (by omega))) (le_add_left (hm ⟨_, g₁, rfl⟩))
    rw [hD] at deg field_sum_sq_bound
    have le : n ≤ auxiliary_bound_expression_matrix_quadratic_forms b n := le_add_right le_add_self
    exact (z.period_matrix_height_bound M₀ z_sub_x_ne_zero (le_add_left deg) (θ.log_height_quadratic_bound z (hc ⟨(_, _), ⟨g₁, deg⟩, rfl⟩)
      (field_sum_sq_bound.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * galois_stabilizer_spec.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (bounded_lattice_from_property (b := bounding_function_n b + m) M₀ z_sub_x_ne_zero le_self_add
    (le_add_left (hm ⟨_, g₄, rfl⟩)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (affine_transform.shifted_n.isotropic_implies_rank_bound
    (H := 3 ^ (c * (1 + Y n) + D)) M₀ z_sub_x_ne_zero (level _) (le_add_right ?_) fun V ⟨hV, N, hN, lattice_span⟩ => ?_)).mono le_self_add
  · rw [height_bound_exponent_matrix_quadratic_forms, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he ⟨_, g₄, rfl⟩))
  obtain ⟨L, _, z, rfl, deg, field_sum_sq_bound⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [lattice_span, ← lattice_mem_iff_integer_combination_matrix_quadratic_forms, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg field_sum_sq_bound
  rw [← y] at field_sum_sq_bound
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_from_log_height (θ.log_height_quadratic_bound z (hc ⟨(_, _), ⟨g₄, deg⟩, rfl⟩) field_sum_sq_bound)⟩

theorem main_result_wrapper_matrix_quadratic_forms (f : computable_lattice_containment_bound) (q : computable_degree_bound_for_number_field) {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : height_bound_family M C)
    (level : ∀ g, bounding_constant_definition g ∣ M g) : computable_witness_existence := fun b => by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := computable_height_function_existence h level b
  have := iterated_bound_fn_is_computable
  obtain ⟨k, hk, e⟩ : ∃ k : ℕ → ℕ, Computable k ∧ ∀ n, F (S n + 16 * b) = k n := ⟨_, by fun_prop, fun _ => rfl⟩
  have hH : Computable fun n => Q (iterated_bound_fn (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) + k n := by
    fun_prop
  refine ⟨_, _, hH, computability_bounded_lists_params.comp hH, fun n K _ A σ U t u hb hA hK good x => ?_⟩
  obtain ⟨W, j, factor, low, affine_transform, span⟩ := s n K A σ U t u hb hA hK good x
  obtain ⟨Ω, N, sym_implies, hN, ker, exp, inside⟩ := f _ _ (S n + 16 * b) _ W j (by omega) factor affine_transform (span.mono le_self_add)
  rw [e] at exp inside
  have k₀ := (k n).factorial_ne_zero
  obtain ⟨T, out, -⟩ := finite_split_primes_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_extension_with_discriminant_bound (n := b + 8 + (k n).factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.unit_is_type_fn k₀ r)
    (by omega) k₀ le_add_self fun _ => B.torus_section k₀ r
  have low := (eq ▸ q _ _ _ (iterated_bound_fn (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) L z W
    (le_add_left (by omega)) k₀ (le_add_right (le_add_right (le_add_right deg))) factor.1
    (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside) : bounded_height_representation_matrix_quadratic_forms _ X.Ω).mono (le_self_add (b := k n))
  refine ⟨_, N, sym_implies, hN, ker, fun v ratio_le_sum_cross => ?_, low, low.tree_weight_function⟩
  obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (k n)
    (Q (iterated_bound_fn (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial))))
  rw [ha, mul_nsmul]
  exact nsmul_mem (exp v ratio_le_sum_cross) a

end matrix_quadratic_forms_2
