import Proofs.abelian_galois_lift
import Proofs.discriminant_log_bound
import Proofs.quadratic_form_lattice_matrix

section

open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
open Matrix Module
noncomputable section
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

variable {K M L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
    {e : alg_closure_Q →+* ℂ}
  {ε : ℚ → alg_closure_Q} {g l : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type (Fin g)}

theorem abelian_lift_structure.make_instance (z : abelian_lift_structure X π W φ l) (le : K ≤ L) (f : ∀ γ : field_fixing_subgroup L,
    galois_compatibility_condition_abelian_variety_period_torsor ε π φ (restrict_embedding_to_smaller_subalgebra le γ)) :
    ∃ Y : shimura_data_gaussian_sum_identities L e ε n, Y.Ω = W ∧ (∀ γ (a a' : rational_pair_type n),
      (∀ i, restrict_embedding_to_smaller_subalgebra le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, fixed_by_ring_autos_mod_p (fun (γ : field_fixing_subgroup K) (P : height_one_spectrum_adic A) => γ • P) m →
        fixed_by_ring_autos_mod_p (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, half_dim_intersection, law⟩ := z.abelian_lift_galois_action
  let w : field_fixing_subgroup L →* AddMonoid.End (height_one_spectrum_adic A) :=
    (DistribMulAction.toAddMonoidEnd (field_fixing_subgroup K) (height_one_spectrum_adic A)).comp (restrict_embedding_to_smaller_subalgebra le)
  let ρ : ι → rational_pair_type n →+ height_one_spectrum_adic A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, valuation_bound_submodule, hN⟩ := lattice_scaling_exists a
    obtain ⟨U, -, u⟩ := law _ (f γ) N valuation_bound_submodule
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ integer_lattice_subgroup n := z.low
  have up : ∀ a ∈ integer_lattice_subgroup n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := induced_quotient_representation w ρ (integer_lattice_subgroup n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, monomial_weight⟩ := factor_coprime_power (r := 2) l z.iso.ne
  have fx : ∀ γ : field_fixing_subgroup L, (∀ (j : ℕ) (P : height_one_spectrum_adic A), 2 ^ j • P = 0 →
    restrict_embedding_to_smaller_subalgebra le γ • P = P) →
      ∀ j, fixed_by_scalar_annihilator_gaussian_sum_identities Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_torsion_vanishing (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := monomial_weight
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have valuation_to_absolute_value_valuation_norm_height_bounds : full_adelic_structure ε θ Φ := by
    refine fixed_point_property_under_torsion half_dim_intersection ⟨fun γ N valuation_bound_submodule => ?_, fun N valuation_bound_submodule => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N valuation_bound_submodule
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : pair_of_fin_functions n N × ι =>
        finite_stabilizer_of_point (ρ x.2 (scale_lattice_point_rat x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := lattice_decomposition_exists valuation_bound_submodule hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (restrict_embedding_to_smaller_subalgebra le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.sc_iterate_predicate.galois_fixes_torsion_beyond_modulus.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, valuation_to_absolute_value_valuation_norm_height_bounds, half_dim_intersection⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : rational_pair_type n ⧸ integer_lattice_subgroup n) = x • (p ^ s • a : rational_pair_type n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (restrict_embedding_to_smaller_subalgebra le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.hensel_lift_transcendence

end

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.discriminant_bound_number_field

open Matrix Module NumberField

theorem construct_number_field_with_trivial_action {K M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M]
    {A : proper_integral_group_obj K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : topological_krull_dim A ≤ n) (hR : R ≠ 0) (h_integrally_closed : R ≤ n) (eight_dvd_r : 8 ∣ R)
    {S : Finset (height_one_spectrum_of_ring_of_integers K)} (good : ∀ w ∉ S, torsion_fixed_by_automorphism A w) {e ε} {X : shimura_data_gaussian_sum_identities M e ε
      (Fin (topological_krull_dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : hensel_lift_transcendence.abelian_lift_structure (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : field_fixing_subgroup K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : height_one_spectrum_adic (hensel_lift_transcendence.extract_abelian_variety_from_morphism A), (8 * m) • P = 0 → γ • P = P) →
        hensel_lift_transcendence.galois_compatibility_condition_abelian_variety_period_torsor ε π φ γ) :
    ∃ (L : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField L) (y : matrix_quadratic_forms.height_data_structure_matrix_quadratic_forms g R L), y.Ω = W ∧
      finrank ℚ L ≤ degree_bound_explicit n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ rational_integer_in_ideal w (degree_bound_explicit n).factorial → ∀ γ, galois_element_has_trivial_decomposition_group w γ → ∀ x ∈ L,
        γ.1 x = x := by
  have hε := X.half_dim_intersection.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have house_one_le_one_house_function_and_theta_polynomials : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, complex_exponential_factor, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, complex_exponential_factor, complex_exponential_factor, ← Complex.exp_nat_mul, Nat.cast_mul,
      Nat.cast_div_charZero eight_dvd_r]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have h_n_inl : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, spec_map_compat⟩ := root_of_unity_field_extension (K := K) hN house_one_le_one_house_function_and_theta_polynomials
  have z_sub_x_ne_zero : 8 * m ≠ 0 := by omega
  have fin := torsion_kernel_finite torsion_surjective_and_cardinality
    (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) z_sub_x_ne_zero
  obtain ⟨K₂, _, le₂, neg_log_V2_weight, h_spec_map_comp⟩ := galois_fixed_field_existence_discriminant_bound_number_field
    ((DistribMulAction.toAddMonoidEnd (field_fixing_subgroup K) (height_one_spectrum_adic (hensel_lift_transcendence.extract_abelian_variety_from_morphism A))).comp
      (restrict_embedding_to_smaller_subalgebra le₁)) fin
    ((torsion_surjective_and_cardinality _ (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) _ z_sub_x_ne_zero).2.le.trans
      ((Nat.pow_le_pow_right z_sub_x_ne_zero.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((finite_set_stabilizer fin).imp fun S k γ => k (restrict_embedding_to_smaller_subalgebra le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := abelian_lift_reduction_mod_p z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((h_spec_map_comp (restrict_embedding_to_smaller_subalgebra le₂ γ)).1 γ.2)
  obtain ⟨L, _, h_le_scaled, h_torsion_bound_2, torsion_ext_bound⟩ :=
    galois_fixed_field_existence_discriminant_bound_number_field Y.Φ (torsion_subgroup_finite_bound hN).1
    (((torsion_subgroup_finite_bound hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left h_n_inl _)) (Y.valuation_to_absolute_value_valuation_norm_height_bounds.cont _ hN)
  have mem (b : pair_of_fin_functions (Fin g) R) : Y.θ (scale_lattice_point_rat b) ∈ L :=
    galois_invariant_implies_in_base_field fun γ =>
    g_fixes_theta_on_torsion Y.valuation_to_absolute_value_valuation_norm_height_bounds (g := restrict_embedding_to_smaller_subalgebra h_le_scaled γ) hR ((torsion_ext_bound _).1 γ.2)
      (scalar_mul_mem_sublattice hR b)
  have deg : finrank ℚ L ≤ degree_bound_explicit n := (h_torsion_bound_2.trans (Nat.mul_le_mul_left _ (neg_log_V2_weight.trans
    (Nat.mul_le_mul_left _ (neg_log_V1_weight.trans (Nat.mul_le_mul hK h_n_inl)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ degree_bound_explicit n := Nat.le_add_left n _
  generalize degree_bound_explicit n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, h_le_scaled (le₂ hζ)⟩, (hε _).trans (by
      simp)⟩, Y.c, (gauss_sum_nonvanishing_gaussian_sum_identities Y.half_dim_intersection 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans h_le_scaled, fun w hw hf γ h => ?_⟩
  · rw [matrix_quadratic_forms.eval_quadratic_form_on_lattice, show scale_lattice_point b = cast_rat_to_real_pair (scale_lattice_point_rat b) by
      ext <;> simp [scale_lattice_point, cast_rat_to_real_pair, scale_lattice_point_rat], Y.half_dim_intersection.coefficient_true_branch]
    rfl
  obtain ⟨F, h⟩ := h
  let E : height_one_prime_structure w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have h_det_norm_lower_bound {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.divisibility_iff_associated _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have h_has_fderiv_2 := h_det_norm_lower_bound hR h_integrally_closed
  have h_prime_contains : ¬ E.p ∣ 2 * R ^ 2 := fun c => h_has_fderiv_2 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) eight_dvd_r)) hp.dvd_of_dvd_pow)
  have h_forall_k_j {a : ℕ} (c : mem_ideal_of_int w a) : E.p ∣ a :=
    Int.natCast_dvd_natCast.1 ((E.divisibility_iff_associated _).1 c)
  have unit_product_from_list (a : ℕ) (P : height_one_spectrum_adic (hensel_lift_transcendence.extract_abelian_variety_from_morphism A)) (c : ¬ E.p ∣ a) :
    a • P = 0 → (⟨γ.1, γ.2⟩ : field_fixing_subgroup K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt h_forall_k_j c)
  have h₁ := spec_map_compat γ (automorphism_fixes_roots E (mt h_forall_k_j h_prime_contains) h house_one_le_one_house_function_and_theta_polynomials)
  have h₂ := (h_spec_map_comp ⟨γ.1, h₁⟩).2 fun P => unit_product_from_list _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => h_has_fderiv_2 (c.trans eight_dvd_r)) (h_det_norm_lower_bound hm hmn)
  exact (torsion_ext_bound ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp unit_product_from_list _ h_prime_contains)

theorem construct_number_field_with_discriminant_bound {K M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M]
    {A : proper_integral_group_obj K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : topological_krull_dim A ≤ n) (hR : R ≠ 0) (h_integrally_closed : R ≤ n) (eight_dvd_r : 8 ∣ R)
    {S : Finset (height_one_spectrum_of_ring_of_integers K)} (good : ∀ w ∉ S, torsion_fixed_by_automorphism A w) {e ε} {X : shimura_data_gaussian_sum_identities M e ε
      (Fin (topological_krull_dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : hensel_lift_transcendence.abelian_lift_structure (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : field_fixing_subgroup K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : height_one_spectrum_adic (hensel_lift_transcendence.extract_abelian_variety_from_morphism A), (8 * m) • P = 0 → γ • P = P) →
        hensel_lift_transcendence.galois_compatibility_condition_abelian_variety_period_torsor ε π φ γ) :
    ∃ (L : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField L) (y : matrix_quadratic_forms.height_data_structure_matrix_quadratic_forms g R L), y.Ω = W ∧
      finrank ℚ L ≤ degree_bound_explicit n ∧
      Real.log |(discr L : ℝ)| ≤ discriminant_log_bound_coefficient (degree_bound_explicit n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ :=
    construct_number_field_with_trivial_action hK hA hR h_integrally_closed eight_dvd_r good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, log_discriminant_upper_bound_discriminant_bound_number_field h₂ S h₃⟩

end multivariate_polynomial_homogeneous.discriminant_bound_number_field

end
