import Proofs.lifting_property_integrality
import Proofs.lie_algebra_weight_support
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing Polynomial
variable {Λ : lie_algebra_basis_structure l} {p : ℕ}

theorem eigenvalue_trivial_under_prime_order {K F : Type} [Field K] [Field F] {W : ValuationSubring K} {σ : W →+* W} (w : local_ring_lift_structure p σ) (f : K →+* F) (h : n + 1 < p)
    {M : sq_matrix n K} {z : F} {v} (v0 : v ≠ 0) (boolean_component_weight : f.mapMatrix M *ᵥ v = z • v) (r : ℕ) (e : z ^ p ^ r = 1) : z = 1 := by
  have := Fact.mk w.hp
  have nat_poly_bound_growth_bound_predicates : ∀ i : ℕ, f.mapMatrix (M ^ i) *ᵥ v = z ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', map_mul, ← mulVec_mulVec, ih, mulVec_smul, boolean_component_weight, smul_smul, pow_succ]
  induction r with
  | zero => simpa using e
  | succ r ih =>
    refine ih (by_contra fun t => ?_)
    rw [pow_succ, pow_mul] at e
    replace nat_poly_bound_growth_bound_predicates := nat_poly_bound_growth_bound_predicates (p ^ r)
    generalize z ^ p ^ r = z, M ^ p ^ r = M at nat_poly_bound_growth_bound_predicates e t
    let _ := f.toAlgebra
    have E := cyclotomic_comp_X_add_one_isEisensteinAt p
    have m : ((cyclotomic p ℤ).comp (X + 1)).Monic := (cyclotomic.monic p ℤ).comp_X_add_C 1
    have d : ((cyclotomic p ℤ).comp (X + 1)).natDegree = p - 1 := by
      rw [natDegree_comp, natDegree_cyclotomic, Nat.totient_prime w.hp, ← C_1, natDegree_X_add_C, mul_one]
    have c0 : ((cyclotomic p ℤ).comp (X + 1)).coeff 0 = p := by simp [coeff_zero_eq_eval_zero, eval_comp]
    have z0 : aeval (z - 1) ((cyclotomic p ℤ).comp (X + 1)) = 0 := by
      have := (geom_sum_mul z p).trans (sub_eq_zero.2 e)
      simpa [aeval_comp, cyclotomic_prime, sub_eq_zero, t] using this
    generalize (cyclotomic p ℤ).comp (X + 1) = P at E m d c0 z0
    have m' := m.map (Int.castRingHom W)
    have i := m'.irreducible_iff_irreducible_map_fraction_map (K := K) |>.1 ((m'.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal W).ne_top
      (fun {a} b => by
        rw [coeff_map, w.max, Ideal.mem_span_singleton]
        simpa using map_dvd (Int.castRingHom W) (Ideal.mem_span_singleton.1 (E.mem (m.natDegree_map (Int.castRingHom W) ▸ b)))) (by
        rw [coeff_map, c0, map_natCast, w.max, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        rintro ⟨b, hb⟩
        exact one_ne_zero ((map_one (residue W)).symm.trans (w.lift_zmod_equidistribution_approximation.2 ⟨b, w.reg.left (by simpa [pow_two, mul_assoc] using hb)⟩)))).irreducible
      inferInstance m'.isPrimitive (by rw [m.natDegree_map]; omega))
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ K)] at i
    have := natDegree_le_of_dvd (minpoly.dvd K (z - 1) (p := (M - 1).charpoly) (by
      rw [aeval_def, ← eval_map, ← charpoly_map, eval_charpoly]
      refine exists_mulVec_eq_zero_iff.1 ⟨v, v0, ?_⟩
      rw [show (M - 1).map (algebraMap K F) = f.mapMatrix (M - 1) from rfl, map_sub f.mapMatrix, map_one, sub_mulVec, sub_mulVec, nat_poly_bound_growth_bound_predicates, one_mulVec]
      ext; simp [mulVec_diagonal, sub_mul])) (charpoly_monic _).ne_zero
    rw [← minpoly.eq_of_irreducible_of_monic i (by rwa [aeval_map_algebraMap]) (m.map _), m.natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    omega
theorem eigenvalue_order_is_p_power {F : Type} [Field F] (V : ValuationSubring F) (hp : p.Prime) (predicate_from_base_condition : (p : F) ∈ V.nonunits) {M : sq_matrix n F} (h : ∀ a b, ((M - 1) ^ n) a b ∈ V.nonunits)
    {z : F} {v} (v0 : v ≠ 0) (boolean_component_weight : M *ᵥ v = z • v) {m : ℕ} (m0 : m ≠ 0) (e : z ^ m = 1) : ∃ r, z ^ p ^ r = 1 := by
  obtain ⟨z, rfl⟩ : ∃ y : V, y = z := ⟨⟨z, V.mem_of_valuation_le_one z ((pow_eq_one_iff_of_nonneg zero_le' m0).1
    ((map_pow V.valuation z m).symm.trans (by rw [e, map_one]))).le⟩, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : sq_matrix n V, V.subtype.mapMatrix A = (M - 1) ^ n := ⟨of fun a b => ⟨_, V.nonunits_subset (h a b)⟩, rfl⟩
  have nat_poly_bound_growth_bound_predicates : ∀ i : ℕ, (M - 1) ^ i *ᵥ v = (z.1 - 1) ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, boolean_component_weight, one_mulVec, pow_succ, mul_smul, sub_smul, one_smul]
  have d := congrArg (residue V) (V.subtype_injective (a₁ := (diagonal (fun _ => (z - 1) ^ n) - A).det) (a₂ := 0) (by
    rw [RingHom.map_det, map_zero, map_sub, hA]
    exact exists_mulVec_eq_zero_iff.1 ⟨v, v0, by rw [sub_mulVec, nat_poly_bound_growth_bound_predicates]; ext; simp [mulVec_diagonal]⟩))
  rw [RingHom.map_det, map_sub, show (residue V).mapMatrix A = 0 from Matrix.ext fun a b => (residue_eq_zero_iff _).2
    (V.coe_mem_nonunits_iff.1 (Set.mem_of_eq_of_mem (congrFun₂ hA a b) (h a b)))] at d
  have integer_matrix_one : residue V z = 1 := sub_eq_zero.1 (by_contra fun t => by simp [t] at d)
  obtain ⟨r, b, bound_iterated, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.ne_one
  obtain ⟨s, t, f⟩ := Nat.Coprime.cast (R := ResidueField V) (hp.coprime_iff_not_dvd.2 bound_iterated)
  rw [← map_natCast (residue V) p, (residue_eq_zero_iff _).2 (V.coe_mem_nonunits_iff.1 predicate_from_base_condition), mul_zero, zero_add] at f
  refine ⟨r, congrArg Subtype.val (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul (z ^ p ^ r) b).trans
    (sub_eq_zero.2 ((pow_mul z _ b).symm.trans (Subtype.ext e))))).resolve_left fun o => right_ne_zero_of_mul_eq_one f ?_))⟩
  simpa [integer_matrix_one] using congrArg (residue V) o
variable {k : Type} [Field k] (γ : unit_separated_ring H k) (δ : graded_hopf_algebra_structure H k) (μ : isomorphism_data_affine_map_intertwining H k) {g g' t t' u : sq_matrix n k}
include γ δ μ
theorem unit_separated_ring.power_in_group_from_split_membership (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (p : g' ∈ peirce_condition H k Λ) (p' : g' ∈ peirce_condition H k (Λ : Set _)ᶜ) : ∃ r, 0 < r ∧ g ^ r ∈ G H Λ ⊤ := by
  have block_index_injection : ∀ r : ℕ, g ^ r * g' ^ r = 1 := fun r => by rw [← Commute.mul_pow (e.trans (mul_eq_one_comm.1 e).symm), e, one_pow]
  choose w a a' s h using fun r : ℕ => γ.tag_of δ μ (.id k) (fun _ s s' h => ⟨s, s', h⟩) ((transcendence_flatness_framework H k ⊤).pow_mem (x := g) ⟨hm, fun _ _ z => (z trivial).elim⟩ r).1
    (block_index_injection r) (pow_mem p r) (pow_mem p' r)
  obtain ⟨i, j, lt, f⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun r b => w r (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun r b => weight_surjectivity_from_inverse (s r).mon (s r).inv b) (Set.Finite.pi' fun _ => Set.finite_range _)
  obtain ⟨y, one_le_y_x, -, y2⟩ := γ.G_has_inverses (h i)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem one_le_y_x (h (i + r + 1))
  rw [← (sub_equiv_inductive.is_lift_unique δ (weight_surjectivity_from_inverse (s i).mon (s i).inv) (s i) (show sub_equiv_inductive H (w i) (a (i + r + 1)) (a' (i + r + 1)) by
    rw [γ.constant_direction_field.weight_function_extensionality_algebraic_group_decomposition (congrFun f)]; exact s _)).2, add_assoc, pow_add, ← mul_assoc _ (g ^ i), ← mul_assoc, y2,
    one_mul] at this
  exact ⟨_, r.succ_pos, this⟩
theorem unit_separated_ring.torus_element_factorization (ht : t ∈ T H ⊤) (r : ∀ i, H.wt i ≠ 0 → t i i ≠ 1) (ht' : t' ∈ T H ⊤) (hu : u ∈ p_adic_field_data H ⊤ ⊤ 1) (c : t' * u = u * t')
    (hg : g ∈ G H ⊤ ⊤) (e : g * t = t' * u * g) : ∃ w, spanning_communicator_condition H w g := by
  have iterate_f_bound : ∀ {s s' a : sq_matrix n k}, s ∈ T H ⊤ → s' ∈ T H ⊤ → (∀ i, H.wt i ≠ 0 → s' i i ≠ 1) → a * s = s' * a → a ∈ peirce_condition H k {0} := fun {s s' a} p q r e =>
    stabilizer_char.2 fun i j f o => by
      obtain ⟨y, -, rfl⟩ := differential_order.mem_torus_iff_diagonal.1 p
      obtain ⟨d, rfl⟩ := torus_element_is_diagonal q
      have := congrFun₂ e i j
      rw [differential_order.diagonal_torus_element_root_group_frobenius, mul_diagonal, diagonal_mul, show H.wt j = 0 from o, differential_order.prod_pow_units_at_zero_equals_one, Units.val_one, mul_one] at this
      exact by_contra fun z => r i f ((diagonal_apply_eq d i).trans ((mul_eq_right₀ z).1 this.symm))
  have r' : ∀ i, H.wt i ≠ 0 → t' i i ≠ 1 := by
    obtain ⟨a, a1, s, s1, v, v1, rfl⟩ := γ.bruhat_decomposition_gauss (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) hg
    obtain ⟨y, one_le_y_x, y2⟩ := differential_order.T_conjugates_U ht' (mul_mem hu a1)
    obtain ⟨a', a2, -, a3⟩ := γ.U_has_inverses a1
    obtain ⟨v', v2, v3, -⟩ := γ.U_has_inverses v1
    obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := T_has_inverses ht
    obtain ⟨z, integer_matrix_one, total_scale⟩ := differential_order.T_conjugates_U q_bracket_bound v1
    obtain ⟨b, w, bound_iterated, -⟩ := mul_mem (torus_le_submonoid ht') s1
    obtain ⟨b', w', k_leq_R_bound, -⟩ := mul_mem s1 (torus_le_submonoid ht)
    have f := δ.joint_condition_transfer (γ.group_G_le_weight_submonoid b).1 (by simpa only [map_zero] using bound_iterated.eval_shift_hom 0) b' k_leq_R_bound (mul_mem a2 one_le_y_x) (mul_mem integer_matrix_one v2) (by
      rw [mul_assoc a', ← mul_assoc y, ← y2, ← mul_one (t' * (u * a) * s), ← v3, ← mul_assoc _ v, ← mul_assoc t', mul_assoc (t' * u), mul_assoc (t' * u), ← e,
        ← mul_one z, ← ev_negation_identity, ← mul_assoc z, ← total_scale]
      simp only [mul_assoc, ← mul_assoc a', ← mul_assoc t q, a3, pm_identity, one_mul])
    obtain ⟨s2, w, cancellation_mod_three, -⟩ := s1
    obtain ⟨d, rfl⟩ := torus_element_is_diagonal ht
    obtain ⟨d', rfl⟩ := torus_element_is_diagonal ht'
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ (γ.G_has_inverses s2).choose_spec.2.1 i i)).trans_ne (by simp))
    have := congrFun₂ f i j
    rw [mul_diagonal, diagonal_mul, mul_comm] at this
    rw [diagonal_apply_eq, mul_left_cancel₀ (left_ne_zero_of_mul hj) this, ← diagonal_apply_eq d]
    exact r j fun o => left_ne_zero_of_mul hj (cancellation_mod_three i j (by rwa [o, map_zero]))
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.at_4
  have q := (γ.up_positive_definite_criterion.1 hu).1 h
  rw [show u *ᵥ h = h from funext fun a => (em (H.wt a = 0)).elim (γ.weight_zero_component_of_product hu h0) fun f => by rw [iterate_f_bound ht' ht' r' c.symm h h0 a f, h0 a f], hd] at q
  obtain rfl := γ.trivial_intersection hu fun a b f => (d2 a b fun z => f (by rw [z, sub_self]; exact zero_mem (differential_matrix_data _))).mul_right_eq_zero.1 (by
    have := congrFun₂ q a b
    rw [mul_diagonal, diagonal_mul] at this
    linear_combination -this)
  obtain ⟨g', -, g1, g2⟩ := γ.G_has_inverses hg
  rw [mul_one] at e
  exact γ.monomial_two_var μ (γ.group_G_le_weight_submonoid hg).1 g1 (iterate_f_bound ht ht' r' e) (iterate_f_bound ht' ht r (by
    rw [← mul_one (g' * t'), ← g1, ← mul_assoc, mul_assoc g', ← e, ← mul_assoc, g2, one_mul]))
omit γ δ μ
theorem twisted_coeval_term (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) (reg : ring_closure_property) : transfer_data_structure_lie_adjugation_intertwining.gaussian_lipschitz_bound := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.sum_of_coefficients
  obtain ⟨c', -, hr⟩ := exists_uniform_bound_for_structural_properties reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, matrix_right_inverse, rfl⟩ ⟨t1, -, sum_bounded_by_next_growth⟩ ⟨-, k_leq_R_bound⟩ ⟨delta_x_expansion_sum, delta_eq_difference⟩ h_main_implication commutator_prop_imp h_exponential_bound
  have w := local_lift_construction leaf_2 e
  obtain ⟨std_basis_exists, h_std_basis_prop, -⟩ := hc e.W (w.lift_mul_invariance (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨bound_3, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := γ.G_has_inverses t1
  obtain rfl := inv_eq_right_inv r2
  have matrix_conjugate : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have h_e_in_group : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← matrix_conjugate]; exact mul_mem (mul_mem t1 (torus_in_group_G delta_eq_difference)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.valuation_power_set_bound _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', galois_sum_bound, s_unit_equation_bound, strip_domain_existence⟩ := γ.G_has_inverses (pow_mem h_e_in_group m)
  have p1 : J' ∈ peirce_condition e.H ℂ Λ := fun y a i f => by_contra fun z => f (h_exponential_bound _ (by
    rw [mulVec_mulVec, s_unit_equation_bound, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ peirce_condition e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.G_is_in_domain galois_sum_bound).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, s_unit_equation_bound, one_mulVec]
  obtain ⟨r, height_zero_real, hG⟩ := γ.power_in_group_from_split_membership δ μ (γ.group_G_le_weight_submonoid (pow_mem h_e_in_group m)).1 s_unit_equation_bound p1 (γ.ad_injective_via_dot_product (γ.group_G_le_weight_submonoid galois_sum_bound).1 strip_domain_existence (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨h_obtain_result_5, unit_factor_bound, t_is_divisible_by_p⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : sq_matrix _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ delta_x_expansion_sum a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := h_obtain_result_5.decomposition_with_commuting_factors unit_factor_bound (t_is_divisible_by_p Λ) (special_vectors_and_weights.main_height_and_denominator_result ⟨h_obtain_result_5, unit_factor_bound⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', reduction_coordinate_height_dichotomy, h7, -⟩ := h_obtain_result_5.G_has_inverses h1
  have a1 := map_matrix_preserves_group (algebraMap Ω ℂ) h_obtain_result_5.two h1
  have a2 := map_matrix_preserves_group (algebraMap Ω ℂ) h_obtain_result_5.two reduction_coordinate_height_dichotomy
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have a_le_t_minus_invR_times_J_with_Q : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (G_monotone_in_Lambda le_top a1) t1
  obtain ⟨ω, c0_prime_bound⟩ := γ.torus_element_factorization δ μ (pow_mem delta_eq_difference (m * r)) (fun i hi z => h_main_implication i hi (by
      obtain ⟨d, hd⟩ := torus_element_is_diagonal delta_eq_difference
      obtain ⟨a, ha⟩ := differential_order.invertible_matrix_nonzero_column r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have boolean_component_weight : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← differential_order.diagonal_mul_single_eq_smul, mulVec_mulVec, ← hd, matrix_conjugate]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := eigenvalue_order_is_p_power e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (commutator_prop_imp a b)) v0 boolean_component_weight (Nat.mul_pos m0 height_zero_real).ne' z
      rw [hd, diagonal_apply_eq, eigenvalue_trivial_under_prime_order w e.K.subtype (by omega) v0 boolean_component_weight q hq])) (map_matrix_preserves_torus (algebraMap Ω ℂ) h2) (differential_order.induction_on_U (P := (· ∈ p_adic_field_data e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => differential_order.x_mem_G_prime trivial a.2 trivial)
      (fun _ _ => mul_mem) (ring_hom_preserves_U_membership (algebraMap Ω ℂ) h_obtain_result_5.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (matrix_conjugate _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q x1 c0_prime_bound
  have n0_times_c0_cubed_bound := differential_order.product_of_inverses a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := conjugation_preserves_weighted_group (Λ := ⊥) (Λ' := ⊥) δ (γ.group_G_le_weight_submonoid x1).1 n0_times_c0_cubed_bound c0_prime_bound (weight_surjectivity_from_inverse c0_prime_bound n0_times_c0_cubed_bound) (by simp) (torus_in_group_G a)
    rw [mul_assoc h, matrix_conjugate, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (upper_monotone_in_level fun i p q => (p q).elim) this
  refine ⟨⟨k, differential_order.graded_hopf_algebra_structure.int (O := e.W) h_std_basis_prop ?_ (G_entries_in_A (A := e.W.toSubring) h_std_basis_prop.two matrix_right_inverse), rfl⟩, h', ⟨a2, a_le_t_minus_invR_times_J_with_Q, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← differential_order.mul_inverse_eq_one (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (special_vectors_and_weights.main_height_and_denominator_result ⟨std_basis_exists.map e.W.subtype, h_std_basis_prop.map e.W.subtype⟩ e.K.subtype ?_) (torus_in_group_G (differential_order.mem_T _ _))
    have := mul_mem (mul_mem a2 (torus_in_group_G (it _ k_leq_R_bound))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.normal_subgroup_in_torus (sum_bounded_by_next_growth τ o)
  have one_le_y_x := mul_mem a1 (map_matrix_preserves_group τ.toRingHom γ.two a2)
  have y2 := (c0_prime_bound.mul v1).mul (map_preserves_algebraic_group_decomposition_5 τ.toRingHom (c0_prime_bound.action_preserves_membership n0_times_c0_cubed_bound))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨one_le_y_x, fun a b => let ⟨i, q, _⟩ := y2.ex γ.tohypothesis_structure_nonzero_weights one_le_y_x a; ⟨i, y2.vec_single_of_vanishing b q⟩⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition
