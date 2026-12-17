import Proofs.galois_descent_criterion
import Proofs.galois_torsion_triviality

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix NumberField IntermediateField

def p_adic_approximation_property_matrix_quadratic_forms (δ u : algebraic_closure_Q_galois_scheme_definitions) (v : Set algebraic_closure_Q_galois_scheme_definitions) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def p_adic_fixed_point_property (K : intermediate_field_Q_galois_scheme_definitions) (δ z : algebraic_closure_Q_galois_scheme_definitions) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p) (γ : intermediate_field_degree_as_set_function K),
  ‖ι δ‖ = 1 → padic_power_compatibility ι 1 γ.1 → γ.1 z = z

structure construction_data_structure_matrix_quadratic_forms.cover_condition {g k m : ℕ} (c : construction_data_structure_matrix_quadratic_forms g k m) (K : intermediate_field_Q_galois_scheme_definitions) (δ : algebraic_closure_Q_galois_scheme_definitions) :
    Prop where
  distance_is_little_o : ∀ a b : pair_of_fin_functions (Fin g) 8, p_adic_approximation_property_matrix_quadratic_forms δ (c.eval_quadratic_form_on_lattice a) (c.eval_quadratic_form_on_lattice '' {b' | ∃ t,
    pair_nat_to_int_cast b' = pair_nat_to_int_cast b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    pair_nat_to_int_cast l = (4 * scaled_tower_exponent_bound g k) • (pair_nat_to_int_cast a + k • t) →
    ∀ i j, p_adic_fixed_point_property K δ (c.value i l / c.value j l)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

def norm_dominance_property {p g : ℕ} [Fact p.Prime] (ι : alg_closure_Q →+* PadicAlgCl p) (y : pair_of_fin_functions (Fin g) 8 →
    alg_closure_Q) : Prop :=
  ∀ a b : pair_of_fin_functions (Fin g) 8, ∃ b' t, pair_nat_to_int_cast b' = pair_nat_to_int_cast b + 2 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

private theorem norm_dominance_equiv_lattice_form {p g : ℕ} [Fact p.Prime] {ι : alg_closure_Q →+* PadicAlgCl p}
    {y : pair_of_fin_functions (Fin g) 8 → alg_closure_Q} : norm_dominance_property ι y ↔
    ∀ b : pair_of_fin_functions (Fin g) 8, ∃ b',
      (∃ l, 4 • (scale_lattice_point b' - scale_lattice_point b) = cast_integer_to_real_pair l) ∧ y b' ≠ 0 ∧ ∀ a,
      ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have of_target (b b' : pair_of_fin_functions (Fin g) 8) (t) :
    pair_nat_to_int_cast b' = pair_nat_to_int_cast b + 2 • t ↔
    4 • (scale_lattice_point b' - scale_lattice_point b) = cast_integer_to_real_pair t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (of_target b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (of_target b c t).2 q, z, le a⟩

theorem abelian_var_structure.membership_equiv_number_field {K : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] {A : proper_integral_group_obj K}
    {e : alg_closure_Q →+* ℂ} {g k : ℕ}
    (F : abelian_var_structure A e g) {Ω} {y : pair_of_fin_functions (Fin g) 8 →
      alg_closure_Q} (k₀ : k ≠ 0) (cover : lattice_omega_condition F.exp.ker Ω k)
    (rep : lifts_to_algebra_hom e y (eval_quadratic_form_on_lattice 8 Ω)) {w : height_one_spectrum_of_ring_of_integers K} (odd : ¬ rational_integer_in_ideal w 2) :
    torsion_fixed_by_automorphism A w ↔ ∀ E : prime_above_structure w, norm_dominance_property E.e y ∧ ∀ s : intermediate_field_degree_as_set_function K,
      padic_power_compatibility E.e 1 s.1 →
      ∀ P : admissible_prime_spectrum A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinite_place_coefficient_data, hy⟩ := rep
  simp only [norm_dominance_equiv_lattice_form]
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨P, hP⟩ := s.hermitian_positive_definite_diagonalization
  let j : phase_space_pair (Fin g) →+ hensel_lift_transcendence.abelian_variety_eval (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ shifted_momentum Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    hensel_lift_transcendence.existence_of_shimura_galois_module (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact lattice_membership_characterization_differentiable_lattice_structure.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (hensel_lift_transcendence.polarization_map_from_integer_vector _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := lattice_membership_characterization_differentiable_lattice_structure.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (hensel_lift_transcendence.polarization_map_from_integer_vector _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩, N₀, hj⟩ hε
  have point (c : pair_of_fin_functions (Fin g) 8) :
    cast_rat_to_real_pair (scale_lattice_point_rat c) = scale_lattice_point c := by
      ext <;> simp [scale_lattice_point, cast_rat_to_real_pair, scale_lattice_point_rat]
  have value (c) : κ * e (y c) = X.c * e (X.θ (scale_lattice_point_rat c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.half_dim_intersection.sc_nnreal (scale_lattice_point_rat c) :)
  have c₀ : X.c ≠ 0 := (gauss_sum_nonvanishing_gaussian_sum_identities X.half_dim_intersection 0).elim fun _ => left_ne_zero_of_mul
  have of_target (c c' : pair_of_fin_functions (Fin g) 8) :
    4 • (scale_lattice_point_rat c' - scale_lattice_point_rat c) ∈ integer_lattice_subgroup _ ↔ ∃ l,
    4 • (scale_lattice_point c' - scale_lattice_point c) = cast_integer_to_real_pair l := by
    rw [lattice_membership_via_embedding,
      show cast_rat_to_real_pair (4 • (scale_lattice_point_rat c' - scale_lattice_point_rat c)) = 4 • (scale_lattice_point
      c' - scale_lattice_point c) by
        ext <;> simp [scale_lattice_point, cast_rat_to_real_pair, scale_lattice_point_rat]]
  have monomial_weight (E : prime_above_structure w) (m : ℕ) : rational_integer_in_ideal w m ↔ E.p ∣ m :=
    (height_one_prime_structure.divisibility_iff_associated ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : prime_above_structure w) :=
    equivalence_galois_trivial_and_4_torsion (ι := E.e) b (fun q => odd ((monomial_weight E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c =>
    ((h E).1 c).imp fun c' q =>
    ⟨(of_target c c').2 q.1, norm_ratio_transfer _ infinite_place_coefficient_data value q.2⟩⟩ γ f m R fun d => o ((monomial_weight E m).2 d)⟩
  obtain ⟨four, argmax_index⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((monomial_weight E m).1 d)
  exact ⟨fun c => (argmax_index c).imp fun c' q =>
    ⟨(of_target c c').1 q.1, norm_ratio_transfer E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g k m n : ℕ} {K : intermediate_field_Q_galois_scheme_definitions}

def construction_data_structure_matrix_quadratic_forms.is_g_invariant_measurable (c : construction_data_structure_matrix_quadratic_forms g k m) (γ : RingAut algebraic_closure_Q_galois_scheme_definitions) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, pair_nat_to_int_cast l = (4 * scaled_tower_exponent_bound g k) • (pair_nat_to_int_cast a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem construction_data_structure_matrix_quadratic_forms.good_hypotheses.shafarevich_from_lattice_data [NumberField K] {c : construction_data_structure_matrix_quadratic_forms g k m} (v : c.good_hypotheses K n) :
    ∃ A : proper_integral_group_obj K, topological_krull_dim A = g ∧ c.character_origin_condition A ∧ ∀ w, ¬ rational_integer_in_ideal w 2 →
      (torsion_fixed_by_automorphism A w ↔
      ∀ E : prime_above_structure w, norm_dominance_property E.e c.eval_quadratic_form_on_lattice ∧ ∀ s : intermediate_field_degree_as_set_function K, padic_power_compatibility E.e 1 s.1 →
        c.is_g_invariant_measurable s.1) := by
  obtain ⟨e, Ω, κ, sym_implies, infinite_place_coefficient_data, table⟩ := v.ring_hom_preserves_gaussian_sum
  have k₀ := v.ne_zero
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : scaled_lattice_vector_matrix_quadratic_forms_3 (scaled_tower_exponent_bound g k)
    (pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k))) = 0 :=
    (congrArg _ embedding_of_zero_is_zero).trans (smul_zero _)
  have hy (b) : matrix_quadratic_forms.eval_quadratic_form_on_lattice 8 Ω b = κ * e (c.eval_quadratic_form_on_lattice b) := by
    obtain ⟨b', q⟩ := lift_lattice_element_by_scaling (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, equals_matrix_quadratic_forms sym_implies, gauss_kernel_twist, bilinear_form_zero_right_gaussian_sum_identities,
      zero_add, canonical_rep_formula b', q,
      show cast_integer_to_real_pair ((2 * k) • pair_nat_to_int_cast b) = (2 * k) • cast_integer_to_real_pair
        (pair_nat_to_int_cast b) from map_nsmul (pair_to_module_homomorphism g) _ _, matrix_quadratic_forms.eval_quadratic_form_on_lattice,
        canonical_rep_formula]
    simp only [Complex.ofReal_zero, mul_zero, complex_exp_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotient_module_structure sym_implies k₀ (L := c.closure_subgroup_def) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.existence_of_algebraic_interpolating_functions infinite_place_coefficient_data M₀ (dvd_mul_right _ _) (fun b => by
    rw [show matrix_quadratic_forms.eval_quadratic_form_on_lattice 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinite_place_coefficient_data]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.y_bound_implies_integral.trans (by
      simp only [c.kernel_membership_equivalence k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.existence_of_independence_data
  have cone := @h.characterization_of_proportional_solutions _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := sym_implies.hermitian_positive_definite_diagonalization
  have residue_pair (l) {a} (q : 16 • a = scaled_lattice_vector_matrix_quadratic_forms_3 (scaled_tower_exponent_bound g k) (pair_nat_to_int_cast l)) :
    lifts_to_algebra_hom e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have indicator_prop_linear_zero : lifts_to_algebra_hom e c.origin (f 0) := by
    simpa only [origin, map_zero] using residue_pair 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : fixing_subgroup_galois_scheme_definitions (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, is_isometric_embedding_convex_comb, coord, gal_action_on_points⟩ := abelian_variety_exp_normalization K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨indicator_prop_linear_zero.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.bounded_degree_polynomial_representation_height_integrality_etale_results.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.bounded_degree_polynomial_representation_height_integrality_etale_results.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (points_over_algebra.points_map_galois_scheme_definitions A (i := algebraMap K algebraic_closure_Q_galois_scheme_definitions) e rfl) :=
    base_change_map_injective (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e rfl
  have rep (Q : admissible_prime_spectrum A) : ∃ a, points_over_algebra.points_map_galois_scheme_definitions A e rfl Q = F.exp (T (P a)) :=
    ((F.schematization_data.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have linear_chaining_inequality (l x) (hl : pair_nat_to_int_cast l = (4 * scaled_tower_exponent_bound g k) • x) : ∃ R : admissible_prime_spectrum A,
      points_over_algebra.points_map_galois_scheme_definitions A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • pair_to_module_homomorphism g x))) ∧
        ∀ γ : intermediate_field_degree_as_set_function K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (scaled_tower_exponent_bound g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := residue_pair l (a := (4 : ℝ)⁻¹ • pair_to_module_homomorphism g x) (by
      rw [scaled_lattice_vector_matrix_quadratic_forms_3, hl, show cast_integer_to_real_pair (_ • x) = _ • pair_to_module_homomorphism g x from map_nsmul (pair_to_module_homomorphism g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (is_isometric_embedding_convex_comb _ _ y).imp fun R hR => ⟨hR, fun γ => gal_action_on_points R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 indicator_prop_linear_zero, fun y => ?_⟩, fun w odd =>
    (F.membership_equiv_number_field k₀ ⟨sym_implies, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ,
      infinite_place_coefficient_data, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun galois_elem_fixes_algebraic Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have triple_from_pair (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.triple_from_pair, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (triple_from_pair y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (triple_from_pair y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : lifts_to_algebra_hom e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (is_isometric_embedding_convex_comb _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact orbit_membership_via_lattice.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := orbit_membership_via_lattice.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := linear_chaining_inequality l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : phase_space_pair (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.closure_subgroup_def, ∃ R : admissible_prime_spectrum A,
        points_over_algebra.points_map_galois_scheme_definitions A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • pair_to_module_homomorphism g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ :=
          shift_decomposition_mod_m (m := 4 * k) (pair_nat_to_int_cast a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) (4 * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ :=
          lift_lattice_element_by_scaling (s := 4 * scaled_tower_exponent_bound g k) (t := 16 * k * scaled_tower_exponent_bound g k) (by
            positivity)
          (by ring) r
        obtain ⟨R, hR, iff⟩ := linear_chaining_inequality l _ hl
        refine ⟨R, ?_, (iff γ).2 (galois_elem_fixes_algebraic l a ha (t - 4 • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • pair_to_module_homomorphism g u = k • pair_to_module_homomorphism g u by module,
            (ker _).2 ((mem (k • pair_to_module_homomorphism g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]

open CategoryTheory in
theorem isomorphic_modules_with_compatible_map.shafarevich_isomorphism_invariance {A B : proper_integral_group_obj K} (i : isomorphic_modules_with_compatible_map A B) {w : height_one_spectrum_of_ring_of_integers K}
    (h : torsion_fixed_by_automorphism B w) : torsion_fixed_by_automorphism A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg points_over_algebra.to_monoid_hom (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change over_morphism_from_compatible_hom_galois_scheme_definitions _ (galois_ringhom_compat_algebra_map γ) ≫ (φ P).to_monoid_hom = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem construction_data_structure_matrix_quadratic_forms.good_hypotheses.membership_equiv_number_field [NumberField K] {c : construction_data_structure_matrix_quadratic_forms g k m} (v : c.good_hypotheses K n)
    {A : proper_integral_group_obj K}
    (d : c.character_origin_condition A) (w : height_one_spectrum_of_ring_of_integers K) (h : ¬ rational_integer_in_ideal w 2) : torsion_fixed_by_automorphism A w ↔
      ∀ E : prime_above_structure w, norm_dominance_property E.e c.eval_quadratic_form_on_lattice ∧ ∀ s : intermediate_field_degree_as_set_function K, padic_power_compatibility E.e 1 s.1 →
        c.is_g_invariant_measurable s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.shafarevich_from_lattice_data
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(chart_equivalence_implies_module_isomorphism b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).shafarevich_isomorphism_invariance,
    (chart_equivalence_implies_module_isomorphism a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).shafarevich_isomorphism_invariance⟩ (good w h)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace matrix_quadratic_forms

open NumberField IntermediateField

section
variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {g k m n : ℕ} {c : construction_data_structure_matrix_quadratic_forms g k m}
    {A : proper_integral_group_obj K}

omit [NumberField K] in
theorem unit_norm_iff_not_in_ideal {w : height_one_spectrum_of_ring_of_integers K} (E : prime_above_structure w) (x : 𝓞 K) :
    ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge,
    le_antisymm (theory_with_continuous_lub.norm_integer_embedding_le_one (E.e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) x)⟩

theorem construction_data_structure_matrix_quadratic_forms.good_hypotheses.divisibility_equiv_coe (v : c.good_hypotheses K n) (d : c.character_origin_condition A) (x : 𝓞 K) :
    c.cover_condition K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w),
      ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → torsion_fixed_by_automorphism A w := by
  have odd {w : height_one_spectrum_of_ring_of_integers K} (E : prime_above_structure w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) :
    ¬ rational_integer_in_ideal w 2 := fun o =>
    (unit_norm_iff_not_in_ideal E _).1 h (w.asIdeal.mul_mem_right x (by simpa [rational_integer_in_ideal] using o))
  refine ⟨fun h w E u => (v.membership_equiv_number_field d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (unit_norm_iff_not_in_ideal E' _).2 ((unit_norm_iff_not_in_ideal E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.distance_is_little_o a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : prime_above_structure (theory_with_continuous_lub.height_one_spectrum_ideal_padic_norm_valuation_ideals (ι.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (v.membership_equiv_number_field d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

end matrix_quadratic_forms

end
