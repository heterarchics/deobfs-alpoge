import Proofs.torsion_embedding_transfer

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace matrix_quadratic_forms

open NumberField IntermediateField

section
variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {g k m n : ℕ} {c : construction_data_structure_matrix_quadratic_forms g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem norm_one_iff_double_triple {A : proper_integral_group_obj K} (x : 𝓞 K) :
    (∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), ‖E.e (x : K)‖ = 1 → torsion_fixed_by_automorphism A w) ↔
    (∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 →
      torsion_fixed_by_automorphism A w) ∧
      ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        torsion_fixed_by_automorphism A w := by
  simp only [unit_norm_iff_not_in_ideal]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by
      simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

end

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix NumberField

variable {g k m n : ℕ} {K : intermediate_field_Q_galois_scheme_definitions}

private theorem map_injective_matrix_quadratic_forms_3 :
    Function.Injective (pair_nat_to_int_cast : pair_of_fin_functions (Fin g) m → _) :=
  fun _ _ e =>
  Prod.ext (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.fst e) i)))
    (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.snd e) i)))

private theorem divisibility_lift_matrix_quadratic_forms {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    {a : pair_of_fin_functions (Fin g) t}
    {x} (e : pair_nat_to_int_cast a = s • x) :
    ∃ b : pair_of_fin_functions (Fin g) r, pair_nat_to_int_cast b = x := by
  subst h
  have one (u : Fin (s * r)) (z : ℤ) (e : ((u : ℕ) : ℤ) = s • z) :
    ∃ v : Fin r, ((v : ℕ) : ℤ) = z := by
    have p : (0 : ℤ) < s := Nat.cast_pos.2 s₀.bot_lt
    have q : ((u : ℕ) : ℤ) < s * r := by exact_mod_cast u.2
    rw [nsmul_eq_mul] at e
    lift z to ℕ using nonneg_of_mul_nonneg_right (e ▸ Nat.cast_nonneg _) p
    exact ⟨⟨z, Int.ofNat_lt.1 (lt_of_mul_lt_mul_left (e ▸ q) p.le)⟩, rfl⟩
  choose u hu using fun i => one _ _ (congrFun (congrArg Prod.fst e) i)
  choose v boolean_component_weight using fun i => one _ _ (congrFun (congrArg Prod.snd e) i)
  exact ⟨(u, v), Prod.ext (funext hu) (funext boolean_component_weight)⟩

theorem construction_data_structure_matrix_quadratic_forms.good_hypotheses.chain_factorization [NumberField K] {c : construction_data_structure_matrix_quadratic_forms g k m} (v : c.good_hypotheses K n) :
    ∃ (A : proper_integral_group_obj K) (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ) (F : abelian_var_structure A e g) (Ω : _) (κ : ℂ),
      c.character_origin_condition A ∧
      lattice_omega_condition F.exp.ker Ω k ∧ κ ≠ 0 ∧ (∀ l, pair_nat_to_int_cast l = 0 → ∀ b,
        gauss_sum_shifted Ω (scale_lattice_point b) = κ * e (c.table l b)) ∧
      ∀ r s : ℕ, r ≠ 0 → s * r = 16 * scaled_tower_exponent_bound g k → ∀ γ : intermediate_field_degree_as_set_function K,
        (∀ P : admissible_prime_spectrum A, r • P = 0 → γ • P = P) ↔
        ∀ l, ∀ a ∈ c.classes, ∀ t, pair_nat_to_int_cast l = s • (pair_nat_to_int_cast a + k • t) →
          ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
  obtain ⟨e, Ω, κ, sym_implies, infinite_place_coefficient_data, table⟩ := v.ring_hom_preserves_gaussian_sum
  have k₀ := v.ne_zero
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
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
  have bounds_eq_kappa_e (b) : gauss_sum_shifted Ω (scale_lattice_point b) = κ * e (c.table 0 b) := by
    rw [← table, t₀, equals_matrix_quadratic_forms sym_implies, gauss_kernel_twist, bilinear_form_zero_right_gaussian_sum_identities, zero_add]
    simp only [Complex.ofReal_zero, mul_zero, complex_exp_zero, one_mul]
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
  have linear_chaining_inequality {r s : ℕ} (r₀ : r ≠ 0) (sr : s * r = 16 * scaled_tower_exponent_bound g k) (l x)
    (hl : pair_nat_to_int_cast l = s • x) : ∃ R : admissible_prime_spectrum A,
      points_over_algebra.points_map_galois_scheme_definitions A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • pair_to_module_homomorphism g x))) ∧
        ∀ γ : intermediate_field_degree_as_set_function K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (scaled_tower_exponent_bound g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have y := residue_pair l (a := (r : ℝ)⁻¹ • pair_to_module_homomorphism g x) (by
      rw [scaled_lattice_vector_matrix_quadratic_forms_3, hl, show cast_integer_to_real_pair (_ • x) = _ • pair_to_module_homomorphism g x from map_nsmul (pair_to_module_homomorphism g) _ _]
      match_scalars
      field_simp
      exact_mod_cast sr.symm.trans (mul_comm s r))
    exact (is_isometric_embedding_convex_comb _ _ y).imp fun R hR => ⟨hR, fun γ => gal_action_on_points R _ γ ((coord R _ _ hR).2 y)⟩
  have cancel {r : ℕ} (r₀ : r ≠ 0) (x : phase_space_pair (Fin g)) :
    r • (r : ℝ)⁻¹ • x = x ∧ (r : ℝ)⁻¹ • r • x = x := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0),
      inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0), and_self]
  refine ⟨A, e, F, Ω, κ, ⟨ch, (coord 0 _ 0 (by simp)).2 indicator_prop_linear_zero, fun y => ?_⟩,
    ⟨sym_implies, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩, infinite_place_coefficient_data,
    fun l hl => map_injective_matrix_quadratic_forms_3 (hl.trans rfl : pair_nat_to_int_cast l = pair_nat_to_int_cast 0) ▸ bounds_eq_kappa_e,
    fun r s r₀ sr γ => ⟨fun four l a ha t hl => ?_, fun galois_elem_fixes_algebraic Q hQ => ?_⟩⟩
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
  · obtain ⟨R, hR, iff⟩ := linear_chaining_inequality r₀ sr l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero, (cancel r₀ _).1]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have := NeZero.mk (mul_ne_zero r₀ k₀)
    have all : ∀ l ∈ c.closure_subgroup_def, ∃ R : admissible_prime_spectrum A,
        points_over_algebra.points_map_galois_scheme_definitions A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • pair_to_module_homomorphism g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨x, hr⟩ :=
          shift_decomposition_mod_m (m := r * k) (pair_nat_to_int_cast a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) (r * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ := lift_lattice_element_by_scaling (s := s) (t := 16 * k * scaled_tower_exponent_bound g k)
          (left_ne_zero_of_mul (sr.trans_ne (by positivity))) (by rw [← mul_assoc, sr]; ring) x
        obtain ⟨R, hR, iff⟩ := linear_chaining_inequality r₀ sr l _ hl
        refine ⟨R, ?_, (iff γ).2 (galois_elem_fixes_algebraic l a ha (t - r • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            natCast_zsmul, mul_smul, (cancel r₀ _).2,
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
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (r • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, (cancel r₀ _).2])]

theorem construction_data_structure_matrix_quadratic_forms.good_hypotheses.triple_norm_condition {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {g k m n : ℕ}
    {c : construction_data_structure_matrix_quadratic_forms g k m} (v : c.good_hypotheses K n)
    (nine : 9 ∣ k) (bounded_degree_polynomial_representation_height_integrality_etale_results : ∀ B : proper_integral_group_obj K, topological_krull_dim B = g → c.character_origin_condition B →
      algebra_solvability_property B) {A : proper_integral_group_obj K} (d : c.character_origin_condition A)
    (x : 𝓞 K) : c.table_class_structure K ((3 * x : 𝓞 K) : K) ↔
      ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        torsion_fixed_by_automorphism A w := by
  obtain ⟨B, e, F, Ω, κ, d', cover, infinite_place_coefficient_data, table, galois_elem_fixes_algebraic⟩ := v.chain_factorization
  have k₀ := v.ne_zero
  obtain ⟨k, rfl⟩ := nine
  have s₀ : 16 * k ≠ 0 := by omega
  have h_arith : 16 * (9 * k) / 9 = 16 * k := by omega
  have e₃ : 16 * (9 * k) / 3 = 3 * (16 * k) := by omega
  have : NeZero (16 * (9 * k) * scaled_tower_exponent_bound g (9 * k)) := ⟨by simp [scaled_tower_exponent_bound, tower_exponent_bound_matrix_quadratic_forms, k₀]⟩
  choose u hu using lift_lattice_element_by_scaling (g := g) (r := 9) (t := 16 * (9 * k)) s₀ (by ring)
  have rep : lifts_to_algebra_hom e (fun b => c.table 0 (u b)) (matrix_quadratic_forms.eval_quadratic_form_on_lattice 9 Ω) :=
    ⟨κ, infinite_place_coefficient_data, funext fun b => by
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine .trans (congrArg (gauss_sum_shifted Ω) ?_) (table 0 rfl (u b))
    rw [canonical_rep_formula (u b), hu,
      show cast_integer_to_real_pair ((16 * k) • pair_nat_to_int_cast b) = (16 * k) • cast_integer_to_real_pair
      (pair_nat_to_int_cast b) from map_nsmul (pair_to_module_homomorphism g) _ _, canonical_rep_formula]
    push_cast
    match_scalars
    field_simp⟩
  have iso (w) : torsion_fixed_by_automorphism A w ↔ torsion_fixed_by_automorphism B w := by
    obtain ⟨a, a₀, ha⟩ := d
    obtain ⟨b, b₀, hb⟩ := d'
    exact ⟨(chart_equivalence_implies_module_isomorphism b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).shafarevich_isomorphism_invariance,
      (chart_equivalence_implies_module_isomorphism a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).shafarevich_isomorphism_invariance⟩
  have good {w : height_one_spectrum_of_ring_of_integers K} (E : prime_above_structure w) (h : ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1) :=
    (iso w).trans
    (F.ramification_criterion_via_cover k₀ cover rep (bounded_degree_polynomial_representation_height_integrality_etale_results B F.dim_eq d') fun o =>
      (unit_norm_iff_not_in_ideal E _).1 h (w.asIdeal.mul_mem_right x (by simpa [rational_integer_in_ideal] using o)))
  have three := galois_elem_fixes_algebraic 3 (16 * scaled_tower_exponent_bound g (9 * k) / 3) three_ne_zero
    (Nat.div_mul_cancel ⟨16 * (16 * (3 * k) * tower_exponent_bound_matrix_quadratic_forms g (16 * (9 * k))), by
      rw [scaled_tower_exponent_bound]; ring⟩)
  have lift {a : pair_of_fin_functions (Fin g) (16 * (9 * k))} {t} (h : pair_nat_to_int_cast a = (16 * k) • t) :
    ∃ b, u b = a ∧ pair_nat_to_int_cast b = t :=
    (divisibility_lift_matrix_quadratic_forms (r := 9) s₀ (by ring) h).imp fun b q => ⟨map_injective_matrix_quadratic_forms_3 (by
      rw [hu, q, h]), q⟩
  refine ⟨fun h w E o => (good E o).2 fun E' => ?_, fun h => ?_⟩
  · replace o := (unit_norm_iff_not_in_ideal E' _).2 ((unit_norm_iff_not_in_ideal E _).1 o)
    refine ⟨fun a b => ?_, fun s f => (three s).2 fun l a ha t q i j =>
      h.fixed l a ha t q i j E'.p E'.e s o f⟩
    obtain ⟨_, ⟨b', ⟨t, q⟩, rfl⟩, z⟩ :=
      h.distance_is_little_o 0 rfl (u a) (u b) ⟨_, h_arith ▸ hu a⟩ ⟨_, h_arith ▸ hu b⟩ E'.p E'.e o
    obtain ⟨b', rfl, q'⟩ :=
      lift (t := pair_nat_to_int_cast b + 3 • t) (by
        rw [q, hu, e₃, smul_add, mul_comm 3, mul_smul (16 * k)])
    exact ⟨b', t, q', z⟩
  have key (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p) (o : ‖ι ((3 * x : 𝓞 K) : K)‖ = 1) :=
    let E : prime_above_structure (theory_with_continuous_lub.height_one_spectrum_ideal_padic_norm_valuation_ideals (ι.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (good E o).1 (h _ E o) E
  refine ⟨?_, fun l a ha t q i j p _ ι s o f => (three s).1 ((key p ι o).2 s f) l a ha t q i j⟩
  rintro l hl a b ⟨s, hs⟩ ⟨t, ht⟩ p _ ι o
  obtain rfl : l = 0 := map_injective_matrix_quadratic_forms_3 hl
  obtain ⟨a, rfl, -⟩ := lift (h_arith ▸ hs)
  obtain ⟨b, rfl, -⟩ := lift (h_arith ▸ ht)
  obtain ⟨b', t', q, z⟩ := (key p ι o).1 a b
  exact ⟨_, ⟨u b', ⟨t', by rw [hu, hu, q, e₃, smul_add, mul_comm 3, mul_smul (16 * k)]⟩, rfl⟩, z⟩

end matrix_quadratic_forms

end
