import Proofs.quadratic_form_height_bound
import Proofs.homogeneous_poly_scaling

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module NumberField Height MvPolynomial

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g k m n B : ℕ}
    {F : abelian_var_structure A e g}
  {X : abelian_data g k (points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))) (fixing_subgroup_galois_scheme_definitions (e '' K))} {ω c : ℂ}

theorem main_effective_result (frames : main_conjecture_statement_matrix_quadratic_forms_6) (linear : isomorphism_criterion)
    (betweenness_triangle_inequality : main_equivalence_prop)
    (random_group_action_step : span_membership_property) (cover : F.is_abelelian_condition X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (automorphism_separating_valuation : ∀ z ∈ K, fixed_by_ring_autos_mod_p n z) (good : bounded_degree_property_matrix_quadratic_forms g n A) (c₀ : c ≠ 0)
      (h : X.bounded_orbit_point (bound_b_k g k) B ω)
    (low : ∀ b, X.algebraic_and_bounded_theta (bound_b_k g k) B (c • X.torsion_theta_value b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (bound_b_k g k • x) = 0 → σ (c * X.torsion_theta_value b x) = c * X.torsion_theta_value b x)
    (hD : height_bound_formula_matrix_quadratic_forms_3 b n k B + n * B * (2 * bound_b_k b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : construction_data_structure_matrix_quadratic_forms g k m, C.good_hypotheses K n ∧
      C.choice_admissibility ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.character_origin_condition A ∧ (∀ a, X.map (cast_integer_to_real_pair (pair_nat_to_int_cast a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, lift_to_away_den (16 * k) X.Ω (scaled_lattice_vector_matrix_quadratic_forms_3 (scaled_tower_exponent_bound g k) (pair_nat_to_int_cast l)) a = c⁻¹ * e
          (C.table l a) := by
  have k₀ := X.ne_zero
  have M₀ : bound_b_k g k ≠ 0 := by
    unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    abelian_data.bounded_family_with M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.existence_of_independence_data
  obtain ⟨A', ch, iso, origin, points⟩ :=
    exists_tate_curve_reduced frames linear cover s model fun i => (hψ i).instance_construction_discriminant_height_main
  have zero : X.map (bound_b_k g k • 0) = 0 := by simp
  choose o ho using fun i =>
    fixed_element_in_composed_range (K := K) e ((hψ i).low 0 zero).extension_is_algebraic fun σ => by
    simpa using s.symmetry_of_relation_under_sigma σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := tower_exponent_bound_monotone_in_first_argument (N := 16 * k) (by omega) hg
  have T₀ : scaled_tower_exponent_bound g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (bound_b_k g k • scaled_lattice_vector_matrix_quadratic_forms_3 (scaled_tower_exponent_bound g k) l) = 0 := by
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, show bound_b_k g k = k * scaled_tower_exponent_bound g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (scaled_tower_exponent_bound g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, neg_step_approximation_integrability, mem⟩ := extend_number_field_for_orbit e h.low.extension_is_algebraic h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.exists_bounded_polynomial_encoding (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).extension_is_algebraic fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).extension_is_algebraic fun σ q =>
    ((s.symmetry_of_relation_under_sigma σ i).equivariant_relation_on_torsion M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.dual_basis_of_independent M₀ dvd_rfl h hψ
  have t0 : scaled_lattice_vector_matrix_quadratic_forms_3 (ν := Fin g) (scaled_tower_exponent_bound g k) 0 = 0 := by ext <;> simp [scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair]
  have rational_theta_series (a : pair_of_fin_functions (Fin g) 8) (a') (q : pair_nat_to_int_cast a' = (2 * k) • pair_nat_to_int_cast a) :
    e (w 0 a') = c * eval_quadratic_form_on_lattice 8 X.Ω a := by
    have : scale_lattice_point a' = scale_lattice_point a := by
      rw [canonical_rep_formula, canonical_rep_formula, q,
        ← natCast_zsmul, lattice_map_smul_gaussian_sum_identities, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, equals_matrix_quadratic_forms X.symmetric_implies, gauss_kernel_twist, symplectic_form_gaussian_sum_identities, complex_exp_zero,
      eval_quadratic_form_on_lattice, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : pair_of_fin_functions (Fin g) 8 =>
    (⟨_, rational_theta_series a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [pair_nat_to_int_cast])⟩ : ∃ y, e y = c * eval_quadratic_form_on_lattice 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k) =>
    scaled_lattice_vector_matrix_quadratic_forms_3 (scaled_tower_exponent_bound g k) (pair_nat_to_int_cast l)
  have col (a) (d : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point a)) :
    (e ∘ fun l => w (pair_nat_to_int_cast l) a) = c • R (X.torsion_theta_value a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [equals_matrix_quadratic_forms X.symmetric_implies, abelian_data.torsion_theta_value, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (pair_nat_to_int_cast l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → algebraic_closure_Q_galois_scheme_definitions) (z : Fin m → algebraic_closure_Q_galois_scheme_definitions) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : lifts_to_algebra_hom e y (eval_quadratic_form_on_lattice 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k)) (a : pair_of_fin_functions (Fin g) k)
    (ha : X.map (cast_integer_to_real_pair (pair_nat_to_int_cast a)) = 0) (t)
      (q : pair_nat_to_int_cast l = (4 * scaled_tower_exponent_bound g k) • (pair_nat_to_int_cast a + k • t)) (i j)
        (γ : intermediate_field_degree_as_set_function K)
      (p : ∀ P : admissible_prime_spectrum A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (pair_nat_to_int_cast l) / v j (pair_nat_to_int_cast l)) = v i (pair_nat_to_int_cast l) / v j
        (pair_nat_to_int_cast l) := by
    have z (i) := cover.greedy_fix (s.symmetry_of_relation_under_sigma · i) (x := cast_integer_to_real_pair (pair_nat_to_int_cast a + k • t)) (by
      rw [lattice_map_additive_gaussian_sum_identities, ← natCast_zsmul, lattice_map_smul_gaussian_sum_identities, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (pair_nat_to_int_cast l)).trans (congrArg _ (by
        rw [q, scaled_lattice_vector_matrix_quadratic_forms_3, ← natCast_zsmul, lattice_map_smul_gaussian_sum_identities, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (cast_integer_to_real_pair (pair_nat_to_int_cast a)) = 0}, fun l => w (pair_nat_to_int_cast l), y,
    fun i l => v i (pair_nat_to_int_cast l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [cast_integer_to_real_pair, pair_nat_to_int_cast])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.symmetric_implies, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((betweenness_triangle_inequality K A e g F _ k n y hn k₀ cover.kernel_membership_matrix_quadratic_forms rep).1 good).1, fun l a ha t q i j =>
        galois_descent_criterion_matrix_quadratic_forms hn automorphism_separating_valuation good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine span_membership_lift_through_ring_hom e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (random_group_action_step _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.kernel_membership_criterion a).1 d, rfl⟩, col a d⟩))
    · rw [abelian_data.torsion_theta_value, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine span_membership_lift_through_ring_hom e (col a ((X.kernel_membership_criterion a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.y_bound_implies_integral a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := periodic_function_structure.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).lattice_function_even_multiple) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.multivariate_polynomial_vanishing_on_grid X.symmetric_implies (.mul_right (by decide) _) T₀ (by
      simp [scaled_tower_exponent_bound]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (rational_theta_series a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have sigma_tendsto_at_top : (m ^ tower_exponent_bound_matrix_quadratic_forms g (16 * k)) ^ 2 *
      (filtration_product_bound_instance B (tower_exponent_bound_matrix_quadratic_forms g (16 * k) * filtration_product_bound_instance B B) + 1) *
        finrank ℚ K ≤ height_bound_formula_matrix_quadratic_forms_3 b n k B := by
      rw [height_bound_formula_matrix_quadratic_forms_3, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold filtration_product_bound_instance
        gcongr
    have small : m ≤ height_bound_formula_matrix_quadratic_forms_3 b n k B ∧ n ≤ height_bound_formula_matrix_quadratic_forms_3 b n k B ∧
      filtration_product_bound_instance B B ≤ height_bound_formula_matrix_quadratic_forms_3 b n k B := by
      have := Nat.le_mul_of_pos_right (filtration_product_bound_instance B B) (two_pos.trans_le hn)
      unfold height_bound_formula_matrix_quadratic_forms_3
      omega
    have tag_of : scaled_tower_exponent_bound g k ≤ bound_b_k b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (neg_step_approximation_integrability.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tag_of _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans sigma_tendsto_at_top)))
    have hB : height_bound_formula_matrix_quadratic_forms_3 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : bounded_log_height D (e z)) := partial_encoding_roundtrip (algebraMap L algebraic_closure_Q_galois_scheme_definitions) ⟨z, p⟩ deg
      ((bounded_log_height.log_height_bound_by_growth (i := e.comp (algebraMap L algebraic_closure_Q_galois_scheme_definitions)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ partial_encoding_roundtrip (algebraMap K algebraic_closure_Q_galois_scheme_definitions) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((sigma_tendsto_at_top.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine construction_data_structure_matrix_quadratic_forms.character_origin_condition.membership_sub_abelian_group ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.zmodq_module_extension s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.auxiliary_height_bound_existence_matrix_quadratic_forms M₀ dvd_rfl h hψ (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))
      (fun _ => fixed_element_in_composed_range e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination algebraic_closure_Q_galois_scheme_definitions fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial covering_data_structure_matrix_quadratic_forms

variable {K : intermediate_field_Q_galois_scheme_definitions} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C]
    [AddCommGroup C']
  {Y : covering_data_structure_matrix_quadratic_forms g q m C (fixing_subgroup_galois_scheme_definitions (e '' K))} {Y' : covering_data_structure_matrix_quadratic_forms g q m' C'
    (fixing_subgroup_galois_scheme_definitions (e '' K))} {c : construction_data_structure_matrix_quadratic_forms g k m}
  {c' : construction_data_structure_matrix_quadratic_forms g k m'}

private theorem near_diagonal_matrix_solvability {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R')
    (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j,
      y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((multivariate_ideal_membership.ring_hom_linear_dependence_equivalence φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sum_over_product_type_restriction {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β]
    (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem lattice_cover_modulo_scaling {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : pair_of_fin_functions (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), pair_nat_to_int_cast l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := shift_decomposition_mod_m (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) s) = 0 from rfl, zero_add, zero_add,
    natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem metric_from_lattice_embedding (l : indexed_function_space g k) :
    scaled_lattice_element l = ((16 * scaled_tower_exponent_bound g k : ℕ) : ℝ)⁻¹ • cast_integer_to_real_pair (pair_nat_to_int_cast l) := by
  rw [scaled_lattice_element, scaled_lattice_vector_matrix_quadratic_forms_3, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem coordinate_polynomials_exist (k₀ : k ≠ 0) (l : indexed_function_space g k) : ∃ l' : indexed_function_space g k,
    (∃ t, pair_nat_to_int_cast l' = 2 • (pair_nat_to_int_cast l + (8 * k * scaled_tower_exponent_bound g k) • t)) ∧
      ∀ {m C} [AddCommGroup C] {Γ}
      (Y : covering_data_structure_matrix_quadratic_forms g q m C Γ), q ∣ k →
        Y.cover.map (scaled_lattice_element l') = Y.cover.map (2 • scaled_lattice_element l) := by
  obtain ⟨l', t, h⟩ := lattice_cover_modulo_scaling (s := 16 * k * scaled_tower_exponent_bound g k)
    (by have := nonvanishing_of_nonzero_param (g := g) k₀; positivity) (2 • pair_nat_to_int_cast l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [cover_map_congruence_reduction k₀ hq h, metric_from_lattice_embedding, two_smul, two_smul, lattice_map_additive_gaussian_sum_identities, smul_add]

variable {U : phase_space_pair (Fin g) ≃ₗ[ℝ] phase_space_pair (Fin g)}

private theorem covering_data_structure_matrix_quadratic_forms.linear_map_compatibility_structure.congr {U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)}
    (h : Y.linear_map_compatibility_structure Y' U) {a b : phase_space_pair (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem covering_data_structure_matrix_quadratic_forms.linear_map_compatibility_structure.le_integer_shift {U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)}
    (h : Y.linear_map_compatibility_structure Y' U) {a : phase_space_pair (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def rule_pair_list (k : ℕ) (U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)) :
    Set (indexed_function_space g k × indexed_function_space g k) :=
  {p | (16 * scaled_tower_exponent_bound g k) • Y.cover.map (scaled_lattice_element p.1) = 0 ∧
    Y'.cover.map (U (scaled_lattice_element p.1)) = Y'.cover.map (scaled_lattice_element p.2)}

private theorem cover_congruence_pair_swap_symmetry (h : Y.linear_map_compatibility_structure Y' U) (h' : Y'.linear_map_compatibility_structure Y U.symm) :
    Prod.swap ⁻¹' rule_pair_list Y Y' k U = rule_pair_list Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.le_integer_shift hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.le_integer_shift hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem cover_relation_implies_equivalence (v : c.good_hypotheses K n) (dvd : q ∣ k) (t : Y.embedding_compatibility_dense_set_cover_map e c)
    (t' : Y'.embedding_compatibility_dense_set_cover_map e c')
    {U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)} (h : Y.linear_map_compatibility_structure Y' U) (triple_from_pair : ∃ G,
      Y.homogeneous_polynomial_relation Y' d (Y.unit_graph_submodule Y' U) G) :
    c.pair_separation_condition c' q d (rule_pair_list Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := nonvanishing_of_nonzero_param (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * scaled_tower_exponent_bound g k) • Y.cover.map (scaled_lattice_element l) = 0 := by
      rw [← map_nsmul, metric_from_lattice_embedding, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by
        positivity), hx,
        show cast_integer_to_real_pair (q • x) = q • cast_integer_to_real_pair x from map_nsmul (pair_to_module_homomorphism g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := existence_of_cover_preimage k₀ dvd (h.le_integer_shift z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := triple_from_pair
  choose w hw using fun i => derivation_linear_combination (hG i)
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  have origin : ∀ i, Y.psi_eval_dense_set_cover_map 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.psi_eval_dense_set_cover_map, metric_from_lattice_embedding,
      show pair_nat_to_int_cast (0 : indexed_function_space g k) = 0 from rfl,
      embedding_of_zero_is_zero, smul_zero]
  obtain ⟨y, hy, y₀⟩ := near_diagonal_matrix_solvability e (fun z : _ × Fin m' × Fin m' => z.1 ∈ rule_pair_list Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (scaled_lattice_element p.1) (scaled_lattice_element p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.psi_eval_dense_set_cover_map, t'.psi_eval_dense_set_cover_map] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sum_over_product_type_restriction _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sum_over_product_type_restriction _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sum_over_product_type_restriction _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.psi_eval_dense_set_cover_map 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by
    rwa [sum_over_product_type_restriction _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sum_over_product_type_restriction _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sum_over_product_type_restriction _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2,
      sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem action_preserves_sub_matrix_compatibility (t : Y.embedding_compatibility_dense_set_cover_map e c) {s : RingAut algebraic_closure_Q_galois_scheme_definitions}
    {σ : fixing_subgroup_galois_scheme_definitions (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : indexed_function_space g k}
    (h : Y.action σ (Y.cover.map (scaled_lattice_element l)) = Y.cover.map (scaled_lattice_element l')) :
      c.perm_preserves_agreement_sets s l l' := by
  obtain ⟨a, ha⟩ := action_cover_map_characterization.1 h
  simp only [t.psi_eval_dense_set_cover_map, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem construction_data_structure_matrix_quadratic_forms.bidirectional_cover_equiv (v : c.good_hypotheses K n) (v' : c'.good_hypotheses K n') (dvd : q ∣ k)
    (t : Y.embedding_compatibility_dense_set_cover_map e c)
    (t' : Y'.embedding_compatibility_dense_set_cover_map e c') {U : phase_space_pair (Fin g) ≃ₗ[ℝ] phase_space_pair (Fin g)} (h : Y.linear_map_compatibility_structure Y' U)
      (h' : Y'.linear_map_compatibility_structure Y U.symm)
    (triple_from_pair : ∃ G, Y.homogeneous_polynomial_relation Y' d (Y.unit_graph_submodule Y' U) G) (h_decomp_symm : ∃ G,
      Y'.homogeneous_polynomial_relation Y d (Y'.unit_graph_submodule Y U.symm) G) :
    c.exists_paired_set c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := nonvanishing_of_nonzero_param (g := g) k₀
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  refine ⟨rule_pair_list Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_,
    cover_relation_implies_equivalence v dvd t t' h triple_from_pair, ?_⟩
  · have z : scaled_lattice_element (0 : indexed_function_space g k) = 0 := by
      rw [metric_from_lattice_embedding, show pair_nat_to_int_cast (0 : indexed_function_space g k) = 0 from rfl, embedding_of_zero_is_zero,
        smul_zero]
    simp [rule_pair_list, z]
  · obtain ⟨l, h₁, h₂⟩ := coordinate_polynomials_exist (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := coordinate_polynomials_exist (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := extend_field_automorphism_to_complex e s.1
    let τ : fixing_subgroup_galois_scheme_definitions (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * scaled_tower_exponent_bound g k) • Y.action τ (Y.cover.map (scaled_lattice_element p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := existence_of_cover_preimage k₀ dvd z
    obtain ⟨l', hl'⟩ := existence_of_cover_preimage k₀ dvd (h.le_integer_shift (hl ▸ z))
    have act := h.action τ (16 * scaled_tower_exponent_bound g k) _ _ (by
      positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, action_preserves_sub_matrix_compatibility t hσ hl.symm,
      action_preserves_sub_matrix_compatibility t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [cover_congruence_pair_swap_symmetry h h']
    exact cover_relation_implies_equivalence v' dvd t' t h' h_decomp_symm

end matrix_quadratic_forms

end
