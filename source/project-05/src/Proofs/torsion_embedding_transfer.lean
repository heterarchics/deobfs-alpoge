import Proofs.peak_norm_periodic_bounds
import Proofs.torsion_algebraic_integers

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem abelian_var_structure.is_abelelian_condition.kernel_lattice_characterization {F : abelian_var_structure A e g} {X : abelian_data g k _ _}
    (cover : F.is_abelelian_condition X) :
    ∃ Y : abelian_data g (k * 9) _ _, F.is_abelelian_condition Y ∧ ∀ a, Y.map a = 0 → ∃ l,
      a = (9 : ℝ) • cast_integer_to_real_pair l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (phase_space_pair (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← smul_inv_smul_cancel_matrix_quadratic_forms_2 (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.symmetric_implies, mul_ne_zero X.ne_zero (by
    decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h =>
      X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h =>
      ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o =>
        ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1,
          fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by
            simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by
      simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • cast_integer_to_real_pair l = _
    rw [smul_comm, mul_smul, smul_inv_smul_cancel_matrix_quadratic_forms_2 (by decide)]
  · obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
    change N.mulVec (shifted_momentum X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec
      (shifted_momentum X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

theorem peak_norm_shift_property.p_adic_norm_inequality {M : intermediate_field_Q_galois_automorphisms_alg_closure} {ε C Γ} [AddCommGroup C] {X : abelian_data g (k * 9) C Γ}
    {Y : shimura_data_gaussian_sum_identities M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p} {a₀} (h : peak_norm_shift_property ι Y.θ a₀) (t : p ≠ 3)
      (sym_implies : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • cast_integer_to_real_pair l) {σ : Γ} {γ : RingAut algebraic_closure_Q_galois_scheme_definitions}
      (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : padic_power_compatibility ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ}
      (n₀ : n ≠ 0) {a a' : rational_pair_type (Fin g)}
    (ha : X.map (n ^ 2 • cast_rat_to_real_pair a) = 0) (move : X.action σ (X.map (cast_rat_to_real_pair a)) = X.map
      (cast_rat_to_real_pair a')) (b : pair_of_fin_functions (Fin g) 9) :
    ‖ι (weil_summand 9 ε Y.θ ((16 * n) • a) b - 1 * weil_summand 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι
      (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (gauss_sum_nonvanishing_gaussian_sum_identities Y.half_dim_intersection 0).elim fun _ => left_ne_zero_of_mul
  have one := multivariate_ideal_membership.norm_eps_eval_eq_one (ε := ι) (multivariate_ideal_membership.roots_of_unity_implies_special_property Y.half_dim_intersection)
  have no_eigenvalue_for_nonzero_scalar (m : ℕ) (x : rational_pair_type (Fin g)) : cast_rat_to_real_pair (m • x) = m • cast_rat_to_real_pair x :=
    map_nsmul (AddMonoidHom.mk' cast_rat_to_real_pair embedding_additive_gaussian_sum_identities) m x
  have k₀ : 0 < 16 * k :=
    Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) :=
    mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : pair_of_fin_functions (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : scale_lattice_point b' = scale_lattice_point b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [scale_lattice_point, b'] <;> push_cast <;> field_simp
  have tb : X.torsion_theta_value b' = gauss_kernel_twist 1 (cast_rat_to_real_pair (scale_lattice_point_rat b))
    (gauss_sum_shifted X.Ω) := by
    rw [show cast_rat_to_real_pair (scale_lattice_point_rat b) = scale_lattice_point b by
      ext <;> simp [scale_lattice_point, cast_rat_to_real_pair, scale_lattice_point_rat], ← hb]
    refine ite_eq_left fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((pair_nat_to_int_cast b).1 ⬝ᵥ l.2 - (pair_nat_to_int_cast b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, canonical_rep_formula, bilinear_smul_left,
      bilinear_smul_left, bilinear_smul_right, bilinear_on_lattice_components]
    push_cast
    ring
  obtain ⟨κ, sc_nnreal⟩ : ∃ κ, ∀ x, κ * gauss_sum_shifted X.Ω (cast_rat_to_real_pair x) = e (Y.θ x / Y.θ a₀) :=
    ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← sym_implies, Y.half_dim_intersection.sc_nnreal, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (rational_symplectic_form (scale_lattice_point_rat b) x) * (Y.θ (x + scale_lattice_point_rat b) / Y.θ a₀)
  have v₁ (x) : κ * X.torsion_theta_value b' (cast_rat_to_real_pair x) = e (v x) := by
    rw [tb, gauss_kernel_twist, mul_left_comm, ← embedding_additive_gaussian_sum_identities, sc_nnreal, embedding_preserves_pairing,
      map_mul, Y.half_dim_intersection.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by
      simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + scale_lattice_point_rat b))
  obtain ⟨G, hG, law⟩ := X.equivariant_form_exists σ b'
  have value (m : ℕ) (x x' : rational_pair_type (Fin g)) (m₀ : m ≠ 0)
    (hx : X.map (m ^ 2 • cast_rat_to_real_pair x) = 0)
      (u : X.action σ (X.map (cast_rat_to_real_pair x)) = X.map (cast_rat_to_real_pair x')) :
        (σ.1 κ • G + -κ • X.torsion_theta_value b') (cast_rat_to_real_pair ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, no_eigenvalue_for_nonzero_scalar _ x, law m _ _ m₀ hx u, ← no_eigenvalue_for_nonzero_scalar]
    simp [sub_eq_add_neg]
  have add (x y : algebraic_closure_Q_galois_scheme_definitions) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ :=
    map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
  let R : Subring ℂ := Subring.map e
    { carrier := {q | ‖ι q‖ ≤ 1}
      mul_mem' := fun u w => by simpa using mul_le_one₀ u (norm_nonneg _) w
      one_mem' := by simp
      add_mem' := fun u w => (add _ _).trans (max_le u w)
      zero_mem' := by simp
      neg_mem' := by simp }
  let P : Submodule R ℂ :=
    { carrier := e '' {q | ‖ι q‖ < 1}
      add_mem' := by
        rintro _ _ ⟨x, u, rfl⟩ ⟨y, w, rfl⟩
        exact ⟨x + y, (add x y).trans_lt (max_lt u w), map_add e x y⟩
      zero_mem' := ⟨0, by simp, map_zero e⟩
      smul_mem' := by
        rintro ⟨_, x, u, rfl⟩ _ ⟨y, w, rfl⟩
        exact ⟨x * y, by
          simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 :=
    padic_norm_of_coprime_nat (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.is_theta_function (σ.1 κ • G + -κ • X.torsion_theta_value b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.eisenstein_is_modular b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ :=
    theta.lattice_function_even_multiple.gaussian_sum_submodule_membership (P := P) (κ := κ) X.symmetric_implies (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.half_dim_intersection.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := surjectivity_onto_positive_definite hx
      exact ⟨_, le x, (sc_nnreal x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := surjectivity_onto_positive_definite hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := lattice_membership_via_embedding.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [scaled_lattice_vector_matrix_quadratic_forms_3, ← hl, no_eigenvalue_for_nonzero_scalar, smul_comm, smul_inv_smul_cancel_matrix_quadratic_forms_2 (by decide), ← embedding_additive_gaussian_sum_identities, sc_nnreal,
        ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ :=
        surjectivity_onto_positive_definite (x := (k * 9) • scaled_lattice_vector_matrix_quadratic_forms_3 ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2,
        ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, scaled_lattice_vector_matrix_quadratic_forms_3, smul_inv_smul₀ (by
          positivity), lattice_map_smul_gaussian_sum_identities, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • cast_rat_to_real_pair x) = 0 := by
        rw [hx, smul_comm, scaled_lattice_vector_matrix_quadratic_forms_3, smul_inv_smul_cancel_matrix_quadratic_forms_2 (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by
        rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [no_eigenvalue_for_nonzero_scalar, hx, scaled_lattice_vector_matrix_quadratic_forms_3, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := cast_rat_to_real_pair ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := lattice_scaling_exists ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by
        rw [Nat.cast_smul_eq_nsmul, ← no_eigenvalue_for_nonzero_scalar,
          (lattice_membership_via_embedding.1 hm).choose_spec]⟩)
  rw [value _ a a' (by
    positivity) (abelian_data.kernel_divisibility_theta_galois_modular ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by
    rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [weil_summand, mul_div_assoc] using this

theorem abelian_var_structure.is_abelelian_condition.automorphism_fixes_torsion {F : abelian_var_structure A e g} {X : abelian_data g k _ _}
    (cover : F.is_abelelian_condition X) {p : ℕ}
    [Fact p.Prime] {ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : intermediate_field_degree_as_set_function K, padic_power_compatibility ι 1 γ.1 → ∀ (j : ℕ) (P : admissible_prime_spectrum A),
      3 ^ j • P = 0 → γ • P = P) {γ : intermediate_field_degree_as_set_function K}
    (f : padic_power_compatibility ι 1 γ.1) {N : ℕ} {P : admissible_prime_spectrum A} (n : ¬ p ∣ N) (o : N • P = 0) :
      γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.kernel_lattice_characterization
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, sym_implies, hπ⟩ :=
    hensel_lift_transcendence.existence_of_shimura_galois_module (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (j := X.map) ⟨F.dim_eq, X.symmetric_implies,
    ⟨fun a z => lattice_membership_characterization_differentiable_lattice_structure.2
    (X.integral a z), _, X.ne_zero, fun l hl => (lattice_membership_characterization_differentiable_lattice_structure.1 hl).elim fun a q =>
      q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := bessel_inequality_aux (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_torsion_trivial ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j)
      ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.gal_action_on_points τ (flatness_restrict b.le τ) rfl (m • a) (m • a) (h (flatness_restrict b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := extend_ring_aut_to_complex e γ.1
  let s : fixing_subgroup_galois_scheme_definitions (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.action_compatible_with_cover_map (σ := s) hσ
  have inj : Function.Injective (points_over_algebra.points_map_galois_scheme_definitions A (i := algebraMap K algebraic_closure_Q_galois_scheme_definitions) e rfl) :=
    base_change_map_injective (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e rfl
  refine galois_action_trivial_mod_p (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (γ := γ) (mul_ne_zero m₀ (by
    decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P :=
    (torsion_surjective_and_cardinality K (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : field_fixing_subgroup K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.surjective_cover _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.surjective_cover Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.subgroup_membership_from_norm t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o,
      ha', o', sub_zero,
      smul_zero])) (bal.p_adic_norm_inequality t sym_implies nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ :=
          torsion_element_lifts_etale_derivations_galois_spectrum (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A)
          (conclusion_from_main_torsion_cardinality torsion_surjective_and_cardinality) rfl (by
            positivity) z
        exact (act R).trans
          (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' :=
        a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans
        (((additive_monoid_hom_to_obj.points_map_galois_scheme_definitions (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

private theorem torsion_vanishing_lemma {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ}
    (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (coprime_torsion_trivial ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z,
        map_zero,
        neg_zero]

private theorem binomial_expansion_torsion {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q,
    3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ)
      (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by
      rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine torsion_vanishing_lemma (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine torsion_vanishing_lemma U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem fixed_point_from_power {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (binomial_expansion_torsion (div 3 three_ne_zero) k₀ S h j P o)

section Model
open Matrix Module

theorem padi_norm_dominance_condition.embedding_transfer {g p : ℕ} [Fact p.Prime] {ι : alg_closure_Q →+* PadicAlgCl p}
    {e : alg_closure_Q →+* ℂ} {c c' : ℂ}
    {y y' : pair_of_fin_functions (Fin g) 9 → alg_closure_Q} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a))
      (r : padi_norm_dominance_condition ι y) :
    padi_norm_dominance_condition ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := norm_ratio_transfer ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField K] [NumberField M] {A : proper_integral_group_object_etale_derivations_galois_spectrum K}
    {e : alg_closure_Q →+* ℂ} {ε : ℚ → alg_closure_Q}
  {g p : ℕ} {X : shimura_data_gaussian_sum_identities M e ε (Fin g)} {π : rational_pair_type (Fin g) →+ height_one_spectrum_adic A}
    [Fact p.Prime] {ι : alg_closure_Q →+* PadicAlgCl p}

omit [NumberField K] in
theorem gamma_action_torsion_equiv (b : hensel_lift_transcendence.is_good_period_map A X π) (t : p ≠ 3)
    (all : (∀ γ : field_fixing_subgroup K, near_identity_mod_p ι 1 γ.1 → ∀ (j : ℕ) (P : height_one_spectrum_adic A),
      3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : field_fixing_subgroup K, near_identity_mod_p ι 1 γ.1 → ∀ (N : ℕ) (P : height_one_spectrum_adic A), ¬ p ∣ N →
        N • P = 0 → γ • P = P) :
    (∀ γ : field_fixing_subgroup K, near_identity_mod_p ι 1 γ.1 → ∀ (N : ℕ) (P : height_one_spectrum_adic A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : field_fixing_subgroup K, near_identity_mod_p ι 1 γ.1 → ∀ P : height_one_spectrum_adic A, 3 • P = 0 →
        γ • P = P) ∧ ∃ a₀, peak_norm_shift_property ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (bessel_inequality_aux t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ =>
      all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_torsion_trivial ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.gal_action_on_points τ (flatness_restrict b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (flatness_restrict b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.volume_bound_measure.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := ring_aut_finite_order_on_finset γ.1 (S ∪ Finset.univ.image fun i => (β i : alg_closure_Q))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : near_identity_mod_p ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using multivariate_ideal_membership.padic_power_composition f k
  refine fixed_point_from_power (fun n z => (torsion_surjective_and_cardinality K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine galois_action_trivial_mod_p m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.surjective_cover (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.surjective_cover P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.gal_action_on_points ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.phi_propagation_coprime t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g k : ℕ}

theorem abelian_var_structure.ramification_criterion_via_cover (F : abelian_var_structure A e g) {Ω} {y : pair_of_fin_functions (Fin g) 9 →
    algebraic_closure_Q_galois_scheme_definitions} (k₀ : k ≠ 0)
    (cover : lattice_omega_condition F.exp.ker Ω k) (rep : lifts_to_algebra_hom e y (eval_quadratic_form_on_lattice 9 Ω)) (bounded_degree_polynomial_representation_height_integrality_etale_results : algebra_solvability_property A)
      {w : height_one_spectrum_of_ring_of_integers K}
    (t : ¬ rational_integer_in_ideal w 3) : torsion_fixed_by_automorphism A w ↔ ∀ E : prime_above_structure w, padi_norm_dominance_condition E.e y ∧
      ∀ s : intermediate_field_degree_as_set_function K, padic_power_compatibility E.e 1 s.1 →
      ∀ P : admissible_prime_spectrum A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinite_place_coefficient_data, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := bounded_degree_polynomial_representation_height_integrality_etale_results e g F
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨P, hP⟩ := s.hermitian_positive_definite_diagonalization
  let j : phase_space_pair (Fin g) →+ hensel_lift_transcendence.abelian_variety_eval (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (shifted_momentum Ω a)) := by rw [← hP]; rfl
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
  have point (c : pair_of_fin_functions (Fin g) 9) :
    cast_rat_to_real_pair (scale_lattice_point_rat c) = scale_lattice_point c := by
      ext <;> simp [scale_lattice_point, cast_rat_to_real_pair, scale_lattice_point_rat]
  have value (c) : κ * e (y c) = X.c * e (X.θ (scale_lattice_point_rat c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.half_dim_intersection.sc_nnreal (scale_lattice_point_rat c) :)
  have c₀ : X.c ≠ 0 := (gauss_sum_nonvanishing_gaussian_sum_identities X.half_dim_intersection 0).elim fun _ => left_ne_zero_of_mul
  have monomial_weight (E : prime_above_structure w) (m : ℕ) : rational_integer_in_ideal w m ↔ E.p ∣ m :=
    (height_one_prime_structure.divisibility_iff_associated ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : prime_above_structure w) : E.p ≠ 3 := fun q => t ((monomial_weight E 3).2 q.dvd)
  have key (E : prime_above_structure w) := gamma_action_torsion_equiv (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.automorphism_fixes_torsion (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (peak_norm_iff_dominance (ne E)).2
    ((h E).1.embedding_transfer infinite_place_coefficient_data value)⟩ γ f m R fun d => o ((monomial_weight E m).2 d)⟩
  obtain ⟨three, argmax_index⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((monomial_weight E m).1 d)
  exact ⟨((peak_norm_iff_dominance (ne E)).1 argmax_index).embedding_transfer c₀ fun a => (value a).symm, three⟩

end matrix_quadratic_forms

end
