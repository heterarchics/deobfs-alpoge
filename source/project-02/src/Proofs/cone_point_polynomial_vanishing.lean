import Proofs.galois_equivariance_lattice
import Proofs.hermitian_form_reduction

section

open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediate_field_Q_galois_automorphisms_alg_closure}
  {e : alg_closure_Q →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (phase_space_pair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × phase_space_pair (Fin g))}

theorem exists_finite_set_fixed_points {j : phase_space_pair (Fin g) →+ A}
    {φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M) →* Module.End ℤ A} (h : motive_structure Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset alg_closure_Q, ∀ σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M),
      (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : rational_pair_type (Fin g), n • a ∈ integer_lattice_subgroup _ →
        φ σ (j (cast_rat_to_real_pair a)) = j (cast_rat_to_real_pair a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A :=
    AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • cast_integer_to_real_pair l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [cast_integer_to_real_pair]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (lattice_membership_characterization_differentiable_lattice_structure.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := lattice_membership_characterization_differentiable_lattice_structure.1 (scalar_mult_lattice_equiv.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (cast_rat_to_real_pair a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem motive_structure.existence_of_number_field_extension_and_map [NumberField M] {j : phase_space_pair (Fin g) →+ A}
    {φ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M) →* Module.End ℤ A}
    (h : motive_structure Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField M')
      (Φ : field_fixing_subgroup M' →* AddMonoid.End (rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g))), M ≤ M' ∧
        c ≠ 0 ∧ embedding_compatibility_gaussian_sum_identities e Ω c E θ ∧
      galois_action_structure E θ Φ ∧ ∀ (γ : field_fixing_subgroup M') (σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M)),
        (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : rational_pair_type (Fin g), φ σ (j (cast_rat_to_real_pair a)) = j (cast_rat_to_real_pair a') →
          Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.linear_map_and_scalar_existence_for_automorphism
  have k₁ := h.ker.1
  let π : rational_pair_type (Fin g) →+ A := j.comp (lattice_to_module_hom g)
  have hπ : ∀ a, π a = j (cast_rat_to_real_pair a) := fun _ => rfl
  have h_sym_replace : ∀ a b : rational_pair_type (Fin g), (symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair a) (cast_rat_to_real_pair b) : ℂ) =
    (rational_symplectic_form a b : ℚ) := fun a b => by
    simp [symplectic_form_gaussian_sum_identities, rational_symplectic_form, cast_rat_to_real_pair, dotProduct]
  have key : ∀ σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ integer_lattice_subgroup _ → φ σ (π b) = π b) →
      ∃ (U : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g)) (d : ℂ), (∀ l ∈ integer_lattice_subgroup _,
        U l ∈ integer_lattice_subgroup _) ∧
        (∀ a, K • a ∈ integer_lattice_subgroup _ → σ.1 (gauss_sum_shifted Ω (cast_rat_to_real_pair a)) = d * gauss_sum_shifted Ω
          (cast_rat_to_real_pair a)) ∧ ∀ a, n • a ∈ integer_lattice_subgroup _ →
          φ σ (π a) = π (U a) ∧ σ.1 (gauss_sum_shifted Ω (cast_rat_to_real_pair a)) = d * gauss_sum_shifted Ω
            (cast_rat_to_real_pair (U a)) ∧
            ∀ b, n • b ∈ integer_lattice_subgroup _ →
              σ.1 (complex_exponential_factor (rational_symplectic_form a b)) = complex_exponential_factor (rational_symplectic_form (U a) (U b)) :=
              fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, sum_problem_instance_parameters⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := real_linear_map_rational_lift u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ integer_lattice_subgroup _ → φ σ (π a) = π (U' a) :=
      fun a ha => by
      rw [hπ, hπ, v₁, (sum_problem_instance_parameters _ (scalar_mult_lattice_equiv.2 ha)).1]
    have up : ∀ {c : ℕ} {a : rational_pair_type (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ integer_lattice_subgroup _ →
        (n * (2 * K ^ 2)) • a ∈ integer_lattice_subgroup _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (sum_problem_instance_parameters _ (scalar_mult_lattice_equiv.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(sum_problem_instance_parameters _ (scalar_mult_lattice_equiv.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        invariant_under_lattice_preserving_map h.sg K0 (fun b hb => ?_) ha]
      refine image_lattice_equiv.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← h_sym_replace, ← h_sym_replace, v₁, v₁]
      exact (sum_problem_instance_parameters _ (scalar_mult_lattice_equiv.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (scalar_mult_lattice_equiv.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := lattice_scaling_exists a
      obtain ⟨S, hS⟩ := exists_finite_set_fixed_points h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, C0prime_lower_bound⟩ :=
    dense_nonvanishing_set.exists_mem_open
    (isOpen_ne_fun h.sg.theta_analytic_one.gaussian_integral_continuous
    continuous_const) (Function.ne_iff.1 h.sg.theta_nonzero_gaussian_sum_identities)
  obtain ⟨a₀, rfl⟩ := surjectivity_onto_positive_definite x1
  replace C0prime_lower_bound : gauss_sum_shifted Ω (cast_rat_to_real_pair a₀) ≠ 0 := C0prime_lower_bound
  obtain ⟨n₀, n0, hn⟩ := lattice_scaling_exists a₀
  choose θ hθ using fun a : rational_pair_type (Fin g) =>
    fixed_by_ring_auts_implies_in_range e (x := gauss_sum_shifted Ω (cast_rat_to_real_pair a) / gauss_sum_shifted Ω
      (cast_rat_to_real_pair a₀)) fun σ hσ => by
    obtain ⟨k, drop_first_var_aeval, hk⟩ := lattice_scaling_exists a
    let σ' : fixing_subgroup_galois_automorphisms_alg_closure (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero drop_first_var_aeval n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have ceiling_quotient_formula : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have degree_formula_local_embedding_approximation : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 C0prime_lower_bound (by rw [degree_formula_local_embedding_approximation, c, zero_mul])
    rw [map_div₀, ceiling_quotient_formula, degree_formula_local_embedding_approximation, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => adjoin_membership_in_base_field e (x := complex_exponential_factor t)
    (let _ := e.toAlgebra; (algebraic_over_rationals t).tower_top alg_closure_Q)
  obtain ⟨S, hS⟩ := exists_finite_set_fixed_points h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
    ((S₀ ∪ S : Finset alg_closure_Q) : Set alg_closure_Q)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S,
    z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset alg_closure_Q) : Set alg_closure_Q), ⟨⟩,
      le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : field_fixing_subgroup M' => show ∃ σ : fixing_subgroup_galois_automorphisms_alg_closure (e '' M), ∀ z,
    σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := extend_field_automorphism_to_complex e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : fixing_subgroup_galois_automorphisms_alg_closure (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : field_fixing_subgroup M') (N : ℕ), N ≠ 0 → ∃ U, weil_galois_action E θ γ.1 N U ∧
      ∀ a : rational_pair_type (Fin g), N • a ∈ integer_lattice_subgroup _ → φ (s γ) (π a) = π (U a) :=
        fun γ N valuation_bound_submodule => by
    obtain ⟨U, d, u₁, sum_problem_instance_parameters, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 valuation_bound_submodule
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 C0prime_lower_bound (by rw [sum_problem_instance_parameters a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, sum_problem_instance_parameters a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : field_fixing_subgroup M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ integer_lattice_subgroup _ →
    a' ∈ integer_lattice_subgroup _) := fun γ a => by
    obtain ⟨N, valuation_bound_submodule, hN⟩ := lattice_scaling_exists a
    obtain ⟨U, u1, primrec_snd_unpair⟩ := lw γ N valuation_bound_submodule
    exact ⟨U a, primrec_snd_unpair a hN, u1.1 a⟩
  let α : field_fixing_subgroup M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := lift_group_action_to_quotient_galois_automorphisms_alg_closure (L := integer_lattice_subgroup (Fin g)) π.rangeRestrict
    (fun a ha => image_lattice_equiv.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : rational_pair_type (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, C0prime_lower_bound, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ C0prime_lower_bound]⟩, ⟨fun γ N valuation_bound_submodule => (lw γ N valuation_bound_submodule).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N valuation_bound_submodule => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, morphism_evaluation_at_points⟩ := exists_finite_set_fixed_points h valuation_bound_submodule
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (morphism_evaluation_at_points _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

end

section

section
open multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.bi_arithmetically_definable
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem cone_condition_preserved_under_ring_map {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ}
    {y : pair_of_fin_functions (Fin g) r → k} (h : vanishing_implies_product_vanishing ζ D ⊤ y) :
    vanishing_implies_product_vanishing (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → pair_of_fin_functions (Fin g) r) M,
    theta_sum_with_matrix m (e ζ) M = e (theta_sum_with_matrix m ζ M) := fun m M => by
    simp only [theta_sum_with_matrix, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → pair_of_fin_functions (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem polynomial_vanishing_on_cone_points (z : r ≠ 0) {D : ℕ} {y : pair_of_fin_functions (Fin g) r →
    ℂ} (h : vanishing_implies_product_vanishing (complex_exponential_factor (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (pair_of_fin_functions (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ special_point_set g r,
      eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ :=
    (homogeneous_poly_eval_characterization id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (theta_vanishing_equivalence z x).1 (fun Ω s =>
      (hx (cone_gaussian_eval r Ω)).symm.trans (homogeneous_component_vanishing_on_line (fun c =>
        ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ =>
    eval (c • cone_gaussian_eval r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem cone_point_membership_via_polynomial_vanishing (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (bivariate_poly_equivalence g) + 1) → pair_of_fin_functions (Fin g) r → ℂ,
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ special_point_set g r,
        eval (fun j => L j ⬝ᵥ v) Q = 0) {y : pair_of_fin_functions (Fin g) r → ℂ}
    (p : quadradic_density_property (y · ≠ 0)) (h : vanishing_implies_product_vanishing (complex_exponential_factor (1 / r ^ 2)) D ⊤ y) :
      y ∈ special_point_set g r := by
  obtain ⟨o, c, u₀, s₀⟩ := cone_interior_open_connected_nonempty (g := g)
  have im := fun u (s : u ∈ {u : bivariate_poly_equivalence g | valid_kahler_potential (reconstruct_matrix_from_params u)}) =>
    fderiv_injective_on_cone ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : bivariate_poly_equivalence g | valid_kahler_potential (reconstruct_matrix_from_params u)},
    cone_twist_function r u ∈ special_point_set g r := fun u s => cone_image_equals ▸ ⟨u, s, rfl⟩
  obtain ⟨I, project_onto_lie_g, hI⟩ :=
    analytic_image_prime_ideal_existence_nullstellensatz_parametrization o c ⟨u₀, s₀⟩ (analytic_on_cone_domain (r := r))
  obtain ⟨w, hw⟩ :=
    injective_fderiv_implies_coordinate_independence (analytic_on_cone_domain u₀ s₀) (im u₀ s₀)
  have a := prime_ideal_vanishing_extension_nullstellensatz_parametrization project_onto_lie_g D₁ (X ∘ w) (fun Q q =>
    hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [eval_aeval_commute_nullstellensatz_parametrization]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k =>
        polynomial_vanishing_on_cone_points z h k (by
        rw [← cone_image_equals]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using nonvanishing_on_dense_set_cone_integer_matrix ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine cone_closed_set d z ?_ p
  rw [← cone_image_equals]
  refine closure_membership_via_polynomial_separation o c analytic_on_cone_domain im (fun t => ?_) (x := ∏ i,
    X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, cone_twist_function] using b₂
  · rw [cone_image_equals] at k ⊢
    refine cone_closed_set d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem nonvanishing_of_matrix_evaluation {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (s : valid_kahler_potential Ω) :
    quadradic_density_property fun b : pair_of_fin_functions (Fin g) r =>
      gauss_sum_shifted Ω (cast_rat_to_real_pair (scale_lattice_point_rat b)) ≠ 0 :=
        nonvanishing_on_dense_set_cone_integer_matrix ((by norm_num : 2 ∣ 8).trans d) z s

theorem computable_degree_bound_for_cone_to_algebraic :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = complex_exponential_factor (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : pair_of_fin_functions (Fin g) r → k,
      quadradic_density_property (y · ≠ 0) →
      vanishing_implies_product_vanishing ζ (D (g + r)) ⊤ y → matrix_periodicity_condition e y := by
  obtain ⟨A, combined_param, hA⟩ := cone_linear_independence_degree_bound
  obtain ⟨B, tower_height_base, hB⟩ := height_bounded_by.computable_dominated_by_fast_growing combined_param
  have q := height_bounded_by.identity_is_fast_growing.mul height_bounded_by.identity_is_fast_growing
  refine ⟨_, ((q.add (height_bounded_by.constant_function_computable_monotone 2)).mul
    (((tower_height_base.unbounded_implies_monotone.mul (q.add (height_bounded_by.constant_function_computable_monotone 3))).pow
    (q.add (height_bounded_by.constant_function_computable_monotone 1))).add
    (height_bounded_by.constant_function_computable_monotone 1))).1, fun g r k _ e ζ derivative_bound_2 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ :=
    cone_point_membership_via_polynomial_vanishing d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ :=
      bounded_degree_nonzero_polynomial_existence (fun u : special_point_set g r => u.1) (hA g r ((by
        norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (bivariate_poly_equivalence g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod,
        Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (derivative_bound_2 ▸ cone_condition_preserved_under_ring_map e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, cone_gaussian_eval]

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end

end

section
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {k k' : Type} [Field k] [Field k'] {g r D : ℕ} {N : ℕ∞} {ζ : k}
section

theorem ring_hom_linear_dependence_equivalence {κ I : Type} [Fintype κ] (φ : k →+* k') (P : I → Prop) (R : κ → I →
    k) (w : κ → k') :
    (∀ x : κ → k', (∀ i, P i → ∑ m, x m * φ (R m i) = 0) → ∑ m, x m * w m = 0) ↔
      ∀ x : κ → k, (∀ i, P i → ∑ m, x m * R m i = 0) → ∑ m, φ (x m) * w m = 0 := by
  classical
  refine ⟨fun h x a => h _ fun i p => ?_, fun h x a => ?_⟩
  · simpa only [map_sum, map_mul, map_zero] using congrArg φ (a i p)
  let _ := φ.toAlgebra
  let b := Basis.ofVectorSpace k k'
  let s := Finset.univ.biUnion fun m => (b.repr (x m)).support
  have e (m) : x m = ∑ j ∈ s, φ (b.repr (x m) j) * b j := by
    conv_lhs => rw [← b.linearCombination_repr (x m), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (s := s)
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (x m)).support) (Finset.mem_univ m))
        (fun i a => a • b i)
        (fun _ _ => zero_smul _ _)]
    rfl
  have z (j) : ∑ m, φ (b.repr (x m) j) * w m = 0 := h _ fun i p => by
    have := congrArg (fun u => b.repr u j) (a i p)
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm (x m), show φ (R m i) * x m = R m i • x m from rfl, map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun m _ => by rw [e m, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_zero (b j), ← z j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end

theorem computable_degree_bound_for_cone_to_algebraic_v2 :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = complex_exponential_factor (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : pair_of_fin_functions (Fin g) r → k,
      quadradic_density_property (y · ≠ 0) →
      vanishing_implies_product_vanishing ζ (D (g + r)) ⊤ y → matrix_periodicity_condition e y :=
        Cone.computable_degree_bound_for_cone_to_algebraic

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

end
