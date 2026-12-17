import Proofs.periodic_lattice_invariance
import Proofs.nonvanishing_homogeneous_eval
import Proofs.proper_smooth_model
import Proofs.matrix_quadratic_forms_approx

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.abelian_data

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : abelian_data g k C Γ)

private theorem scaled_kernel_condition {F : phase_space_pair (Fin g) → ℂ} (h : X.is_theta_function F) :
    is_modular_form_condition X.Ω (X.map.comp (lattice_to_module_hom g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, almost_everywhere_main_result⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, complex_map_smul, bilinear_form_smul_gaussian_sum_identities,
      smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (almost_everywhere_main_result _ hl) (16 • a), gauss_kernel_twist, gauss_kernel_twist, smul_add,
    pairing_smul_left_matrix_quadratic_forms, pairing_smul_right_matrix_quadratic_forms_2]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure quotient_structure_theta_galois_modular_3 (Y : abelian_scheme_data g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (cast_rat_to_real_pair a) = 0
  action_equiv_iff : ∀ σ (a a' : rational_pair_type (Fin g)), Y.action σ a = a' ↔
    X.action σ (X.map (cast_rat_to_real_pair a)) = X.map (cast_rat_to_real_pair a')

theorem integral_element_has_preimage {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, cast_rat_to_real_pair a = x :=
  divisibility_lift_differentiable_lattice_structure n₀ (lattice_membership_characterization_differentiable_lattice_structure.2 (X.integral _ h))

theorem quotient_exists_theta_galois_modular_3 : ∃ Y, X.quotient_structure_theta_galois_modular_3 Y := by
  let π := X.map.comp (lattice_to_module_hom g)
  have up (l) (hl : l ∈ integer_lattice_subgroup (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := lattice_membership_via_embedding.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) :
    ∃ n : ℕ, n ≠ 0 ∧ X.map (n • cast_rat_to_real_pair a) = 0 ∧ X.map (n • cast_rat_to_real_pair b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := lattice_scaling_exists a
    obtain ⟨n, n₀, hn⟩ := lattice_scaling_exists b
    have e {c} {m : ℕ} (h : m • c ∈ integer_lattice_subgroup (Fin g)) :
      X.map ((k * m) • cast_rat_to_real_pair c) = 0 := by
      rw [← up _ h, ← mul_smul, map_nsmul, map_nsmul]
      rfl
    exact ⟨k * m * n, by simp [X.ne_zero, m₀, n₀], kernel_divisibility_theta_galois_modular (e hm) (dvd_mul_right _ _),
      kernel_divisibility_theta_galois_modular (e hn) ⟨m, by ring⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {y} (h : n • y = 0) : ∃ a, y = π a := by
    obtain ⟨x, rfl⟩ := X.surjective y
    obtain ⟨a, rfl⟩ := X.integral_element_has_preimage n₀ ((map_nsmul _ _ _).trans h)
    exact ⟨a, rfl⟩
  have image (σ a) : ∃ a', X.action σ (π a) = π a' := (order a a).elim fun n h =>
    rat h.1 (by rw [← map_nsmul, ← map_zero (X.action σ), ← h.2.1, map_nsmul X.map]; rfl)
  obtain ⟨Φ, hΦ⟩ :=
    hensel_lift_transcendence.induced_quotient_representation ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action)
    (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : rational_pair_type (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have sieve_swap_invariance {σ n a a'} (h : row_op_closed_property (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • cast_rat_to_real_pair a)) = X.map ((n : ℝ)⁻¹ • cast_rat_to_real_pair a') := by
    simpa [π, lattice_to_module_hom, map_rational_smul_matrix_quadratic_forms] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.symmetric_implies, X.ne_zero, fun a h =>
    lattice_membership_via_embedding.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := sieve_swap_invariance h
    replace h' := sieve_swap_invariance h'
    rw [← smul_inv_smul_cancel_matrix_quadratic_forms_2 n₀ (cast_rat_to_real_pair a), ← mul_smul] at ha
    rw [← smul_inv_smul_cancel_matrix_quadratic_forms_2 n₀ (cast_rat_to_real_pair b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← embedding_preserves_pairing,
      ← embedding_preserves_pairing, ← smul_inv_smul_cancel_matrix_quadratic_forms_2 n₀ (cast_rat_to_real_pair a),
      ← smul_inv_smul_cancel_matrix_quadratic_forms_2 n₀ (cast_rat_to_real_pair b), ← smul_inv_smul_cancel_matrix_quadratic_forms_2 n₀ (cast_rat_to_real_pair a'),
        ← smul_inv_smul_cancel_matrix_quadratic_forms_2 n₀ (cast_rat_to_real_pair b')]
    generalize (_ : ℝ) • cast_rat_to_real_pair a = x, (_ : ℝ) • cast_rat_to_real_pair b = y,
      (_ : ℝ) • cast_rat_to_real_pair a' = x', (_ : ℝ) • cast_rat_to_real_pair b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) :
      X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := abelian_data.pairing_is_integer_on_ker (show X.map (U x - x') = 0 by
      rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((kernel_equiv_under_action (hU y hb).1 _).2 hb)
    obtain ⟨v, boolean_component_weight⟩ := abelian_data.pairing_is_integer_on_ker ((kernel_equiv_under_action h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, bilinear_add_left_gaussian_sum_identities] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, bilinear_add_right_gaussian_sum_identities, pairing_smul_left_matrix_quadratic_forms,
      pairing_smul_right_matrix_quadratic_forms_2] at e hu boolean_component_weight ⊢
    refine ((congrArg (fun t => σ.1 (complex_exponential_factor t)) (by
      push_cast; ring)).trans e).trans (periodic_mod_two (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu,
      ← boolean_component_weight]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.equivariant_form_exists σ 0
    refine ⟨16, by
      norm_num, _, fun z => ?_, _, X.scaled_kernel_condition (eisenstein_is_modular 0), X.scaled_kernel_condition hF, fun a =>
        ?_⟩
    · obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (X.symmetric_implies.even_degree_nonvanishing (m := 2) (by decide) (by decide) 0)
      have e : scale_lattice_point (0 : pair_of_fin_functions (Fin g) (16 * k)) = 0 := by
        ext <;> simp [scale_lattice_point]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • scale_lattice_point b)
      rw [smul_inv_smul_cancel_matrix_quadratic_forms_2 (by norm_num), torsion_theta_value, e, ite_eq_left (show lattice_pairing_integer_def _ _ from fun l _ =>
        ⟨0, by
        simp [symplectic_form_gaussian_sum_identities]⟩),
        translation_by_zero_is_identity] at this
      exact hb (by simp [gauss_sum_eval_scaled, gauss_kernel_twist, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, smul_inv_smul_cancel_matrix_quadratic_forms_2 N₀] using c N _ _ N₀ (by
      rwa [sq, mul_smul, smul_inv_smul_cancel_matrix_quadratic_forms_2 N₀]) (sieve_swap_invariance h)

noncomputable def loc_scale {t : ℕ} (t₀ : t ≠ 0) : abelian_data g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  symmetric_implies := X.symmetric_implies
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (smul_inv_smul_cancel_matrix_quadratic_forms_2 t₀ a)⟩
  integral a h :=
    X.integral a (by
      rw [← smul_inv_smul_cancel_matrix_quadratic_forms_2 t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (smul_inv_smul_cancel_matrix_quadratic_forms_2 t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← smul_inv_smul_cancel_matrix_quadratic_forms_2 t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U =>
      Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)),
        (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : abelian_scheme_data g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.quotient_structure_theta_galois_modular_3 Y)
include h

theorem quotient_structure_theta_galois_modular_3.scaled_kernel_equiv {F : phase_space_pair (Fin g) → ℂ} :
    is_modular_form_condition Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.loc_scale t₀).is_theta_function F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : gauss_kernel_twist ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      gauss_kernel_twist 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [gauss_kernel_twist, gauss_kernel_twist, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ,
      bilinear_smul_left, bilinear_smul_right]
    congr 2
    push_cast
    ring
  rw [is_modular_form_condition, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using analytic_condition_scaling (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (smul_inv_smul_cancel_matrix_quadratic_forms_2 t₀ _))).trans ((h.mem_iff l).1 hl)))
        _)⟩
  · have := analytic_condition_scaling k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a =>
      congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.integral_element_has_preimage one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : cast_rat_to_real_pair b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← smul_inv_smul_cancel_matrix_quadratic_forms_2 t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem quotient_structure_theta_galois_modular_3.span_implies_invariant {ι : Type} {ψ : ι → phase_space_pair (Fin g) → ℂ}
    (form : ∀ i, is_modular_form_condition Y.Ω Y.lattice ((16 * t) ^ 2) (ψ i))
    (y_bound_implies_integral : ∀ F, is_modular_form_condition Y.Ω Y.lattice ((16 * t) ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ))
    (fixed : ∀ σ i, equivariant_function_pair_matrix_quadratic_forms σ.1 (Y.action σ) (ψ i) (ψ i)) :
    (X.loc_scale t₀).theta_system fun i a => ψ i (((16 * t : ℕ) : ℝ)⁻¹ • a) := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (h.scaled_kernel_equiv t₀).1 (by simpa only [inv_smul_smul₀ s₀] using form i),
    fun σ i n a a' n₀ ha e => ?_, fun b => ?_⟩
  · have ha' := (kernel_equiv_under_action e _).2 ha
    obtain ⟨x, hx⟩ := X.integral_element_has_preimage (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha)
    obtain ⟨x', hx'⟩ := X.integral_element_has_preimage (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha')
    have value {a : phase_space_pair (Fin g)} {x} (hx : cast_rat_to_real_pair x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = cast_rat_to_real_pair (n • x) := by
      rw [map_natural_smul, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, map_natural_smul, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : row_op_closed_property (Y.action σ) n (n • x) (n • x') := by
      rw [row_op_closed_property, smul_comm, smul_comm _ n, smul_inv_smul_cancel_matrix_quadratic_forms_3 n₀, smul_inv_smul_cancel_matrix_quadratic_forms_3 n₀, h.action_equiv_iff, hx,
        hx']
      exact e
    obtain ⟨y, hy⟩ := Y.exists_equiv_data σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.subgroup_membership_from_norm (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.lattice_pairing_is_integer hl (move.relation_preserves_lattice_multiples n₀ mem)
    beta_reduce
    rw [value hx, value hx', abelian_scheme_data.equivariant_eval_at_lattice_point_simplified (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (cast_rat_to_real_pair (n • x')), gauss_kernel_twist, map_additive_matrix_quadratic_forms,
        bilinear_form_compatibility_matrix_quadratic_forms, bilinear_form_nsmul_left, ← pairing_smul_right_matrix_quadratic_forms_3, hz,
      periodic_mod_two (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), complex_exp_zero, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (y_bound_implies_integral _ ((h.scaled_kernel_equiv t₀).2 (eisenstein_is_modular b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.loc_scale t₀).torsion_theta_value b) ▸ this

end matrix_quadratic_forms.abelian_data

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open CategoryTheory AlgebraicGeometry Matrix

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g k : ℕ}
    {ι : Type} {F : abelian_var_structure A e g}
  {X : abelian_data g k (points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))) (fixing_subgroup_galois_scheme_definitions (e '' K))}

theorem abelian_var_structure.is_abelelian_condition.action_trivial_on_torsion_matrix_quadratic_forms (cover : F.is_abelelian_condition X) {σ : fixing_subgroup_galois_scheme_definitions (e '' K)}
    {s : intermediate_field_degree_as_set_function K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : admissible_prime_spectrum A, n • P = 0 →
      s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, points_over_algebra.points_map_galois_scheme_definitions A e rfl P = y :=
    torsion_element_lifts_etale_derivations_galois_spectrum (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A)
      (conclusion_from_main_torsion_cardinality torsion_surjective_and_cardinality) rfl n₀ hy
  refine points_over_algebra.ext ?_
  conv_rhs => rw [← h P (base_change_map_injective (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) e rfl
    ((map_nsmul (points_over_algebra.points_map_galois_scheme_definitions A e rfl) n P).trans
      (hy.trans (map_zero (points_over_algebra.points_map_galois_scheme_definitions A e rfl)).symm)))]
  rw [cover.2]
  change spec_map_of_ring_hom_galois_scheme_definitions (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_galois_scheme_definitions e ≫ P.to_left_component = spec_map_of_ring_hom_galois_scheme_definitions e ≫ spec_map_of_ring_hom_galois_scheme_definitions
    (s.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) ≫ P.to_left_component
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (spec_map_of_ring_hom_galois_scheme_definitions · ≫ P.to_left_component) (RingHom.ext hs)

theorem abelian_var_structure.is_abelelian_condition.main_existence_with_galois_condition [Fintype ι] (cover : F.is_abelelian_condition X) {ψ : ι →
    phase_space_pair (Fin g) → ℂ}
    (s : X.theta_system ψ) :
      ∃ (B : proper_integral_group_obj K) (c : chart_data_matrix_quadratic_forms B.X ι) (u : phase_space_pair (Fin g) →+ points_over_algebra B
      (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))),
      isomorphic_modules_with_compatible_map A B ∧ Function.Surjective u ∧ ∀ a,
        c.lifts_to_affine (u a).to_left_component (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.existence_of_independence_data
  have instance_construction_discriminant_height_main (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ :=
      fixed_subfield_power_frobenius 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.symmetry_of_relation_under_sigma
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).equivariant_relation_on_torsion n₀ (fun y =>
        cover.action_trivial_on_torsion_matrix_quadratic_forms (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) instance_construction_discriminant_height_main
  obtain ⟨B, c, u, hu⟩ := tor.main_existence_with_galois_condition K fun σ hσ =>
    h.existence_of_witness_matrix_quadratic_forms s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : topological_krull_dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_equals_index_count tor).trans (by simp)
  obtain ⟨F'⟩ := ((main_conjecture_statement_matrix_quadratic_forms_7 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.continuous_equiv_from_sections tor (w := F'.exp) ⟨F'.schematization_data.1, F'.schematization_data.2, F'.schematization_data.3, F'.schematization_data.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (shifted_momentum X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.choose_integral_root, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom,
      abelian_variety_isomorphism_criterion.isogeny_from_kernel_and_action F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := extend_ring_aut_to_complex e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.galois_action_proportionality (g := γ) hσ (hQ'.trans ha') _).2 (h.preserved_under_relation s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (points_over_algebra.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change spec_map_of_ring_hom_galois_scheme_definitions (σ : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_galois_scheme_definitions e ≫ Q.to_left_component = spec_map_of_ring_hom_galois_scheme_definitions e ≫ spec_map_of_ring_hom_galois_scheme_definitions
      (γ.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) ≫ Q.to_left_component
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (spec_map_of_ring_hom_galois_scheme_definitions · ≫ Q.to_left_component) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).chart_data_scalar_equiv.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem modular_form_spanning_theorem : modular_form_spanning_result := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := number_field_approximation_existence_matrix_quadratic_forms A e
  obtain ⟨Y, law⟩ := X.quotient_exists_theta_galois_modular_3
  have fix {σ : fixing_subgroup_galois_scheme_definitions (e '' K)} {s : intermediate_field_degree_as_set_function K} (hs : ∀ z,
    σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : admissible_prime_spectrum A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) :
        Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.action_equiv_iff σ a a).2 (cover.action_trivial_on_torsion_matrix_quadratic_forms hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← map_natural_smul, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ =>
    (finite_set_stabilizer (torsion_kernel_finite torsion_surjective_and_cardinality
      (hensel_lift_transcendence.extract_abelian_variety_from_morphism A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := automorphism_descends_to_subfield e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : intermediate_field_degree_as_set_function K :=
      ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow
        (Int.natCast_dvd_natCast.1
        ((height_one_prime_structure.divisibility_iff_associated ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form y_bound_implies_integral fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, surjective_cover, co⟩ :=
    abelian_var_structure.is_abelelian_condition.main_existence_with_galois_condition (F := F) (X := X.loc_scale t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [bilinear_form_smul_gaussian_sum_identities, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.span_implies_invariant t₀ form y_bound_implies_integral fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, surjective_cover.comp fun a => ⟨_, smul_inv_smul_cancel_matrix_quadratic_forms_2 t₀ a⟩,
    fun a => ?_⟩
  change c.lifts_to_affine (u (t • a)).to_left_component _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), smul_inv_smul_cancel_matrix_quadratic_forms_2 s₀] using co (t • a)

end matrix_quadratic_forms

end
