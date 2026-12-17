import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.rational_lift_complex
import Proofs.lattice_theta_galois
import Proofs.resultant_ring_hom_transfer
import Proofs.galois_integer_approximation
import Proofs.lattice_torsion_decomposition
import Proofs.alg_closure_over_q
import Proofs.ring_hom_algebraic_surjection
import Proofs.complex_exp_nat_power

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r N : ℕ} {E : ℚ → k} {θ : pair_of_rational_vectors n → k}
  {U : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n}

theorem divisor_scaling_membership {a : pair_of_rational_vectors n} {m : ℕ} (d : m ∣ N) (h : m • a ∈ growth_condition_transcendence_degree_bounds_6 n) : N • a ∈ growth_condition_transcendence_degree_bounds_6 n := by
  obtain ⟨t, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem ring_aut_commutes_with_opaque_map (h : theta_function_axiomatization r E θ) (τ : RingAut k) (A : group_action_lifting.commutes_with_family E θ τ N U)
    (u : ∀ l ∈ growth_condition_transcendence_degree_bounds_6 n, ∃ l' ∈ growth_condition_transcendence_degree_bounds_6 n, U l = l + 32 • l') (d : 4 ∣ N) {a : pair_of_rational_vectors n} (ha : N • a ∈ growth_condition_transcendence_degree_bounds_6 n)
    (b : extended_index_type_sieve_bilinear_intersection_axioms n 4) : τ (theta_term_vanishing_ideal_cone_geometry 4 E θ a b) = theta_term_vanishing_ideal_cone_geometry 4 E θ (U a) b := by
  have m := antisymmetric_bilinear_lattice.smul_representative_mem four_ne_zero b
  have m₁ : N • (4 • a) ∈ growth_condition_transcendence_degree_bounds_6 n := by
    rw [smul_comm]
    exact nsmul_mem ha 4
  have m₂ := divisor_scaling_membership d m
  obtain ⟨l, hl, e⟩ := u _ m
  have e' : U (project_to_tail b) = project_to_tail b + 8 • l := nsmul_right_injective four_ne_zero (by
    simp only [← map_nsmul, e, smul_add, smul_smul, Nat.reduceMul])
  obtain ⟨s, t, hs, ht⟩ := integral_lattice_valuation.integral_pair_integer_invariant m hl
  rw [theta_term_vanishing_ideal_cone_geometry, theta_term_vanishing_ideal_cone_geometry, map_mul, (A.2 _ m₂).2 _ m₁, (A.2 _ (by rw [smul_add]; exact add_mem m₁ m₂)).1, map_add,
    e', ← add_assoc, map_nsmul, h.affine_transform _ _ (nsmul_mem hl 8), ← mul_assoc, ← h.add,
    ← mul_one (E (cross_term_matrix (project_to_tail b) (4 • U a))), ← antisymmetric_bilinear_lattice.e_two_mul_eq_one_of_mem h (32 * t + s), ← h.add]
  congr 2
  generalize U a = x, project_to_tail b = y at hs ⊢
  push_cast
  rw [← hs, ← ht]
  simp only [cross_term_matrix, ← Nat.cast_smul_eq_nsmul ℚ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm l.1 x.2, dotProduct_comm l.2 x.1]
  push_cast
  ring

theorem theta_power_equality_via_lift (h : theta_function_axiomatization r E θ) (z : N ≠ 0) {a : pair_of_rational_vectors n} (ha : N • a ∈ growth_condition_transcendence_degree_bounds_6 n) :
    ∃ b : extended_index_type_sieve_bilinear_intersection_axioms n N, θ a ^ (2 * N) = θ (project_to_tail b) ^ (2 * N) := by
  obtain ⟨b, hb⟩ := integer_valued_sequences.exists_representative_decomposition z ha
  obtain ⟨s, t, hs, ht⟩ := integral_lattice_valuation.integral_pair_integer_invariant (antisymmetric_bilinear_lattice.smul_representative_mem z b) hb
  refine ⟨b, ?_⟩
  have := antisymmetric_bilinear_lattice.e_product_to_sum_antisymmetric_bilinear_lattice h (Finset.range (2 * N)) fun _ => (a - project_to_tail b).1 ⬝ᵥ (a - project_to_tail b).2 + cross_term_matrix (project_to_tail b) (a - project_to_tail b)
  rw [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  conv_lhs => rw [← add_sub_cancel (project_to_tail b) a, h.affine_transform _ _ hb]
  rw [mul_pow, this]
  refine (congrArg (· * _) ((congrArg E ?_).trans (antisymmetric_bilinear_lattice.e_two_mul_eq_one_of_mem h (N * t + s)))).trans (one_mul _)
  push_cast
  rw [← hs, ← ht, antisymmetric_bilinear_lattice.bilinear_form_equals_definition (N • project_to_tail b), map_nsmul, LinearMap.smul_apply, ← antisymmetric_bilinear_lattice.bilinear_form_equals_definition, nsmul_eq_mul]
  ring

end

section
variable {g : ℕ} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {L : field_structure_def} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : pair_of_rational_vectors (Fin g) → algebraic_closure_Q_galois_stabilizer_arithmetic}

theorem kernel_eval_formula (h : noetherian_condition e Ω c E θ) (a : pair_of_rational_vectors (Fin g)) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4) :
    ring_automorphism_lifting.K.to_int_finsupp 4 Ω (replace_form a) b = c * e (theta_term_vanishing_ideal_cone_geometry 4 E θ a b) := by
  rw [← group_action_lifting.T.polarization_lattice_membership.evaluation_identity_theta_term, theta_term_vanishing_ideal_cone_geometry, theta_term_vanishing_ideal_cone_geometry, map_mul, h.ex, h.coefficient_true_branch, mul_left_comm]

theorem quotient_injectivity_from_scalar_proportionality (h : noetherian_condition e Ω c E θ) {a a' : pair_of_rational_vectors (Fin g)} {x : algebraic_closure_Q_galois_stabilizer_arithmetic}
    (p : theta_term_vanishing_ideal_cone_geometry 4 E θ a = x • theta_term_vanishing_ideal_cone_geometry 4 E θ a') : (a : pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g)) = a' := by
  obtain ⟨l, hl⟩ := group_action_lifting.T.polarization_lattice_membership.inj h.sg (a := replace_form a) (a' := replace_form a') (c := e x) (funext fun b => by
    rw [Pi.smul_apply, kernel_eval_formula h, kernel_eval_formula h, p, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      mul_left_comm])
  refine QuotientAddGroup.eq_iff_sub_mem.2 (integral_lattice_valuation.integral_iff_image_in_lattice.2 ⟨l, ?_⟩)
  rw [← sub_eq_iff_eq_add'.2 hl]
  ext <;> simp [replace_form]

theorem existence_of_phi_with_properties (h : noetherian_condition e Ω c E θ) (k : ∀ (τ : stabilizer_of_intermediate_field L) (N : ℕ), N ≠ 0 → ∃ U, group_action_lifting.commutes_with_family E θ τ.1 N U ∧
    ∀ l ∈ growth_condition_transcendence_degree_bounds_6 (Fin g), ∃ l' ∈ growth_condition_transcendence_degree_bounds_6 (Fin g), U l = l + 32 • l') :
    ∃ Φ : group_action_on_matroid L (Fin g), J.continuity_law_structure E θ Φ ∧ FiniteDimAlgebraicClosure E θ Φ := by
  have multiplication_is_invariant := period_lattice_transport h
  let P : stabilizer_of_intermediate_field L → pair_of_rational_vectors (Fin g) → pair_of_rational_vectors (Fin g) → Prop := fun τ a a' =>
    ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic, c ≠ 0 ∧ (fun b => τ.1 (theta_term_vanishing_ideal_cone_geometry 4 E θ a b)) = c • theta_term_vanishing_ideal_cone_geometry 4 E θ a'
  have one : ∀ τ a a' a'', P τ a a' → (P τ a a'' ↔ (a' : pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g)) = a'') := by
    rintro τ a a' a'' ⟨x, x0, p⟩
    refine ⟨fun ⟨y, _, q⟩ => quotient_injectivity_from_scalar_proportionality h (x := x⁻¹ * y) (by
      rw [mul_smul, ← q, p, inv_smul_smul₀ x0]), fun q => ?_⟩
    obtain ⟨y, residual_vector, q'⟩ := homogeneous_prime_annihilator.affine_transform multiplication_is_invariant multiplication_is_invariant (a := a') (a' := a') (b := a') (b' := a'')
      ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (by simp) (QuotientAddGroup.eq_iff_sub_mem.1 q.symm)
    exact ⟨x * y, mul_ne_zero x0 residual_vector, by rw [p, q', mul_smul]⟩
  have tag_of : ∀ (τ : stabilizer_of_intermediate_field L) (N : ℕ), N ≠ 0 → ∃ U, group_action_lifting.commutes_with_family E θ τ.1 N U ∧
      ∀ a, N • a ∈ growth_condition_transcendence_degree_bounds_6 _ → P τ a (U a) := fun τ N z => by
    obtain ⟨U, A, u⟩ := k τ (4 * N) (by omega)
    have up : ∀ {a : pair_of_rational_vectors (Fin g)}, N • a ∈ growth_condition_transcendence_degree_bounds_6 _ → (4 * N) • a ∈ growth_condition_transcendence_degree_bounds_6 _ := divisor_scaling_membership (dvd_mul_left N 4)
    exact ⟨U, ⟨A.1, fun a ha => ⟨(A.2 a (up ha)).1, fun b hb => (A.2 a (up ha)).2 b (up hb)⟩⟩,
      fun a ha => ⟨1, one_ne_zero, funext fun b => by
        rw [one_smul]
        exact ring_aut_commutes_with_opaque_map multiplication_is_invariant.left_mult_conjugation τ.1 A u (dvd_mul_right 4 N) (up ha) b⟩⟩
  choose f hf using fun (τ : stabilizer_of_intermediate_field L) (a : pair_of_rational_vectors (Fin g)) => show ∃ a', P τ a a' by
    obtain ⟨m, m0, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨U, -, u⟩ := tag_of τ m m0
    exact ⟨_, u a hm⟩
  have ex : ∀ τ : stabilizer_of_intermediate_field L, ∃ ψ : AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g)), ∀ a : pair_of_rational_vectors (Fin g),
      ψ a = f τ a := fun τ => by
    refine ⟨QuotientAddGroup.lift (growth_condition_transcendence_degree_bounds_6 _) (AddMonoidHom.mk' (fun a => (f τ a : pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g)))
      fun a b => ?_) fun l hl => ?_, fun a => rfl⟩
    · obtain ⟨m, m0, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
      obtain ⟨m', m1, hm'⟩ := integral_lattice_valuation.norm_le_one_clears_denominator b
      obtain ⟨U, -, u⟩ := tag_of τ (m * m') (mul_ne_zero m0 m1)
      have ha := divisor_scaling_membership (dvd_mul_right m m') hm
      have hb := divisor_scaling_membership (dvd_mul_left m' m) hm'
      rw [(one _ _ _ _ (hf τ a)).1 (u a ha), (one _ _ _ _ (hf τ b)).1 (u b hb),
        (one _ _ _ _ (hf τ _)).1 (u (a + b) (by rw [smul_add]; exact add_mem ha hb)), map_add]
      rfl
    · obtain ⟨U, A, u⟩ := tag_of τ 1 one_ne_zero
      exact ((one _ _ _ _ (hf τ l)).1 (u l (by rwa [one_smul]))).trans
        ((QuotientAddGroup.eq_zero_iff _).2 (A.1 l hl))
  choose ψ hψ using ex
  have key : ∀ τ (a b : pair_of_rational_vectors (Fin g)), ψ τ a = b ↔ P τ a b := fun τ a b => by
    rw [hψ, one _ _ _ _ (hf τ a)]
  let Φ : group_action_on_matroid L (Fin g) :=
    { toFun := ψ
      map_one' := AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact (key 1 a a).2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      map_mul' := fun g g' => AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ψ g' a)
        obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (ψ g b)
        obtain ⟨μ, mu_is_nonzero, p⟩ := (key g' a b).1 hb.symm
        obtain ⟨ν, weight_bound_mul, q⟩ := (key g b d).1 hd.symm
        refine ((key (g * g') a d).2 ⟨g.1 μ * ν, mul_ne_zero ((map_ne_zero g.1).2 mu_is_nonzero) weight_bound_mul,
          funext fun i => ?_⟩).trans (hd.trans (congrArg (ψ g) hb))
        change g.1 (g'.1 _) = _
        have p' := congrFun p i
        have q' := congrFun q i
        simp only [Pi.smul_apply, smul_eq_mul] at p' q' ⊢
        rw [p', map_mul, q', mul_assoc] }
  refine ⟨Φ, ⟨fun τ N z => (tag_of τ N z).imp fun U u => ⟨u.1, fun a ha => (key τ _ _).2 (u.2 a ha)⟩,
    fun N z => ?_⟩, fun τ a a' p => (key τ a a').1 p⟩
  classical
  refine ⟨Finset.univ.image fun p : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4 => theta_term_vanishing_ideal_cone_geometry 4 E θ (project_to_tail p.1) p.2,
    fun τ t y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨b, hb⟩ := integer_valued_sequences.exists_representative_decomposition z (c := a) ((QuotientAddGroup.eq_zero_iff _).1 hy)
  rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
  exact (key τ _ _).2 ⟨1, one_ne_zero, funext fun i => by
    rw [one_smul]
    exact t _ (Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, rfl⟩)⟩

end

theorem computable_R_main_existence : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (L : field_structure_def) [NumberField L] (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ)
    (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (R g) → algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ t, e (E t) = ex t) → E (1 / R g ^ 2) ∈ L → (∀ b, y b ∈ L) →
    symmetric_positive_definite_imaginary Ω → (∀ b, relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b)) = c * e (y b)) → ∃ (θ : pair_of_rational_vectors (Fin g) → algebraic_closure_Q_galois_stabilizer_arithmetic) (Φ : group_action_on_matroid L (Fin g)),
      galois_representation_structure_sigma_decomposition_and_lattice E θ Φ ∧ noetherian_condition e Ω c E θ ∧ FiniteDimAlgebraicClosure E θ Φ ∧ ∀ b, θ (project_to_tail b) = y b := by
  obtain ⟨R, nat_matrix_to_real, hR⟩ := ad_equiv_t_scalar_action
  refine ⟨R, nat_matrix_to_real, fun g => ⟨(hR g).1, (hR g).2.1, fun e E L _ Ω c y hE l₁ l₂ s hy => ?_⟩⟩
  obtain ⟨z, d, k⟩ := hR g
  have c0 : c ≠ 0 := fun c0 => s.vector_x_one_ne_zero (m := R g) (even_iff_two_dvd.2 ((by decide : 2 ∣ 8).trans d)) z
    (replace_form 0) (funext fun b => by
      rw [← group_action_lifting.T.polarization_lattice_membership.evaluation_identity_theta_term, theta_term_vanishing_ideal_cone_geometry, smul_zero, zero_add, hy, c0, zero_mul, mul_zero, Pi.zero_apply])
  have hy' : ∀ b, relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b)) / c = e (y b) := fun b => by rw [hy, mul_div_cancel_left₀ _ c0]
  have h₁ : e (E (1 / R g ^ 2)) = ex (1 / R g ^ 2) := by rw [hE]; simp
  have tt := linear_form_preservation s one_ne_zero
  choose θ hθ using fun a : pair_of_rational_vectors (Fin g) => show ∃ w, e w = relation_data_fast_growing_bounds_algebraic Ω (replace_form a) / c by
    obtain ⟨m, m0, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨w, hw⟩ : (relation_data_fast_growing_bounds_algebraic Ω (replace_form a) / c) ^ (2 * m) ∈ e.range := by
      refine finite_ring_aut_orbit_implies_in_range ((Set.finite_range
        fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) m => (relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b)) / c) ^ (2 * m)).subset ?_)
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨U, A, -⟩ := k Ω c σ s c0 (by rw [← h₁, hσ]) (fun b => by rw [hy', hσ]) m m0
      obtain ⟨b, hb⟩ := theta_power_equality_via_lift tt m0 (a := U a) (by rw [← map_nsmul]; exact A.1 _ hm)
      refine ⟨b, ?_⟩
      rw [map_pow, (A.2 a hm).1]
      simp only [div_pow, hb]
    refine ring_hom_surjects_onto_algebraic e (IsAlgebraic.of_pow (n := 2 * m) (by omega) ?_)
    rw [← hw]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic w).algHom e.toRatAlgHom
  have ex_mem_degree_sum : noetherian_condition e Ω c E θ := ⟨s, hE, fun a => by rw [hθ, mul_div_cancel₀ _ c0]⟩
  have eval_mv_poly_map : ∀ b, θ (project_to_tail b) = y b := fun b => e.injective (by rw [hθ, hy'])
  have : Countable algebraic_closure_Q_galois_stabilizer_arithmetic := Set.countable_univ_iff.1 ((Algebraic.countable ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).mono fun x _ =>
    (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)
  obtain ⟨Φ, lc, co⟩ := existence_of_phi_with_properties (L := L) ex_mem_degree_sum fun τ N theta_nonvanishing_bound => by
    obtain ⟨σ, hσ⟩ := ring_automorphism_lifting.K.embeddings_differ_by_ring_aut e (e.comp τ.1.toRingHom)
    replace hσ : ∀ x, σ (e x) = e (τ.1 x) := hσ
    obtain ⟨U, A, u⟩ := k Ω c σ s c0 (by rw [← h₁, hσ, τ.2 _ l₁])
      (fun b => by rw [hy', hσ, τ.2 _ (l₂ b)]) N theta_nonvanishing_bound
    exact ⟨U, ⟨A.1, fun a ha => ⟨e.injective (by rw [← hσ, hθ, hθ]; exact (A.2 a ha).1),
      fun b hb => e.injective (by rw [← hσ, hE, hE]; exact (A.2 a ha).2 b hb)⟩⟩, u⟩
  choose m hm using fun b => show ∃ m, ∀ (p : ℕ) [Fact p.Prime] (ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), m < p →
      y b ≠ 0 → ‖ε (y b)‖ = 1 by
    by_cases residual_vector : y b = 0
    · exact ⟨0, fun _ _ _ _ n => absurd residual_vector n⟩
    obtain ⟨m, hm⟩ := ideal_theory_valuation.padic_unit_norm_eventual_for_nonzero (M := L) (z := ⟨y b, l₂ b⟩) fun q => residual_vector (congrArg Subtype.val q)
    exact ⟨m, fun p _ ε l _ => hm p l (ε.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic))⟩
  refine ⟨θ, Φ, J.galois_representability_from_torsion_condition ex_mem_degree_sum c0 lc ⟨2 + ∑ b, m b, ?_⟩, ex_mem_degree_sum, co, eval_mv_poly_map⟩
  rintro τ ⟨p, _, ε, l, f⟩ j x hx
  have u : ∀ b, y b ≠ 0 → ‖ε (y b)‖ = 1 := fun b => hm b p ε (by
    have := Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) (Finset.mem_univ b)
    omega)
  refine phi_fixes_torsion_element (period_lattice_transport ex_mem_degree_sum) co (by omega) d z (fun b => ?_) f j x hx
  obtain ⟨b', q, n⟩ := (dynamical_system_structure.homogeneous_ideal_generation h₁ d z ⟨c, Ω, c0, s, hy⟩ 0).1 b
  refine ⟨b', q, ?_⟩
  simp only [eval_mv_poly_map]
  refine ⟨n, fun b'' => ?_⟩
  rw [u _ n]
  by_cases residual_vector : y b'' = 0
  · simp [residual_vector]
  · exact (u _ residual_vector).le

end lattice_reindexing_linear_maps.K

end
