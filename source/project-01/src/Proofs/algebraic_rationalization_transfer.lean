import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.p_adic_field_theta
import Proofs.lattice_quotient_interpolation
import Proofs.theta_series_summability

namespace matrix_quadratic_forms_2.height_approximation_main

namespace abelian_main_congruence_statement

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.K lattice_reindexing_linear_maps.K.triple_absorption Matrix Polynomial

theorem algebraic_element_in_image_algebraic_transfer_and_rationalization (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ z, e z = x := by
  have q₀ : minpoly ℚ x ≠ 0 := minpoly.ne_zero h.isIntegral
  set P := (minpoly ℚ x).map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)
  have sp : P.Splits := IsAlgClosed.splits P
  have he : e.comp (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
  have ne : P.map e ≠ 0 := by
    rw [Polynomial.map_map, he]
    exact Polynomial.map_ne_zero q₀
  have hx : x ∈ (P.map e).roots := by
    rw [mem_roots ne, Polynomial.map_map, he, IsRoot, eval_map, ← aeval_def, minpoly.aeval]
  rw [sp.roots_map_of_ne_zero ne, Multiset.mem_map] at hx
  obtain ⟨z, -, hz⟩ := hx
  exact ⟨z, hz⟩

theorem even_integer_representation {g : ℕ} (a : pair_of_rational_vectors (Fin g)) : ∃ (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)), M ≠ 0 ∧ 2 ∣ M ∧
    replace_form a = matrix_quadratic_forms_2.main_result_degree_four M l := by
  obtain ⟨m, m₀, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
  obtain ⟨z, hz⟩ := antisymmetric_bilinear_lattice.membership_via_pair_embedding.1 hm
  refine ⟨2 * m, 2 • z, by positivity, dvd_mul_right 2 m, ?_⟩
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  have h1 (i) : (m : ℚ) * a.1 i = z.1 i := by simpa [antisymmetric_bilinear_lattice.pair_to_vector_embedding] using congrFun (congrArg Prod.fst hz) i
  have h2 (i) : (m : ℚ) * a.2 i = z.2 i := by simpa [antisymmetric_bilinear_lattice.pair_to_vector_embedding] using congrFun (congrArg Prod.snd hz) i
  ext i
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h1 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [replace_form, matrix_quadratic_forms_2.main_result_degree_four, lattice_span, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h2 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [replace_form, matrix_quadratic_forms_2.main_result_degree_four, lattice_span, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp

theorem matrix_rationalization {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {κ : ℂ} (infinite_place_coefficient_data : κ ≠ 0)
    (alg : ∀ b, IsAlgebraic ℚ (evaluate_quadratic_form 8 Ω b / κ)) : ∃ (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (θ : pair_of_rational_vectors (Fin g) → algebraic_closure_Q_galois_stabilizer_arithmetic), noetherian_condition e Ω κ E θ := by
  choose E hE using fun t : ℚ => algebraic_element_in_image_algebraic_transfer_and_rationalization e (approximation_hypotheses_valuation_definitions.ex_rational_is_algebraic t)
  have (a : pair_of_rational_vectors (Fin g)) : ∃ z, e z = relation_data_fast_growing_bounds_algebraic Ω (replace_form a) / κ := by
    refine algebraic_element_in_image_algebraic_transfer_and_rationalization e ?_
    obtain ⟨M, l, M₀, two, hl⟩ := even_integer_representation a
    have := algebraicity_of_normalized_lattice_values (N := 1) h infinite_place_coefficient_data alg M₀ two (one_dvd M) l 0
    have e0 : scaled_y0 (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 1) = 0 := by ext <;> simp [scaled_y0]
    rw [theta_lattice_translation_identity h.1, sqrt_eight_lambda_eta, e0, add_zero, ← hl] at this
    simpa [sym, ring_automorphism_lifting.K.ex] using this
  choose θ hθ using this
  exact ⟨E, θ, ⟨h, hE, fun a => by rw [hθ, mul_div_cancel₀ _ infinite_place_coefficient_data]⟩⟩

section Reduction

variable {g : ℕ} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ} {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors (Fin g) → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {p : ℕ} [Fact p.Prime] {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p}

theorem field_transfer_with_galois (ex_mem_degree_sum : noetherian_condition e Ω c E θ) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_eight_divides_r : 8 ∣ r)
    (u : full_data_transcendence_bounded_freeness ε fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r => θ (project_to_tail b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : pair_of_rational_vectors (Fin g) → F), quadratic_fourier_condition E' θ' ∧ theta_non_degenerate 2 θ' ∧
      condition_P E' ∧ ∀ (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) (w : algebraic_closure_Q_galois_stabilizer_arithmetic) (a a' : pair_of_rational_vectors (Fin g)), p_adic_power_condition ε 1 γ →
        (∀ b, γ (theta_term_vanishing_ideal_cone_geometry 4 E θ a b) = w * theta_term_vanishing_ideal_cone_geometry 4 E θ a' b) → ∃ c, ∀ b, theta_term_vanishing_ideal_cone_geometry 4 E' θ' a b = c * theta_term_vanishing_ideal_cone_geometry 4 E' θ' a' b := by
  have h := period_lattice_transport ex_mem_degree_sum
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := integral_lattice_valuation.var_selector ε
  obtain ⟨m, ϑ, m0, hθ, conditional_select⟩ := existence_of_lattice_factorization hR hρ t h h_eight_divides_r r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (epsilon_rational_value_norm_one h s).le⟩
  have k := ring_hom_preserves_structure ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := two_ne_zero_in_F_algebraic_lattice_fourier_analysis (F := F) t
  have s := k.card_product_bound_T t' h_eight_divides_r r₀ conditional_select
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : quadratic_fourier_condition (fun s => ε (E s)) fun a => ε (ϑ a) := ring_hom_preserves_structure (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4, ε (ϑ (a + project_to_tail b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (ex_mem_degree_sum.sg.vector_x_one_ne_zero (m := 4) (by decide) four_ne_zero (replace_form ((4 : ℚ)⁻¹ • a)))
    rw [torsion_character_quotient_representation.kernel_evaluation_formula_torsion_character_quotient_representation ex_mem_degree_sum, theta_term_vanishing_ideal_cone_geometry, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := nonvanishing_shift_implies_property k t' s fun a => by
    obtain ⟨b, o⟩ := norm_one_value_existence k' two (epsilon_rational_value_norm_one h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun n hn => ?_, fun γ y a a' f hy => ?_⟩
  · have n0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    have : NeZero (n : F) := ⟨hn⟩
    have p1 : IsPrimitiveRoot (w (2 / n)) n := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp n n0 using 1
      change e (E _) = _
      rw [ex_mem_degree_sum.ex, ring_automorphism_lifting.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero n0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : pair_of_rational_vectors (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4 → R,
      (∀ a b, theta_term_vanishing_ideal_cone_geometry 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, theta_term_vanishing_ideal_cone_geometry 4 E θ a b = m * x a b :=
    ⟨fun a b => w (cross_term_matrix (project_to_tail b) (4 • a)) * ϑ (4 • a + project_to_tail b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [theta_term_vanishing_ideal_cone_geometry, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  let τ : stabilizer_of_intermediate_field (⊥ : field_structure_def) := ⟨γ, fun z hz => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hz
    exact RingHom.congr_fun (RingHom.ext_rat ((γ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).comp (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)) (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)) q⟩
  simp only [v]
  refine (rho_power_proportionality hR hρ one_ne_zero (τ := τ) f (κ := y * m / γ m) (fun b => ?_)
    (by simpa only [v] using nonvanishing_component_exists k s' a) (by simpa only [v] using nonvanishing_component_exists k s' a')).imp
    fun _ o b => (pow_one _).symm.trans (o.2 b)
  have := hy b
  rw [v', v', map_mul] at this
  change γ _ = _
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero γ).2 m0), mul_comm, this, mul_assoc]

end Reduction

end abelian_main_congruence_statement

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.K abelian_main_congruence_statement in
theorem abelian_main_congruence_holds : abelian_main_congruence_statement := by
  intro g p _ Ω e ι y σ γ a a' n κ h t hy hl hσ f hn hna hκ
  obtain ⟨c, c₀, hc⟩ := hy
  have hcb (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) : evaluate_quadratic_form 8 Ω b = c * e (y b) := congrFun hc b
  have alg (b) : IsAlgebraic ℚ (evaluate_quadratic_form 8 Ω b / c) := by
    rw [hcb, mul_div_cancel_left₀ _ c₀]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y b)).algHom e.toRatAlgHom
  obtain ⟨E, θ, ex_mem_degree_sum⟩ := abelian_main_congruence_statement.matrix_rationalization h e c₀ alg
  have multiplication_is_invariant := period_lattice_transport ex_mem_degree_sum
  have eval_inclusion (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) : replace_form (project_to_tail b) = scaled_y0 b := by
    ext i <;> simp [replace_form, project_to_tail, scaled_y0]
  have theta_scaled_eq (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) : θ (project_to_tail b) = y b := by
    refine e.injective (mul_left_cancel₀ c₀ ?_)
    rw [← ex_mem_degree_sum.coefficient_true_branch, eval_inclusion, ← hcb, evaluate_quadratic_form]
  have gt_implies_trivial_gt : full_data_transcendence_bounded_freeness ι fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 => θ (project_to_tail b) := fun b => by
    obtain ⟨b₄, o⟩ := Function.ne_iff.1
      (ex_mem_degree_sum.sg.vector_x_one_ne_zero (m := 4) (by decide) four_ne_zero (replace_form ((4 : ℚ)⁻¹ • project_to_tail b)))
    rw [torsion_character_quotient_representation.kernel_evaluation_formula_torsion_character_quotient_representation ex_mem_degree_sum, theta_term_vanishing_ideal_cone_geometry, show 4 • (4 : ℚ)⁻¹ • project_to_tail b = project_to_tail b by module] at o
    have o' : θ (project_to_tail b + project_to_tail b₄) ≠ 0 := fun z => o (by rw [z, mul_zero, map_zero, mul_zero]; rfl)
    obtain ⟨d, hd⟩ := integer_valued_sequences.exists_representative_decomposition (by norm_num : (8 : ℕ) ≠ 0) (c := project_to_tail b + project_to_tail b₄) (by
      rw [smul_add]
      refine add_mem (antisymmetric_bilinear_lattice.smul_representative_mem (by norm_num) b) ?_
      rw [show (8 : ℕ) = 2 * 4 from rfl, mul_smul]
      exact nsmul_mem (antisymmetric_bilinear_lattice.smul_representative_mem four_ne_zero b₄) 2)
    have hper := multiplication_is_invariant.left_mult_conjugation.affine_transform (project_to_tail d) _ hd
    rw [add_sub_cancel] at hper
    have d₀ : θ (project_to_tail d) ≠ 0 := fun z => o' (by rw [hper, z, mul_zero])
    refine ⟨d, ?_, d₀, fun b' => ?_⟩
    · have : 4 • (project_to_tail d - project_to_tail b) = 4 • project_to_tail b₄ - 4 • (project_to_tail b + project_to_tail b₄ - project_to_tail d) := by module
      rw [this]
      exact sub_mem (antisymmetric_bilinear_lattice.smul_representative_mem four_ne_zero b₄) (nsmul_mem hd 4)
    · show ‖ι (θ (project_to_tail b'))‖ ≤ ‖ι (θ (project_to_tail d))‖
      rw [theta_scaled_eq, theta_scaled_eq]
      by_cases z : y b' = 0
      · simp [z]
      · exact (hl b' d z (theta_scaled_eq d ▸ d₀)).le
  obtain ⟨F, _, _, E', θ', field_transfer_result, derivation_expansion, prim', red⟩ := abelian_main_congruence_statement.field_transfer_with_galois ex_mem_degree_sum t (r := 8) (by norm_num) dvd_rfl gt_implies_trivial_gt
  have torus_section (x : pair_of_rational_vectors (Fin g)) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4) : cone_eval_at_scaled_point 4 Ω b (replace_form x) = c * e (theta_term_vanishing_ideal_cone_geometry 4 E θ x b) := by
    rw [← torsion_character_quotient_representation.kernel_evaluation_formula_torsion_character_quotient_representation ex_mem_degree_sum]
    rw [cone_eval_at_scaled_point, theta_lattice_translation_identity h.1]
    rfl
  have key (b) : σ c * e (γ (theta_term_vanishing_ideal_cone_geometry 4 E θ a b)) = κ * c * e (theta_term_vanishing_ideal_cone_geometry 4 E θ a' b) := by
    have := congrFun hκ b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, torus_section] at this
    rw [map_mul, hσ] at this
    rw [this, mul_assoc]
  have h_sigma_ne_zero_2 : σ c ≠ 0 := (map_ne_zero σ).2 c₀
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, theta_term_vanishing_ideal_cone_geometry 4 E θ a' b₀ ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (ex_mem_degree_sum.sg.vector_x_one_ne_zero (m := 4) (by decide) four_ne_zero (replace_form a'))
    refine ⟨b, fun z => o ?_⟩
    rw [torsion_character_quotient_representation.kernel_evaluation_formula_torsion_character_quotient_representation ex_mem_degree_sum, z, map_zero, mul_zero, Pi.zero_apply]
  have e₀ : e (theta_term_vanishing_ideal_cone_geometry 4 E θ a' b₀) ≠ 0 := (map_ne_zero e).2 hb₀
  have hw (b) : γ (theta_term_vanishing_ideal_cone_geometry 4 E θ a b) = γ (theta_term_vanishing_ideal_cone_geometry 4 E θ a b₀) / theta_term_vanishing_ideal_cone_geometry 4 E θ a' b₀ * theta_term_vanishing_ideal_cone_geometry 4 E θ a' b := by
    refine e.injective ?_
    rw [map_mul, map_div₀, div_mul_eq_mul_div, eq_div_iff e₀]
    refine mul_left_cancel₀ h_sigma_ne_zero_2 ?_
    linear_combination e (theta_term_vanishing_ideal_cone_geometry 4 E θ a' b₀) * key b - e (theta_term_vanishing_ideal_cone_geometry 4 E θ a' b) * key b₀
  obtain ⟨c', hc'⟩ := red γ _ a a' f hw
  have z : (n : F) ≠ 0 := fun h0 => hn ((CharP.cast_eq_zero_iff F p n).1 h0)
  have o : n • ((a : pair_of_rational_vectors (Fin g) ⧸ growth_condition_transcendence_degree_bounds_6 (Fin g)) - a') = 0 := by
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hna
  exact QuotientAddGroup.eq_iff_sub_mem.1
    (triple_absorption.inj field_transfer_result (two_ne_zero_in_F_algebraic_lattice_fourier_analysis (F := F) t) derivation_expansion prim' z o (c := c') (funext fun b => hc' b))

end matrix_quadratic_forms_2.height_approximation_main
