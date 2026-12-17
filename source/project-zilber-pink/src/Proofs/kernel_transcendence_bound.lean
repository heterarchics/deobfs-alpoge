import Proofs.boundedness_propagation
import Proofs.integrality_evaluation

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.C.jacobson_ring_boundedness
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds fast_growing_bounds_algebraic.K.P
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data algebraic_closure_Q_in_C)
open matrix_degree_bounded (CoefficientData le_pow_base_bound)
open M (variable_radius_two galois_analytic_division_framework closure_under_transitivity multiplicative_submultiplicative field_data h_prime_avoidance_finite_basis main_conclusion_algebraic_characterization)
variable {F : ℕ → ℕ} (g : fast_growing_structure F) (r1 : closure_under_transitivity F) {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {R n : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
include g in
theorem a_prime_bound (k : ℕ) (l : k ≤ 9 := by omega) (x : ℕ) : A k x ≤ F x := infl_bound_via_A g (n := 1) l x
theorem membership_transfer_jacobson_ring_boundedness (h : field_data ξ) {a : local_chart_structure_nonvanishing_interpolation m n} (e : ∃ x, a.monotone_predicate_le x) : a.monotone_predicate_le ξ := fun z => e.elim fun x u => u (by
  rw [h (z.trans (map_zero _).symm), map_zero])
variable (ms : M.bounded_integral_matrix m R) (p : height_growth_structure ξ ε) {a : local_chart_structure_nonvanishing_interpolation m n}
include r1 p
theorem evaluation_step_induction (i : a.monotone_predicate_le ξ) {f : T.F} {Φ : T.R} {e k : ℕ} (l : e ≤ F R) (q : T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ)
    (l' : 20 ≤ k := by omega) : (triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 k) (variable_radius_two m ξ) (T.ev ξ Φ) → triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 (k + 1)) (variable_radius_two m ξ) (ε f)) ∧
      (triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 k) (variable_radius_two m ξ) (ε f) → triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 (k + 1)) (variable_radius_two m ξ) (T.ev ξ Φ)) := by
  have : sc_reaches_class (sc_from_growth g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : sc_reaches_class (sc_from_growth g ms.1.1) e 1 := ⟨l⟩
  have u : ∀ {x}, multiplicative_submultiplicative m R x → triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 k) (variable_radius_two m ξ) (T.ev ξ x) := fun h =>
    boundedness_monotone_in_index (i := 1) (boundedness_monotone_in_radius (integral_element_complex_valuation ms.1 h ξ) (a_prime_bound g 1 (by omega) R))
  have : sc_reaches_class (sc_from_growth g ms.1.1) (to_lex_ordering ℂ (m.κ → ℂ)) 1 := ⟨count_in_set _ _ _⟩
  have o := matrix_compatibility_under_map p q
  have i' : T.ev ξ (m.z (a.I 0) * m.J a.I) ≠ 0 := i
  rw [map_mul] at o i'
  exact dvd_map (s := sc_from_growth g ms.1.1) r1 o i' (u (integer_matrix_trace_identity ms.1 (a.I 0))) (u (ms.2 a.I)) l'
theorem matrix_entry_vanishing_conditions (kl : morphism_scalar_multiple) (gamma_existence_2 : property_preservation F) {D : data_bundle_almost_complex_lattice_automorphic} {K : galois_descent_framework.matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {ψ : T.F →+* μ.M} {c : evaluation_subspace.derivation_basis_structure μ n} (i : a.monotone_predicate_le ξ) {N : ℕ} (l : N ≤ R)
    (γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = inner_product_of_Z_up c w b w' b' ∧ triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 30) (variable_radius_two m ξ) (ε f))
    {L : Subring T.F} {P : subspace_data_structure L N n} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ok : P.base_change_data) (hs : a.compatibility_condition_extension_data_boundedness P)
    (re : Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i))) (bs : ∀ i, (w i).length ≤ 2 ∧ P.cons_vector (w i) (b i) = Pi.single i 1) :
    (∀ u e i, u.length ≤ 3 → triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 32) (variable_radius_two m ξ) (ε (P.cons_vector u e i))) ∧
      (∀ i j k, triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 32) (variable_radius_two m ξ) (ε (P.Γ i j k))) ∧ ∀ j i k, triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 37) (variable_radius_two m ξ) (ε (P.c j i k)) := by
  have : sc_reaches_class (sc_from_growth g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : sc_reaches_class (sc_from_growth g ms.1.1) (to_lex_ordering ℂ (m.κ → ℂ)) 1 := ⟨count_in_set _ _ _⟩
  have : sc_reaches_class (sc_from_growth g ms.1.1) N 0 := ⟨l⟩
  have : sc_reaches_class (sc_from_growth g ms.1.1) n 0 := ⟨a.hn.trans_le ms.1.2.2.2.1⟩
  have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_growth g ms.1.1
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := kl D K μ n c N L P _ _ re
  have m_divisible_by_three := fun i => (bs i).1.trans (Nat.le_succ 2)
  choose γ h1 h2 using fun u e (h : List.length u ≤ 3) j => γ u e (w j) (b j) h (m_divisible_by_three j)
  have y : (of fun i j => γ (w i) (b i) (m_divisible_by_three i) j) * (of fun i j => ((P.c i * P.c j).trace : T.F)) = 1 :=
    Matrix.map_injective ψ.injective (by
      show Matrix.map _ ψ = Matrix.map _ ψ
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero ψ) (map_one ψ), ← matrix_right_inverse]
      exact congrArg (· * _) (Matrix.ext fun i j => (h1 _ _ _ _).trans (iterated_sum_expansion c w w b b i j).symm))
  have y' := congrArg (Matrix.map · ε) y
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero ε) (map_one ε)] at y'
  have hj : ∀ u e i, u.length ≤ 3 → triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 32) (variable_radius_two m ξ) (ε (P.cons_vector u e i)) := fun u e i h =>
    unique_solution_bound (s := sc_from_growth g ms.1.1) r1 (a_prime_bound g 2) (r := fun i => ε (P.cons_vector u e i)) (v := fun j => ε (γ u e h j)) (funext fun j => by
      have : ∑ i, (P.cons_vector u e i : T.F) * γ (w i) (b i) (m_divisible_by_three i) j = γ u e h j := ψ.injective (by
        rw [h1, inner_product_of_Z_up, ← ring_hom_row_dot_product_identity re, ← dotProduct_mulVec]
        simp only [map_sum, map_mul, h1]
        rfl)
      rw [← this]
      simp only [map_sum, map_mul]
      rfl) y' (fun i j => h2 _ _ _ _) (fun j => h2 _ _ _ _) i
  refine ⟨hj, commutator_span (s := sc_from_growth g ms.1.1) r1 ok (ε.comp L.subtype) bs (fun k j x h => ?_) hj fun b j k =>
    (ψ.injective.comp Subtype.val_injective) (matrix_left_inverse b j k)⟩
  rw [Sc.bounded_succ_instance, RingHom.comp_apply, Subring.subtype_apply, (hs j).2]
  exact gamma_existence_2 T m _ (monotone_in_ring_extension ms.1 ((sc_from_growth g ms.1.1).up (i := 0))) ξ ε p n a j x i h
omit p
include g
theorem kernel_subfield_transcendence_bound (fr : realization_and_frame_condition) (gb : existence_of_special_p) (kl : morphism_scalar_multiple) (no : h_prime_avoidance_finite_basis F) (en : main_conclusion_algebraic_characterization F) (gamma_existence_2 : property_preservation F) (conditional_select : trivial_set_property F) (delta_x_expansion_sum : short_word_property_target F) : matrix_coefficient_property_target (iterate_99 F) :=
    fun T D o C m is R s E₀ K μ ψ a c submatrix_2 alternating_form span_of_algebra_map_image ex hc hr l H ν 𝒬 sh w b hw Q hQ e => by
  have ms := submatrix_2.2.1
  obtain ⟨f, ⟨e', he, Φ, fx, -, dg, q⟩, hf⟩ := conditional_select.2 T D o C m is R s E₀ K μ ψ a c submatrix_2 alternating_form span_of_algebra_map_image ex hc hr l H ν 𝒬 sh w b hw Q hQ e
  refine ⟨f, ⟨e', he.trans ((sc_from_growth g ms.1.1).up (i := 1) (j := 99)), Φ, fx, ?_, dg, q⟩, hf⟩
  obtain ⟨ξ, combined_gauge_map⟩ := (no T m R ms.1).2.1
  obtain ⟨ε, p⟩ := beta_characterization_via_ring_hom combined_gauge_map
  have i := membership_transfer_jacobson_ring_boundedness combined_gauge_map ex
  have r := hr ξ i
  have up := fun k => monotone_in_ring_extension ms.1 ((sc_from_growth g ms.1.1).up (i := 0) (j := k))
  have γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = inner_product_of_Z_up c w b w' b' ∧ triangular_group_structure ℂ ((sc_from_growth g ms.1.1).tower_10_pow_100 30) (variable_radius_two m ξ) (ε f) :=
    fun w b w' b' h h' => by
      obtain ⟨f, h, e, he, Φ, -, sp, -, q⟩ := delta_x_expansion_sum T D o C m is R s E₀ K μ ψ a c submatrix_2 alternating_form span_of_algebra_map_image ex hc hr w b w' b' h h'
      exact ⟨f, h, (evaluation_step_induction g r1 ms p i he q).1 (boundedness_monotone_in_index (i := 2) (boundedness_monotone_in_radius (integral_element_complex_valuation (up 1) sp ξ) (a_prime_bound g 1 (by omega) _)))⟩
  obtain ⟨P, w₀, b₀, ok, hs, re, -, bs⟩ := gb T D o m K μ ψ _ a c ξ (val_subring T m.Γ ξ) span_of_algebra_map_image hc hr i (fun _ => Iff.rfl) s E₀ alternating_form
  have cs := (matrix_entry_vanishing_conditions g r1 ms p kl gamma_existence_2 i sh.sz.1.1 γ ok hs re fun i => ⟨(bs i).1, (bs i).2.1⟩).2.2
  have smul_linear_map := fun f => (span_of_algebra_map_image.val ξ f _).1 (p.2 f)
  obtain ⟨-, ⟨g₀, k, mk, gi, rho_commutes_with_smul⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh.toapprox_condition_A alternating_form K μ c _ P _ _ _ (ε.comp (Subring.subtype _)) ok re r fun f => smul_linear_map f
  obtain ⟨⟨c₀, inv_apply_2⟩, ⟨𝒟, inv_gamma_mul_eq_one⟩, -⟩ := sh.inv
  replace inv_apply_2 := fun g => (inv_apply_2 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c₀.factorial_ne_zero)⟩ g).1
  have ev : ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), matrix_entrywise_approximation μ (o.pr ξ) (of fun i => c.row (w i) (b i))
    ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ))) := fun w b i j => ⟨row_entries_in_ideal r _ _ _, rfl⟩
  have eval_poly_mv_at : matrix_entrywise_approximation μ (o.pr ξ) (transpose_relation D.L μ.M)⁻¹ (transpose_relation D.L ℂ)⁻¹ := by
    rw [show transpose_relation D.L μ.M = (transpose_relation D.L ℂ).map (algebraMap ℂ μ.M) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℂ μ.M) _).symm, inv_map_ring_hom]
    exact .const r.1 _
  have etale_and_subring : matrix_entrywise_approximation μ (o.pr ξ) (of fun i => c.row (w i) (b i))ᵀ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ)))ᵀ := fun i j => ev w b j i
  have e1 := coefficient_evaluation_compatibility r.1 (((matrix_entrywise_approximation.const r.1 E₀).mul r.1 eval_poly_mv_at).mul r.1 etale_and_subring) Q e
  have e2 := ((ev w₀ b₀).mul r.1 eval_poly_mv_at).mul r.1 etale_and_subring
  rw [← hf, (smul_linear_map f).2, ← eval_matrix_map_simplify, ← ((inv_apply_2 k).1 mk).2 Q hQ, ← block_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← rho_commutes_with_smul, Matrix.mul_assoc g₀,
    Matrix.mul_assoc g₀] at e1
  have : sc_reaches_class (sc_from_growth g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : sc_reaches_class (sc_from_growth g ms.1.1) (to_lex_ordering ℂ (m.κ → ℂ)) 1 := ⟨count_in_set _ _ _⟩
  have : sc_reaches_class (sc_from_growth g ms.1.1) s.N 0 := ⟨sh.sz.1.1⟩
  have : bounded_by_s_class (sc_from_growth g ms.1.1) s.L 0 := ⟨sh.sz.1⟩
  have : sc_reaches_class (sc_from_growth g ms.1.1) e' 1 := ⟨he⟩
  have : sc_reaches_class (sc_from_growth g ms.1.1) T.k 0 := ⟨ms.1.2.2.2.2.1⟩
  have : sc_reaches_class (sc_from_growth g ms.1.1) T.n 0 := ⟨ms.1.2.2.2.1⟩
  have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_growth g ms.1.1
  have z := val (s := sc_from_growth g ms.1.1) (a := variable_radius_two m ξ) r1 (a_prime_bound g 2) (sh.sz.2.2.2.2 Q hQ) (iterate_R_ge_two ms.1.1) 𝒟 (fun h u => by
    obtain ⟨δ, d, k, mk, t⟩ := inv_gamma_mul_eq_one h (sh.constant_direction_field.1 ▸ u)
    exact ⟨δ, d, k, ((inv_apply_2 k).1 mk).2 Q hQ, t⟩) gi.1 gi.2.1 (fun j i k => boundedness_monotone_in_index (cs j i k)) (fun i j => by
      obtain ⟨f, h, t⟩ := γ (w₀ i) (b₀ i) (w j) (b j) ((bs i).1.trans (Nat.le_succ 2)) ((hw j).trans (Nat.le_succ 2))
      exact (((smul_linear_map f).2.symm.trans (congrArg _ (h.trans (iterated_sum_expansion c w₀ w b₀ b i j).symm))).trans (e2 i j).2) ▸ boundedness_monotone_in_index t) e
  rw [← e1] at z
  have integer_matrix_one := (en T m _ (up 63) Φ).1 ξ combined_gauge_map ((evaluation_step_induction g r1 ms p i he q).2 z)
  have total_scale := ((en T m _ (up 64) Φ).2 (by rw [Sc.bounded_succ_instance]; exact integer_matrix_one)).2.2.1 _ (count_in_set _ _ _) dg fx
  exact preserves_property_up total_scale (((sc_from_growth g ms.1.1).bounded_succ_instance 64).ge.trans ((sc_from_growth g ms.1.1).up (j := 99)))
end fast_growing_bounds_algebraic.C.jacobson_ring_boundedness
