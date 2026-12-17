import Proofs.bounded_matrix_irreducible_poly
import Proofs.valuation_integrality_conditions
import Proofs.integral_poly_dependence
import Proofs.ackermann_valuation_transfer
import Proofs.function_definability
import Proofs.complex_ball_norm_bounds
import Proofs.alg_indep_transfer
import Proofs.valuation_maximal_ideal

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.M.dependence_transfer
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift Matrix MvPolynomial Set fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open Algebra (adjoin subset_adjoin adjoin_le)
open almost_complex_lattice_automorphic.existence_large_set (is_integral_transitive_subalgebra nat_exp_growth_bound)
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.e_base_sequence (cong_app_zero exists_integral_transform_to_algebraic_independent)

variable {R r j k : ℕ} {σ κ : Type} [Fintype σ] [Fintype κ]
theorem R_le_A_j_R (j R : ℕ) : R ≤ A j R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem localization_at_prime_derivation_existence_localization : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem A_j_is_valid_bound (b : growth_param_conditions R) : growth_param_conditions (A j R) := b.trans (R_le_A_j_R j R)
theorem small {β : Type} [derivation_basis_structure ℂ β] (b : growth_param_conditions R) (c : to_lex_ordering ℂ β ≤ A 1 R) {x : β} (h : triangular_group_structure ℂ (A 2 (A 1 R)) () x) : coordinate_integrality ℂ (A 4 R) x :=
  holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit β _ (A_j_is_valid_bound (A_j_is_valid_bound b)) (Nat.zero_le _) (c.trans (R_le_A_j_R 2 _)) () x nofun h
omit [Fintype σ] in
theorem lift {P : MvPolynomial σ ℂ} (h : analytic_path_structure R P) : ∃ G : MvPolynomial σ algebraic_closure_Q_in_C, map (algebraMap algebraic_closure_Q_in_C ℂ) G = P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c u => ?_
  obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 u
  obtain ⟨p, p0, -, -, e⟩ := h.2 μ
  exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨p, p0, e⟩)⟩, rfl⟩
omit [Fintype σ] in
theorem injective_map_reflects {G : MvPolynomial σ algebraic_closure_Q_in_C} (h : analytic_path_structure R (map (algebraMap algebraic_closure_Q_in_C ℂ) G)) : analytic_path_structure R G :=
  ⟨by simpa only [totalDegree, support_map_of_injective G (algebraMap algebraic_closure_Q_in_C ℂ).injective] using h.1,
    fun μ => K.dependence_transfer.height_of_map_injective (algebraMap algebraic_closure_Q_in_C ℂ) (coeff_map (algebraMap algebraic_closure_Q_in_C ℂ) G μ ▸ h.2 μ)⟩
theorem bounded_div_instance (b : growth_param_conditions R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ ℂ} (p : analytic_path_structure R P) (P0 : P ≠ 0) (d : Q ∣ P) {μ} (e : Q.coeff μ = 1) :
    analytic_path_structure (A 4 R) Q := by
  classical
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card σ) 0 := ⟨n⟩
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound b) p
  have q := truncation_inverse_of_bounded_degree ((totalDegree_le_of_dvd_of_isDomain d P0).trans p.1)
  obtain ⟨μ, rfl⟩ : μ ∈ range (monomial_to_poly : monic_weighted_homogeneous_structure σ R → _) := by_contra fun z => one_ne_zero (e.symm.trans (q ▸ coeff_of_truncation_vanishes _ z))
  obtain ⟨Q', rfl⟩ := d
  have proper_subgroup_existence : {c : monic_weighted_homogeneous_structure σ R → ℂ | (perm_cond_apply c).coeff (monomial_to_poly μ) = 1 ∧ perm_cond_apply c ∣ Q * Q'}.Finite :=
    (finite_divisors_with_unit_coefficient P0 (monomial_to_poly μ)).preimage (f := perm_cond_apply) fun c _ c' _ z => funext fun m => by rw [← mv_polynomial_coeff_extraction_bounded_complex_field_properties c, z, mv_polynomial_coeff_extraction_bounded_complex_field_properties]
  have w := (holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit (monic_weighted_homogeneous_structure σ R → ℂ) _ (A_j_is_valid_bound b) (Nat.zero_le _) (ackermann_bound_index_leq_A1 b _) (fun _ u => u.2 μ = 1 ∧ ∃ c : monic_weighted_homogeneous_structure σ R → ℂ, ∀ w : σ → ℂ,
    eval w (perm_cond_apply u.2) * eval w (perm_cond_apply c) = eval w (Q * Q')) (valuation_bound_implies_coverage b) () () (fun m => Q.coeff (monomial_to_poly m)) ⟨e, fun m => Q'.coeff (monomial_to_poly m), fun w => by
      rw [q, truncation_inverse_of_bounded_degree ((totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ rfl) P0).trans p.1), map_mul]⟩).2
    (by
      refine proper_subgroup_existence.countable.mono ?_
      rintro c ⟨u, c', v⟩
      exact ⟨(mv_polynomial_coeff_extraction_bounded_complex_field_properties c μ).trans u, perm_cond_apply c', MvPolynomial.funext fun w => by rw [← v, ← map_mul]⟩)
  exact q ▸ coefficients_bounded_implies_height_bound (fun m => small b (ackermann_bound_index_leq_A1 b _) w.1 (m, ())) ((ackermann_bound_index_leq_A1 b _).trans (R_le_A_j_R 3 _))
section
variable (b : growth_param_conditions R) (n : Fintype.card κ ≤ R) {V : (κ → ℂ) → Prop} (hV : complex_invariance R V)
include b n hV
theorem zero_linear_map : (complex_invariance (A 1 R) fun p : Unit × (κ → ℂ) => V p.2) ∧ to_lex_ordering ℂ (κ → ℂ) ≤ A 1 R := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) hV).comp
  exact ⟨valuation_bound_implies_coverage b, ackermann_bound_index_leq_A1 b _⟩
variable (l : r ≤ R)
include l
theorem D1_lt_d : (complex_invariance (A 1 R) fun p : Matrix (Fin r) κ ℂ × (Fin r → ℂ) => ∃ w, V w ∧ p.2 = p.1 *ᵥ w) ∧ to_lex_ordering ℂ (Matrix (Fin r) κ ℂ) ≤ A 1 R := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound b) r 0 := ⟨l⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) hV).comp
  exact ⟨valuation_bound_implies_coverage b, ackermann_bound_index_leq_A1 b _⟩
theorem two_pow_d_le_D {g : (κ → ℂ) × ℂ → ℂ} (h : hermitian_complex_structure ℂ R g) {π : Matrix (Fin r) κ ℤ} (s : ∀ b i, |π b i| ≤ R) : (complex_invariance (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ p.1 = π.map (Int.cast : ℤ → ℂ) *ᵥ w ∧ g (w, p.2) = 0 ∧ ∃ t, ¬ g (w, t) = 0) ∧ to_lex_ordering ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound b) r 0 := ⟨l⟩
  have : ∀ x y, sc_reaches_class (iterated_ack_right_bound b) (π x y).natAbs 0 := fun x y => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s x y))⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) hV).comp
  have := (transcendental_witness.of_exists_and_bound (s := iterated_ack_right_bound b) h).comp
  exact ⟨valuation_bound_implies_coverage b, ackermann_bound_index_leq_A1 b _⟩
omit hV in
theorem option_indexed_height_bound {V : (κ → ℂ) × (Option (Fin r) → ℂ) → Prop} (hV : complex_invariance R V) : (complex_invariance (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ w.2 none = p.2 ∧ ∀ b, w.2 (some b) = p.1 b) ∧ to_lex_ordering ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound b) r 0 := ⟨l⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) hV).comp
  exact ⟨valuation_bound_implies_coverage b, ackermann_bound_index_leq_A1 b _⟩
end

variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) {π : Matrix (Fin r) m.κ ℤ} {x : Fin r → T.R}
theorem witt_ideal : lie_ideal_nerette_bound := fast_growing_bounds_algebraic.K.is_ad_invariant.witt_ideal holds_free_lattice_evaluation.is_K holds_free_lattice_evaluation.pair_action_identity holds_free_lattice_evaluation.bounded_field_operations_property_holds holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance holds_free_lattice_evaluation.main_K_tensor_ranking_instance
omit [Fintype σ] in
theorem eval_map_eq_ev (y : T.X) (u : σ → T.R) (G : MvPolynomial σ algebraic_closure_Q_in_C) :
    aeval (fun i => T.ev y (u i)) (map (algebraMap algebraic_closure_Q_in_C ℂ) G) = T.ev y (aeval u G) :=
  (aeval_map_algebraMap ℂ _ G).trans (comp_aeval_apply u (T.ev y) G).symm
theorem matrix_eval_commute (π : Matrix (Fin r) m.κ ℤ) (y : T.X) :
    (fun b => T.ev y ((π.map (Int.cast : ℤ → T.R) *ᵥ m.z) b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ variable_radius_two m y := funext fun b => by
  simp [mulVec, dotProduct, variable_radius_two]
theorem is_integral_adjoin (f : T.R) : IsIntegral (adjoin algebraic_closure_Q_in_C (range m.z)) f :=
  (m.all_elements_integral f).map_of_comp_eq (Subring.inclusion (m.infl_bound_via_A (S := (adjoin algebraic_closure_Q_in_C (range m.z)).toSubring)
    (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => subset_adjoin ⟨i, rfl⟩)) (RingHom.id _) rfl
theorem integral_closure_under_generators {S : Subalgebra algebraic_closure_Q_in_C T.R} (h : ∀ i, IsIntegral S (m.z i)) (f : T.R) : IsIntegral S f :=
  is_integral_transitive_subalgebra (fun _ u => adjoin_le (S := (integralClosure _ T.R).restrictScalars algebraic_closure_Q_in_C) (range_subset_iff.2 h) u) (is_integral_adjoin m f)
include m in
theorem gen : ∃ ξ : T.X, field_data ξ := by
  have : Countable algebraic_closure_Q_in_C := ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u).to_subtype
  have : Algebra.FiniteType algebraic_closure_Q_in_C (adjoin algebraic_closure_Q_in_C (range m.z)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)
  obtain ⟨φ, i⟩ := K.R.finite_type_embedding_into_complex (k := algebraic_closure_Q_in_C) (B := adjoin algebraic_closure_Q_in_C (range m.z))
  obtain ⟨y, -⟩ := e_base_sequence.space_nonempty m
  obtain ⟨c, u, v⟩ := ((m.special_mu_set _).1 ⟨y, rfl⟩).1
  let ζ : m.κ → adjoin algebraic_closure_Q_in_C (range m.z) := fun i => ⟨_, subset_adjoin ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial m.κ algebraic_closure_Q_in_C, (aeval ζ P).1 = aeval m.z P := comp_aeval_apply ζ (Subalgebra.val _)
  obtain ⟨ξ, q⟩ := (m.special_mu_set fun i => φ (ζ i)).2 ⟨⟨c, u, fun j a z => v j a ((congrArg (fun t => T.ev y t.1)
    ((map_eq_zero_iff φ i).1 z)).trans (map_zero _))⟩, fun P z => by
      rw [← comp_aeval_apply, show aeval ζ P = 0 from Subtype.ext ((e P).trans z), map_zero]⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => by_contra fun f_i_nonzero => ?_⟩
  obtain ⟨⟨_, a⟩, a0, t, w⟩ := (is_integral_adjoin m f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero f_i_nonzero)
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval algebraic_closure_Q_in_C m.z).le a
  refine a0 ((Subtype.ext (e P)).symm.trans ((map_eq_zero_iff φ i).1 ?_))
  rw [comp_aeval_apply, q, ← comp_aeval_apply, show aeval m.z P = f * t from w, map_mul, z, zero_mul]
variable {m}
theorem integral_elem_via_algebraic_independent (a : AlgebraicIndependent algebraic_closure_Q_in_C x) (c : ∀ i, IsIntegral (adjoin algebraic_closure_Q_in_C (range x)) (m.z i)) (f : T.R) :
    (aeval (R := algebraic_closure_Q_in_C) x).toRingHom.IsIntegralElem f :=
  letI := (aeval (R := algebraic_closure_Q_in_C) x).toRingHom.toAlgebra
  (integral_closure_under_generators m c f).map_of_comp_eq a.aevalEquiv.symm.toRingEquiv.toRingHom (RingHom.id _) (RingHom.ext fun u =>
    (a.algebraMap_aevalEquiv _).symm.trans (congrArg _ (a.aevalEquiv.apply_symm_apply u)))
theorem box_sum_over_finite_set {f : T.R} (i : (aeval (R := algebraic_closure_Q_in_C) x).toRingHom.IsIntegralElem f) (a : Fin r → ℂ) :
    {c | ∃ y, (fun b => T.ev y (x b)) = a ∧ c = T.ev y f}.Finite := by
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := i
  refine (Polynomial.finite_setOf_isRoot (q_bracket_bound.map (aeval (R := algebraic_closure_Q_in_C) a).toRingHom).ne_zero).subset ?_
  rintro _ ⟨y, rfl, rfl⟩
  rw [← comp_aeval]
  exact (Polynomial.eval_map _ _).trans ((Polynomial.hom_eval₂ _ _ (T.ev y).toRingHom _).symm.trans
    ((congrArg (T.ev y) pm_identity).trans (map_zero _)))
theorem base_case_zero_index (b : growth_param_conditions R) (l : r ≤ R) (a : AlgebraicIndependent algebraic_closure_Q_in_C x) (i : ∀ f, (aeval (R := algebraic_closure_Q_in_C) x).toRingHom.IsIntegralElem f) (f : T.R) {ξ}
    (G : field_data ξ) (h : triangular_group_structure ℂ (A 2 (A 1 R)) (fun b => T.ev ξ (x b)) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) algebraic_closure_Q_in_C), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, analytic_path_structure (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[algebraic_closure_Q_in_C] T.R) f = 0 := by
  let := (aeval (R := algebraic_closure_Q_in_C) x).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin r) algebraic_closure_Q_in_C) T.R).2 a
  replace i : ∀ f : T.R, IsIntegral (MvPolynomial (Fin r) algebraic_closure_Q_in_C) f := i
  obtain ⟨P, p, e, t, e'⟩ := h ()
  have : sc_reaches_class (iterated_ack_right_bound b) r 0 := ⟨l⟩
  have card_le_two_pow_T : growth_param_conditions (A 2 (A 1 R)) := A_j_is_valid_bound (A_j_is_valid_bound b)
  have n1 : Fintype.card (Option (Fin r)) ≤ A 2 (A 1 R) := (ackermann_bound_index_leq_A1 b _).trans (R_le_A_j_R 2 _)
  have p' := mv_poly_height_bound_mono (valuation_bind (τ := (Fin r × Unit) ⊕ Unit) n1 ((ackermann_bound_index_leq_A1 b _).trans (R_le_A_j_R 2 _)) (K.P.iterate_R_ge_two card_le_two_pow_T)
    (f := fun j => X (j.elim (some ·.1) fun _ => none)) (fun _ => variable_satisfies (K.P.iterate_R_ge_two card_le_two_pow_T) _) p) (iterated_map_bound_bounded_k card_le_two_pow_T)
  have v : ∀ t, aeval (fun o : Option _ => o.elim t fun b => T.ev ξ (x b)) (bind₁ (fun j : (Fin r × Unit) ⊕ Unit =>
      X (j.elim (some ·.1) fun _ => none)) P) = ev (fun b => T.ev ξ (x b), t) P := fun t => (aeval_bind₁ _ _ _).trans
    (congrArg (eval · P) (funext (Sum.rec (fun _ => aeval_X _ _) fun _ => aeval_X _ _)))
  obtain ⟨H, d_n_times_sum_squared_plus_one⟩ := lift p'
  rw [← d_n_times_sum_squared_plus_one] at p' v
  have d : minpoly (MvPolynomial (Fin r) algebraic_closure_Q_in_C) f ∣ optionEquivLeft algebraic_closure_Q_in_C _ H := minpoly.isIntegrallyClosed_dvd (i f) (by
    have := (eval_map_eq_ev ξ (fun o : Option _ => o.elim f x) H).symm.trans ((congrArg (aeval · _)
      (funext (Option.rec rfl fun _ => rfl))).trans ((v _).trans e))
    refine Eq.trans ?_ ((map_eq_zero_iff _ G).1 this)
    exact RingHom.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom (aeval (R := algebraic_closure_Q_in_C) x).toRingHom f).comp
      (optionEquivLeft algebraic_closure_Q_in_C (Fin r)).toRingEquiv.toRingHom) (g := (aeval (R := algebraic_closure_Q_in_C) fun o : Option _ => o.elim f x).toRingHom)
      (by simp) (Option.rec (by simp) (by simp))) H)
  obtain ⟨Q, modular_e4⟩ := (optionEquivLeft algebraic_closure_Q_in_C (Fin r)).surjective (minpoly (MvPolynomial (Fin r) algebraic_closure_Q_in_C) f)
  have s : analytic_path_structure (A 8 R) Q := injective_map_reflects (bounded_div_instance (A_j_is_valid_bound card_le_two_pow_T) (n1.trans (R_le_A_j_R 1 _)) p' (fun z => e' (by rw [← v, z, map_zero]))
    (_root_.map_dvd _ ((map_dvd_iff (optionEquivLeft algebraic_closure_Q_in_C (Fin r))).1 (modular_e4 ▸ d))) (by
      rw [coeff_map, ← optionEquivLeft_coeff_coeff algebraic_closure_Q_in_C Q _ 0, modular_e4, (minpoly.monic (i f)).coeff_natDegree]; simp))
  refine ⟨_, minpoly.monic (i f), minpoly.irreducible (i f), ?_, fun j => ?_, minpoly.aeval _ f⟩ <;> rw [← modular_e4]
  · exact (natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans s.1)
  · exact ⟨(totalDegree_coeff_optionEquivLeft_le _ _ Q j).trans s.1, fun μ => (optionEquivLeft_coeff_coeff algebraic_closure_Q_in_C Q j μ).symm ▸ s.2 _⟩
variable (b : growth_param_conditions R) (n : Fintype.card m.κ ≤ R) (hV : complex_invariance R (· ∈ range (variable_radius_two m)))
include b n hV
theorem monic_irreducible_annihilating_f_variant (l : r ≤ R) (N : bounded_integer_matrix_independent_structure m R π x) (f : T.R) {ξ} (G : field_data ξ) (h : triangular_group_structure ℂ R (variable_radius_two m ξ) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) algebraic_closure_Q_in_C), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, analytic_path_structure (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[algebraic_closure_Q_in_C] T.R) f = 0 := by
  have i := integral_elem_via_algebraic_independent N.ind N.int
  have ex : ∀ y, (fun b => T.ev y (x b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ variable_radius_two m y := fun y => by rw [N.eq]; exact matrix_eval_commute m π y
  obtain ⟨P, p, e, t⟩ := h ()
  obtain ⟨c1, c2⟩ := two_pow_d_le_D b n hV l (g := fun a => ev a P) (fun _ => ⟨P, p, fun _ => rfl⟩) N.sz
  exact base_case_zero_index b l N.ind i f G ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance _ _ _ (A_j_is_valid_bound b) c2 (ackermann_bound_index_leq_A1 b _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
      ⟨_, ⟨ξ, rfl⟩, ex ξ, e, t⟩).2 (by
    obtain ⟨o, -, -, one_le_I_one⟩ := K.R.opt P
    obtain ⟨ρ, one_le_two_pow_nat⟩ : ∃ ρ : (m.κ → ℂ) → Polynomial ℂ, ∀ w t, (ρ w).eval t = ev (w, t) P := ⟨_, fun w t => ((Polynomial.eval_map _ _).trans
      (one_le_I_one ℂ w t)).trans (congrArg (eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))⟩
    refine (((Finite.pi' fun j => box_sum_over_finite_set (i (m.z j)) fun b => T.ev ξ (x b)).biUnion fun w _ => (ρ w).roots.finite_toSet).subset ?_).countable
    rintro c ⟨_, ⟨y, rfl⟩, u, v, s, v'⟩
    exact mem_biUnion (x := variable_radius_two m y) (fun j => ⟨y, (ex y).trans u.symm, rfl⟩) ((Polynomial.mem_roots fun z =>
      v' (by rw [← one_le_two_pow_nat, z, Polynomial.eval_zero])).2 ((one_le_two_pow_nat _ _).trans v)))).1
theorem exists_matrix_with_property : ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _), T.n + 1 ≤ R ∧ bounded_integer_matrix_independent_structure m (A 6 R) π x := by
  have int_weight_to_lie : ∀ {r} (π : Fin r → m.κ → ℤ), (fun b => ∑ i, π b i • m.z i) = (of π).map (Int.cast : ℤ → T.R) *ᵥ m.z := fun π =>
    funext fun b => Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _
  obtain ⟨r, π, s, a, c⟩ := integral_span_algebraically_independent_basis (k := algebraic_closure_Q_in_C) (n := A 5 R) m.z fun r l π h => by
    obtain ⟨c1, c2⟩ := D1_lt_d b n hV (l.trans n)
    have I := ((witt_ideal _ _ _ _ ((of π).map Int.cast) (A_j_is_valid_bound b) c2 ((Fintype.card_fin r).trans_le ((l.trans n).trans (R_le_A_j_R 1 R))) c1).2 _
      (mem_insert _ _)).1
    rw [int_weight_to_lie] at h ⊢
    by_contra z
    refine h (algebraicIndependent_iff.2 fun P u => (map_eq_zero_iff _ (map_injective _ (algebraMap algebraic_closure_Q_in_C ℂ).injective)).1
      ((I.trans (Ideal.span_eq_bot.2 fun g v => by_contra fun g_at_base => z ((gcd_in_span_bound T.ev T.ind g_at_base fun y =>
        v.1 _ ⟨_, ⟨y, rfl⟩, matrix_eval_commute m _ y⟩).imp fun _ w => ⟨w.1, w.2.1.trans v.2, w.2.2⟩))).le ?_))
    rintro w ⟨_, ⟨y, rfl⟩, e⟩
    rw [show w = _ from e.trans (matrix_eval_commute m (of π) y).symm, eval_map_eq_ev, u, map_zero]
  obtain ⟨π₀, h⟩ := exists_integral_transform_to_algebraic_independent m
  obtain ⟨-, a₀, c₀⟩ := h _ rfl
  obtain rfl : r = T.n + 1 := le_antisymm (nat_exp_growth_bound a fun _ => (integral_closure_under_generators m c₀ _).isAlgebraic) (nat_exp_growth_bound a₀ fun _ => (integral_closure_under_generators m c _).isAlgebraic)
  have le_two_pow_T : growth_param_conditions (A 5 R) := A_j_is_valid_bound b
  have : sc_reaches_class (iterated_ack_right_bound le_two_pow_T) (Fintype.card m.κ) 0 := ⟨n.trans (R_le_A_j_R 5 R)⟩
  refine ⟨of π, _, le_trans (nat_exp_growth_bound (x := m.z ∘ (Fintype.equivFin _).symm) a fun _ => ?_) n,
    fun i j => (s i j).trans (Int.ofNat_le.2 (ackermann_bound_index_leq_A1 le_two_pow_T _)), int_weight_to_lie π, a, c⟩
  rw [EquivLike.range_comp]
  exact (is_integral_adjoin m _).isAlgebraic
omit b n hV
variable {F : ℕ → ℕ} (g : fast_growing_structure F)
include g
theorem property_holds_height_bound_integral_descent_2 : monic_irreducible_polynomial_existence (fast_growing_bounds_algebraic.iterate_99 F) := fun _ _ R h _ _ _ l N f _ G t => (monic_irreducible_annihilating_f_variant h.1 h.2.1 h.2.2.2.2.2 l N f G t).imp fun _ u =>
  ⟨u.1, u.2.1, u.2.2.1.trans (infl_bound_via_A g (by omega) R), fun i => mv_poly_height_bound_mono (u.2.2.2.1 i) (infl_bound_via_A g (by omega) R), u.2.2.2.2⟩
theorem property_holds_height_bound_integral_descent_3 (to_onnf_abbrev : evaluation_range_property F) : integral_dependent_polynomial (fast_growing_bounds_algebraic.iterate_99 F) := fun T m R ⟨b, n, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, hV⟩ x f s a c t => by
  obtain ⟨ξ, G⟩ := gen m
  have u : ∀ R, R ≤ F R := fun R => (R_le_A_j_R 9 R).trans (g.le R)
  have : sc_reaches_class (iterated_ack_right_bound b) T.n 0 := ⟨matrix_left_inverse⟩
  have l : Fintype.card (Option (Fin (T.n + 1))) ≤ F R := (ackermann_bound_index_leq_A1 b _).trans (infl_bound_via_A g (n := 1) (by omega) R)
  have h := to_onnf_abbrev T m _ ⟨b.trans (u R), n.trans (u R), matrix_right_inverse.trans (u R), matrix_left_inverse.trans (u R), unit_shift_lemma.trans (u R), K.P.approx_relation_monotone_approximation_and_algebraic_transfer hV (u R)⟩ _
    (fun o : Option _ => o.elim f x) l fun o => (show bounded_moment_condition m R (o.elim f x) from o.rec t s).imp fun _ q =>
      ⟨q.1, q.2.1.trans (u R), fun i => (q.2.2.1 i).imp fun _ p => ⟨mv_poly_height_bound_mono p.1 (u R), p.2⟩, q.2.2.2⟩
  have k_leq_R_bound : growth_param_conditions (F (F R)) := (b.trans (u R)).trans (u _)
  have choice_q_H_pi_bound : T.n + 1 ≤ F (F R) := ((Nat.le_succ _).trans (by simpa using l)).trans (u _)
  have i := integral_elem_via_algebraic_independent a c
  obtain ⟨c1, c2⟩ := option_indexed_height_bound k_leq_R_bound ((n.trans (u R)).trans (u _)) choice_q_H_pi_bound h
  have e := (infl_bound_via_A g (j := 8) (n := 97) (by omega) (F (F R))).trans_eq (Function.iterate_add_apply F 97 2 R).symm
  exact (base_case_zero_index k_leq_R_bound choice_q_H_pi_bound a i f G ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance _ _ _ (A_j_is_valid_bound k_leq_R_bound) c2 (ackermann_bound_index_leq_A1 k_leq_R_bound _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
    ⟨_, ⟨ξ, rfl⟩, rfl, fun _ => rfl⟩).2 (by
      refine (box_sum_over_finite_set (i f) fun b => T.ev ξ (x b)).countable.mono ?_
      rintro _ ⟨_, ⟨y, rfl⟩, v, w⟩
      exact ⟨y, funext w, v.symm⟩)).1).imp fun _ q => ⟨q.1, q.2.1, q.2.2.1.trans e, fun i => mv_poly_height_bound_mono (q.2.2.2.1 i) e, q.2.2.2.2⟩
theorem property_holds_height_bound_integral_descent_4 : derivative_integral_condition (fast_growing_bounds_algebraic.iterate_99 F) := fun T m R ⟨b, n, _, _, _, hV⟩ => by
  classical
  obtain ⟨π, x, l, N⟩ := exists_matrix_with_property b n hV
  obtain ⟨ξ, G⟩ := gen m
  have := IsIntegrallyClosed.of_equiv N.ind.aevalEquiv.toRingEquiv
  have := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_in_C (adjoin algebraic_closure_Q_in_C (range x))).injective
  have u := R_le_A_j_R 6 R
  obtain ⟨s, h⟩ := algebraic_fixed_point (n := A 14 R) m.z N.int fun i => by
    obtain ⟨Q, q_bracket_bound, -, pm_identity, -, ev_negation_identity⟩ := monic_irreducible_annihilating_f_variant (A_j_is_valid_bound b) (n.trans u) (K.P.approx_relation_monotone_approximation_and_algebraic_transfer hV u) (l.trans u) N (m.z i) G (single_generator_satisfies_condition (R := A 5 R) (A_j_is_valid_bound b)
      (n.trans (R_le_A_j_R 5 R)) (variable_satisfies (K.P.iterate_R_ge_two (A_j_is_valid_bound b)) i) (constant_polynomial_valuation (alpha_k_is_integer (c := 1) (Int.ofNat_le.2 (K.P.iterate_R_ge_two (k := 1) (A_j_is_valid_bound b))) (K.P.iterate_R_ge_two (A_j_is_valid_bound b))))
      (by simp) (by simp [variable_radius_two]))
    refine ⟨_, (q_bracket_bound.map N.ind.aevalEquiv.toRingEquiv.toRingHom).ne_zero, Polynomial.natDegree_map_le.trans pm_identity,
      (Polynomial.eval₂_map _ _ _).trans (Eq.trans ?_ ev_negation_identity)⟩
    exact congrArg (Q.eval₂ · _) (RingHom.ext N.ind.algebraMap_aevalEquiv)
  have le_two_pow_T : growth_param_conditions (A 14 R) := A_j_is_valid_bound b
  have : sc_reaches_class (iterated_ack_right_bound le_two_pow_T) (Fintype.card m.κ) 0 := ⟨n.trans (R_le_A_j_R 14 R)⟩
  exact ⟨π, x, s, ⟨fun i j => (N.sz i j).trans (Int.ofNat_le.2 (infl_bound_via_A g (by omega) R)), N.eq, N.ind, N.int⟩, fun i =>
    ⟨(h i).1.trans (Int.ofNat_le.2 ((ackermann_bound_index_leq_A1 le_two_pow_T _).trans (localization_at_prime_derivation_existence_localization.trans_le (infl_bound_via_A g (by omega) R)))), (h i).2⟩⟩
theorem property_holds_height_bound_integral_descent_5 : h_prime_avoidance_finite_basis (fast_growing_bounds_algebraic.iterate_99 F) := fun T m R M => by
  obtain ⟨π, x, s, ⟨p, rfl, a, c⟩, h⟩ := property_holds_height_bound_integral_descent_4 g T m R M
  obtain ⟨b, n, -, -, -, hV⟩ := M
  obtain ⟨c1, c2⟩ := zero_linear_map b n hV
  obtain ⟨ξ, G⟩ := gen m
  refine ⟨le_antisymm (fun P u => K.R.ideal_membership_descent_algebraic_closure_and_lie_algebra (L := ℂ) ((((witt_ideal _ _ _ _ () (A_j_is_valid_bound b) (Nat.zero_le _) (n.trans (R_le_A_j_R 1 R)) c1).2 _
    (mem_insert _ _)).2 nofun).trans_le (Ideal.span_mono fun f v => ?_) ?_)) (Ideal.span_le.2 fun _ => And.right), ⟨ξ, G⟩, ?_, π, s,
      fun i => ⟨(h i).1, fun j => p j i⟩, a, fun i => ⟨c i, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := lift v.2
    exact ⟨f, ⟨mv_poly_height_bound_mono (injective_map_reflects v.2) (localization_at_prime_derivation_existence_localization.trans_le (infl_bound_via_A g (by omega) R)), cong_app_zero fun y => (eval_map_eq_ev y _ f).symm.trans (v.1 _ ⟨y, rfl⟩)⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact (eval_map_eq_ev y _ P).trans ((congrArg _ u).trans (map_zero _))
  · obtain ⟨_, ⟨y, rfl⟩, t⟩ := (holds_free_lattice_evaluation.main_K_tensor_ranking_instance _ _ _ (A_j_is_valid_bound b) (Nat.zero_le _) c2 _ c1 () () _ ⟨ξ, rfl⟩).1
    exact ⟨y, fun j => denominator_monotone (small b c2 t j) (infl_bound_via_A g (by omega) R)⟩
  have k := (h i).2
  have := IsIntegrallyClosed.of_equiv a.aevalEquiv.toRingEquiv
  have i' := integral_closure_under_generators m c
  generalize π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at *
  generalize ∑ i, s i • m.z i = y at *
  have := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_in_C (adjoin algebraic_closure_Q_in_C (range x))).injective
  obtain ⟨t, t1, d, d0, e⟩ := (i' _).isAlgebraic.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero fun z =>
    (Polynomial.degree_derivative_lt (minpoly.ne_zero (i' y))).not_ge (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero
      (fun w => (minpoly.natDegree_pos (i' y)).ne' (Polynomial.natDegree_eq_zero_of_derivative_eq_zero w)) z))
  refine ⟨d.1, d.2, fun z => d0 (Subtype.ext z), ?_⟩
  rw [← union_singleton, Algebra.adjoin_union_eq_adjoin_adjoin, ← show _ = d.1 from e, mul_right_comm]
  exact mul_mem k (adjoin_le (singleton_subset_iff.2 (Polynomial.aeval_mem_adjoin_singleton _ y)) t1)

end fast_growing_bounds_algebraic.M.dependence_transfer
