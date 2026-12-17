import Proofs.bounded_power_solutions
import Proofs.derivation_fraction_ring_valuation
import Proofs.principal_span_submodule

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

variable {e Q μ : ℕ} {t x : Fin e → ℂ} {δ : Fin e → Derivation ℚ ℂ ℂ}
theorem approximate_function (d : Dual t δ) (E : IntermediateField (main_structure_holds t) ℂ) [FiniteDimensional (main_structure_holds t) E] (l : matrix_determinant_diophantine_approximation.derivation_logarithmic_derivative_integrality t δ μ E.toSubfield)
    {κ : Type} {y : κ → ℂ} (m : ∀ j, y j ∈ E) {f : ℂ} (r : triangular_group_structure Q y f) :
    FiniteDimensional E E⟮f⟯ ∧ matrix_determinant_diophantine_approximation.derivation_logarithmic_derivative_integrality t δ (μ * Q.factorial) E⟮f⟯.toSubfield := by
  obtain ⟨R, height_zero_real, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := r
  obtain ⟨P, p1⟩ := (Polynomial.mem_lifts (f := algebraMap E ℂ) (R.map (eval y))).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, eval₂_mem (s := E) (f := RingHom.id ℂ) (fun μ _ =>
      E.algebraMap_mem ⟨_, le_sup_left (a := algebraic_closure_Q_in_C) ((r2 n).2 μ)⟩) m⟩, (Polynomial.coeff_map (eval y) n).symm⟩)
  have p2 := (Polynomial.natDegree_map (algebraMap E ℂ)).symm.trans (congrArg _ p1)
  have z : P ≠ 0 := fun o => height_zero_real (by rw [← p1, o, Polynomial.map_zero])
  have a : Polynomial.aeval f P = 0 := by rw [← Polynomial.eval_map_algebraMap, p1, Polynomial.eval_map, minimum_exponential_sum_implies_zero_derivative]
  have i : IsIntegral E f := IsAlgebraic.isIntegral ⟨P, z, a⟩
  exact ⟨adjoin.finiteDimensional i, (dual_derivations_and_valuations.finite_decomposition_existence e t δ d).2 E μ _ _ inferInstance (adjoin.finiteDimensional i) l (.inr
    (Nat.factorial_dvd_factorial ((adjoin.finrank i).trans_le ((Polynomial.natDegree_le_natDegree
      (minpoly.degree_le_of_ne_zero E f z a)).trans (p2.trans_le (Polynomial.natDegree_map_le.trans r1))))))⟩
theorem existence_bounded_morphism (d : Dual t δ) {r ν : ℕ} {b : Fin r → ℂ} {F : Subfield ℂ} (E : IntermediateField F ℂ) (hF : F = main_structure_holds t ⊔ .closure (.range b))
    (h : ∀ i, triangular_group_structure Q t (b i)) (fd : FiniteDimensional F E) (g : IsGalois F E) (n : Module.finrank F E ∣ ν) : ∃ E' : IntermediateField (main_structure_holds t) ℂ,
      FiniteDimensional (main_structure_holds t) E' ∧ (∀ a ∈ E, a ∈ E') ∧ matrix_determinant_diophantine_approximation.derivation_logarithmic_derivative_integrality t δ (Q.factorial ^ r * ν) E'.toSubfield := by
  have k : ∀ s : Finset (Fin r), ∃ G : IntermediateField (main_structure_holds t) ℂ, FiniteDimensional (main_structure_holds t) G ∧ G.toSubfield ≤ F ∧
      (∀ p ∈ s, b p ∈ G) ∧ matrix_determinant_diophantine_approximation.derivation_logarithmic_derivative_integrality t δ (Q.factorial ^ s.card) G.toSubfield := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (⊥ : IntermediateField (main_structure_holds t) ℂ).toSubfield ≤ main_structure_holds t := fun _ v => (mem_bot.1 v).elim fun a y => y ▸ a.2
      exact ⟨⊥, inferInstance, this.trans (le_sup_left.trans hF.ge), nofun, fun O o f v => (dual_derivations_and_valuations.finite_decomposition_existence e t δ d).1 O o f (this v)⟩
    | insert p s v ih =>
      obtain ⟨G, _, f1, f2, l_fixes_vector_c⟩ := ih
      obtain ⟨_, l⟩ := approximate_function d G l_fixes_vector_c (fun j => G.algebraMap_mem ⟨t j, le_sup_right (a := algebraic_closure_Q_in_C) (Subfield.subset_closure ⟨j, rfl⟩)⟩) (h p)
      exact ⟨G⟮b p⟯.restrictScalars _, FiniteDimensional.trans (main_structure_holds t) G G⟮b p⟯, Subfield.closure_le.2
        (Set.union_subset (Set.range_subset_iff.2 fun a => f1 a.2) (Set.singleton_subset_iff.2 (hF.ge (le_sup_right (a := main_structure_holds t)
          (Subfield.subset_closure ⟨p, rfl⟩))))), (Finset.forall_mem_insert _ _ _).2 ⟨mem_adjoin_simple_self G _, fun p' v' =>
            G⟮b p⟯.algebraMap_mem ⟨_, f2 p' v'⟩⟩, by rw [Finset.card_insert_of_notMem v, pow_succ]; exact l⟩
  obtain ⟨G, fg, f1, f2, l_fixes_vector_c⟩ := k Finset.univ
  obtain rfl : G.toSubfield = F := f1.antisymm (hF.trans_le (sup_le (fun a v => G.algebraMap_mem ⟨a, v⟩)
    (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p => f2 p (Finset.mem_univ p)))))
  rw [Finset.card_fin] at l_fixes_vector_c
  have tr : ∀ E : IntermediateField G ℂ, FiniteDimensional G E → FiniteDimensional (main_structure_holds t) (E.restrictScalars (main_structure_holds t)) := fun E _ =>
    FiniteDimensional.trans (main_structure_holds t) G E
  exact ⟨_, tr E fd, fun _ => id, (dual_derivations_and_valuations.finite_decomposition_existence e t δ d).2 G _ _ E fg fd l_fixes_vector_c (.inl ⟨g, n⟩)⟩
theorem map_complement (d : Derivation ℚ ℂ ℂ) (K : Subfield ℂ) (h : ∀ a ∈ K, d a = 0) {r : ℂ} (a : IsAlgebraic K r) : d r = 0 := by
  have := (Derivation.mk' (R := K) ⟨⟨d, map_add d⟩, fun c z => (d.leibniz c z).trans (by rw [h _ c.2, smul_zero, add_zero]; rfl)⟩
    d.leibniz).comp_aeval_eq r (minpoly K r)
  rw [minpoly.aeval, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.resolve_left ((minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K r))
theorem three_way_shifted_sum {q : Fin e → MvPolynomial (Fin e) combined_structural_conditions_analytic_coordinate_subalgebra} (h : ∀ j, int_weight_to_lie x (q j) ≠ 0 ∧ ∀ i, j < i → (q j).degreeOf i = 0) {f} (r : kl_pair_conditions q x f) :
    ∃ ε : ℤ, |ε| ≤ 1 ∧ (Matrix.of fun i j => δ i (x j)).det = ε * ((∏ j, f j) * evaluate_group_homomorphism_at_point δ f) := by
  have f_i_nonzero : ∀ j, f j ≠ 0 := fun j z => (h j).1 (by simpa [z] using r j)
  rw [evaluate_group_homomorphism_at_point, ← Matrix.det_mul_row]
  simp only [Matrix.of_apply, mul_div_cancel₀ _ (f_i_nonzero _)]
  generalize hM : (Matrix.of fun i j => δ i (x j)) = M
  rcases eq_or_ne M.det 0 with z | z
  · exact ⟨0, by simp, by simp [z]⟩
  have k : ∀ k j, j ≤ k → (M⁻¹ * Matrix.of fun i j => δ i (f j)) k j = -(1 : Matrix _ _ ℂ) k j := fun k j l => by
    have s : ∀ a, (∑ i, M⁻¹ k i • δ i) a = ∑ i, M⁻¹ k i * δ i a := fun a =>
      (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := ℂ) (M := ℂ)) _ _) a).trans (Finset.sum_apply _ _ _)
    have s' : ∀ i, (∑ i, M⁻¹ k i • δ i) (x i) = (1 : Matrix _ _ ℂ) k i := fun i => by
      rw [s, ← M.nonsing_inv_mul z.isUnit, Matrix.mul_apply, ← hM]; rfl
    refine (s _).symm.trans ?_
    generalize ∑ i, M⁻¹ k i • δ i = d at s'
    let K : Subfield ℂ :=
      { d.toLinearMap.toAddMonoidHom.ker with
        one_mem' := d.map_one_eq_zero
        mul_mem' := fun {a b} (u : d a = 0) (v : d b = 0) => show d _ = 0 by rw [d.leibniz, u, v, smul_zero, smul_zero, add_zero]
        inv_mem' := fun a (u : d a = 0) => show d _ = 0 by rw [d.leibniz_inv, u, smul_zero] }
    let P : Polynomial K := eval₂ (Polynomial.C.comp (combined_structural_conditions_analytic_coordinate_subalgebra.subtype.codRestrict K fun c => map_complement d K (fun _ => id)
      (IsIntegral.tower_top (R := ℤ) c.2).isAlgebraic)) (fun i => if v : i < j then .C ⟨x i, (s' i).trans
        (Matrix.one_apply_ne (v.trans_le l).ne')⟩ else .X) (q j)
    have p : ∀ a, Polynomial.aeval (x j + a) P = int_weight_to_lie (x + Pi.single j a) (q j) := fun a =>
      (eval₂_comp_left (Polynomial.aeval (x j + a) : Polynomial K →ₐ[K] ℂ).toRingHom _ _ _).trans (eval₂Hom_congr'
        (RingHom.ext fun c => Polynomial.aeval_C _ _) (fun i v _ => by
          rcases (not_lt.1 fun y => mem_vars_iff_degreeOf_ne_zero.1 v ((h j).2 i y)).eq_or_lt with rfl | y
          · simp
          · simp [y, y.ne]; rfl) rfl)
    have := map_complement d K (fun _ => id) ⟨P, fun y => (h j).1 (by simpa [y] using (p 0).symm), (p _).trans (r j)⟩
    rwa [map_add, s', add_comm, add_eq_zero_iff_eq_neg] at this
  have := Matrix.det_of_upperTriangular (M := M⁻¹ * Matrix.of fun i j => δ i (f j)) fun i j (l : j < i) => by
    rw [k i j l.le, Matrix.one_apply_ne l.ne', neg_zero]
  simp only [k _ _ le_rfl, Matrix.one_apply_eq, Fin.prod_const, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    inv_mul_eq_iff_eq_mul₀ z] at this
  exact ⟨(-1) ^ e, by simp, by rw [this]; push_cast; rw [mul_left_comm, ← mul_pow]; simp⟩
theorem density_zero_filter {ι : Type} (s : Finset ι) {a : ι → ℂ} {L N : ℕ} {C : ℝ} (n : s.card ≤ N) (h : ∀ i ∈ s, weight_exception_sum_bound t (L * N) C (a i))
    (σ : ℂ ≃+* ℂ) : ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧ ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ algebraic_closure_Q_in_C, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S →
      ∀ i ∈ s, ‖φ (a i)‖ ≤ C := by
  choose! S s1 s2 using fun i m => h i m σ
  refine ⟨⋃ i ∈ s, S i, ?_, fun φ u v w i m => s2 i m φ u v fun y => w (Set.mem_biUnion m y)⟩
  rcases s.eq_empty_or_nonempty with rfl | o
  · simp
  obtain ⟨i, m, l⟩ := s.exists_max_image (fun i => volume (S i)) o
  refine le_trans ?_ (s1 i m)
  rw [Nat.cast_mul, mul_assoc]
  gcongr
  refine (measure_biUnion_finset_le s S).trans ((Finset.sum_le_card_nsmul _ _ _ l).trans ?_)
  rw [nsmul_eq_mul]
  gcongr

theorem theorem_combining_ld_tb (ld : derivative_ratio_bound_patching_and_fixed_points_3) (tb : zero_set_measure_bound) : measure_block_decomposition_bound := fun e => by
  classical
  obtain ⟨c₁, ar⟩ := derivations_and_chain_rules.valuation_power_decay ld tb e
  obtain ⟨c₂, rk⟩ := submodule_span_and_algebraicity.algebraic_degree_composition_submodule_span_and_algebraicity e
  obtain ⟨c, hc⟩ := ((transcendental_witness.const e.factorial).mul ((((((transcendental_witness.identity_is_polynomial_growth.add (.const 2)).pow c₂).add ((transcendental_witness.const 2).mul ((transcendental_witness.const e).mul
    ((transcendental_witness.const e).mul .identity_is_polynomial_growth)))).add (.const 2)).pow c₁).pow e)).exists
  refine ⟨c, fun n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd shifted_finsupp_construction dvd_map h₀ theta_log_map => ?_⟩
  obtain ⟨E, _, m, l⟩ := existence_bounded_morphism d E₀ hF hb fd shifted_finsupp_construction dvd_map
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (coprimality_of_Z_up j (q j)).map (int_weight_to_lie x) ≠ 0 := fun j y => (h j).2.1 ((variable_substitution_constant_coeff _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have scaling_factor_existence : ∀ j f, ((coprimality_of_Z_up j (q j)).map (int_weight_to_lie x)).eval f = 0 → triangular_group_structure Q x f := fun j f =>
    bounded_polynomial_root_bound (z j) (variable_substitution_degree_bound.1.trans (h j).1) fun n => (variable_substitution_degree_bound.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := theta_log_map.1 O
    obtain ⟨ε, -, y⟩ := three_way_shifted_sum (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (approximate_function d E l (fun j => m _ (h₀ j).1)
        (scaling_factor_existence j _ ((variable_substitution_eval _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, evaluate_group_homomorphism_at_point]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((coprimality_of_Z_up j (q j)).map (int_weight_to_lie x)).roots.toFinset
  refine (density_zero_filter (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (variable_substitution_degree_bound.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => transform_preserves_nonvanishing_and_bounds_height (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      transform_preserves_nonvanishing_and_bounds_height (scaling_factor_existence j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := theta_log_map.2 φ
  obtain ⟨ε, e1, y⟩ := three_way_shifted_sum (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((variable_substitution_eval _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * evaluate_group_homomorphism_at_point δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * evaluate_group_homomorphism_at_point δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have q_bracket_bound : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr

end almost_complex_lattice_automorphic.smoothness_elimination_density.H.Y
