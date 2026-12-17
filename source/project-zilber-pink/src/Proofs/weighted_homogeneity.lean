import Proofs.bessel_inequality_setup

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.F
open MvPolynomial W W.weighted_homogeneous_constructions A V K
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

variable {A τ : Type} {e k n : ℕ}
theorem support_subset_preserves_weighted_homogeneity {H G : MvPolynomial (Option τ) ℂ} (h : monic_weighted_homogeneous_structure k n H) (s : G.support ⊆ H.support) (o : G.coeff (Finsupp.single none n) = 1) :
    monic_weighted_homogeneous_structure k n G := by
  classical
  have z : ∀ i m, ((optionEquivLeft ℂ τ H).coeff i).coeff m = 0 → ((optionEquivLeft ℂ τ G).coeff i).coeff m = 0 := fun i m => by
    simp only [optionEquivLeft_coeff_coeff]
    exact fun q => notMem_support_iff.1 fun t => mem_support_iff.1 (s t) q
  have a : (optionEquivLeft ℂ τ G).natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => MvPolynomial.ext _ _ fun m =>
    z i m (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.deg ▸ l)]; rfl)
  have b : (optionEquivLeft ℂ τ G).coeff n = 1 := MvPolynomial.ext _ _ fun m => by
    rw [coeff_one]
    split_ifs with q
    · rw [← q, optionEquivLeft_coeff_coeff, ← o]; congr 1
    · exact z n m (by rw [← h.deg, h.mon.coeff_natDegree, coeff_one, if_neg q])
  exact ⟨h.pos, fun μ m => h.hom (mem_support_iff.1 (s (mem_support_iff.2 m))),
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero a (b ▸ one_ne_zero), Polynomial.monic_of_natDegree_le_of_coeff_eq_one n a b⟩
theorem affine_substitution {Y : Set A} {s : A → Fin (e + 1) → ℂ} (h : is_good_basis Y s) (F : MvPolynomial (Fin e) ℂ)
    (z : ∀ x ∈ Y, s x 0 ≠ 0 → eval (ratio_sequence (s x)) F = 0) : F = 0 := by
  obtain ⟨N, R, r⟩ := clear (K := ℂ) (X (0 : Fin (e + 1))) (fun i : Fin e => X i.succ) 1 F
  simp only [aeval_X, Pi.one_apply, pow_one, aeval_eq_eval] at r
  have := ((alg_indep_iff_poly_vanishes (Y := Y) (u := s) (isWeightedHomogeneous_X ℂ 1)).2 (by simpa only [eval_X] using h)).eq_zero_of_aeval_eq_zero (X 0 * R)
    ((DFunLike.congr_fun (aeval_unique _) _).symm.trans (cayley_transform_equation.2 (by
      rintro _ ⟨x, m, l, rfl⟩
      rw [map_mul, eval_X]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun q => ?_)
      simp only [Pi.one_apply] at q ⊢
      rw [r _ q, funext fun i => mul_div_mul_left (s x (Fin.succ i)) (s x 0) (left_ne_zero_of_mul q)]
      exact mul_eq_zero_of_right _ (z x m (right_ne_zero_of_mul q)))))
  rw [(mul_eq_zero.1 this).resolve_left (X_ne_zero 0)] at r
  exact MvPolynomial.funext fun t => by simpa using (r (Fin.cons 1 t) one_ne_zero).symm
theorem eval_transfer_via_ring_homomorphism {x : Fin e → ℂ} {a : ℂ} (h : IsIntegral (main_structure_holds x) a) :
    ∃ R : Polynomial (MvPolynomial (Fin e) algebraic_closure_Q_in_C), R ≠ 0 ∧ R.eval₂ (eval₂Hom algebraic_closure_Q_in_C.subtype x) a = 0 := by
  let := (eval₂Hom algebraic_closure_Q_in_C.subtype x).toAlgebra
  have l : main_structure_holds x ≤ (IntermediateField.adjoin algebraic_closure_Q_in_C (Set.range x)).toSubfield := sup_le (fun c m => IntermediateField.algebraMap_mem _ (⟨c, m⟩ : algebraic_closure_Q_in_C))
    (Subfield.closure_le.2 (IntermediateField.subset_adjoin _ _))
  have := IntermediateField.isAlgebraic_adjoin_iff.1 (IsIntegral.map_of_comp_eq (T := IntermediateField.adjoin algebraic_closure_Q_in_C (Set.range x))
    (Subfield.inclusion l) (.id ℂ) rfl h).isAlgebraic
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  exact IsAlgebraic.of_ringHom_of_comp_eq (aeval x).rangeRestrict (RingHom.id ℂ) this (AlgHom.rangeRestrict_surjective _)
    Function.injective_id rfl
theorem bounded_field_operations_property_holds {Y : Set A} {a : A → ℂ} {s : A → Fin (e + 1) → ℂ} {y : A} {H : MvPolynomial (Option (Fin (e + 1))) ℂ} (m : monic_weighted_homogeneous_structure k n H)
    (h : ∀ j F, IsWeightedHomogeneous (option_degree_weight k) F j → ((∀ y ∈ Y, eval (fun o : Option _ => o.elim (a y) (s y)) F = 0) ↔ H ∣ F))
    (v : vector_entries_in_subalgebra Y (fun x (o : Option _) => o.elim (a x) (s x)) y) {Q : ℕ} (l : n * (k + 1) ≤ Q) : s y 0 ≠ 0 ∧ AlgebraicIndependent algebraic_closure_Q_in_C (ratio_sequence (s y)) ∧
      (IsIntegral (main_structure_holds (ratio_sequence (s y))) (a y / s y 0 ^ k) → triangular_group_structure Q (ratio_sequence (s y)) (a y / s y 0 ^ k) ∧
        Int (Set.univ : Set Unit) algebraic_closure_Q_in_C k (fun _ => a y / s y 0 ^ k) fun _ => (Fin.cons 1 (ratio_sequence (s y)) : Fin (e + 1) → ℂ)) := by
  have i : is_good_basis Y s := fun j P p z => by
    have := map_dvd (optionEquivLeft ℂ _) ((h j _ (scaled_power_adjoin_integral.aeval_preserves_weighted_homogeneity_homogeneous_scaling_and_integral_coefficients (fun o => isWeightedHomogeneous_X ℂ (option_degree_weight k) (some o)) p)).1 fun y q => by
      rw [aeval_evaluation_formula]; simpa using z y q)
    rw [show optionEquivLeft ℂ _ (aeval (fun o => X (some o)) P) = Polynomial.C P from DFunLike.congr_fun (algHom_ext
      (f := (optionEquivLeft ℂ _).toAlgHom.comp (aeval _)) (g := Polynomial.CAlgHom) (by simp)) P] at this
    exact Polynomial.C_eq_zero.1 (by_contra fun q => m.mon.not_dvd_of_natDegree_lt q (by simpa [m.deg] using m.pos) this)
  have s0 : s y 0 ≠ 0 := fun q => X_ne_zero 0 (i 1 _ (isHomogeneous_X ℂ 0) (by simpa using v.2 (X (some 0)) (by simpa)))
  have v' := v.bounded_div_instance (X (some 0)) X (option_degree_weight k) (by simpa) (Y' := {x ∈ Y | s x 0 ≠ 0}) (ω' := fun x o => o.elim (a x / s x 0 ^ k) (Fin.cons 1 (ratio_sequence (s x))))
    ⟨v.1, s0⟩ fun x q => ⟨q.1, by simpa using q.2, by rintro (_ | o); swap; cases o using Fin.cases; all_goals simp [ratio_sequence, q.2]⟩
  have ev : ∀ {σ : Type} (x : σ → ℂ) (R : MvPolynomial σ algebraic_closure_Q_in_C), eval x (map algebraic_closure_Q_in_C.subtype R) = aeval x R := fun x R => eval_map _ _ _
  refine ⟨s0, algebraicIndependent_iff.2 fun R r => map_injective _ algebraic_closure_Q_in_C.subtype_injective ((affine_substitution i _ fun x q q' => ?_).trans (map_zero _).symm),
    fun t => ?_⟩
  · have := v'.2 (rename (some ∘ Fin.succ) R) (by rw [aeval_rename]; exact r) x ⟨q, q'⟩
    rw [aeval_rename] at this
    exact (ev _ R).trans this
  have := v'.closure_implies_universe_membership (some ∘ Fin.succ) (fun F z => affine_substitution i F fun x q q' => z x ⟨q, q'⟩) (fun o => eval_transfer_via_ring_homomorphism (x := ratio_sequence (s y)) (by
      rcases o with _ | o
      · exact t
      cases o using Fin.cases
      exacts [isIntegral_one, isIntegral_algebraMap (R := main_structure_holds _) (x := ⟨_, SetLike.le_def.1 le_sup_right (Subfield.subset_closure ⟨_, rfl⟩)⟩)])) H
    fun x q => weighted_homogeneous_vanishes_on_zero_set m.hom ((h _ H m.hom).2 dvd_rfl) fun P z => z _ ⟨x, q.1, (s x 0)⁻¹, funext (by
      rintro (_ | o); swap; cases o using Fin.cases; all_goals simp [ratio_sequence, q.2, div_eq_inv_mul])⟩
  rw [← rename_id_apply H] at this
  obtain ⟨R, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := desc' this _ (m.top.2.trans_ne one_ne_zero) Function.injective_id
  have g := support_subset_preserves_weighted_homogeneity m ((support_map_subset algebraic_closure_Q_in_C.subtype R).trans r1) (by rw [coeff_map, r2, map_one])
  have c : ∀ i μ, ((optionEquivLeft ℂ _ (map algebraic_closure_Q_in_C.subtype R)).coeff i).coeff μ ∈ algebraic_closure_Q_in_C := fun i μ => by
    rw [optionEquivLeft_coeff_coeff, coeff_map]; exact Subtype.prop _
  have z := (opt (Fin.cons 1 (ratio_sequence (s y))) (a y / s y 0 ^ k) _).trans ((ev _ R).trans minimum_exponential_sum_implies_zero_derivative)
  refine ⟨(submodule_span_and_algebraicity.theta3_eq_iff_orbit _ _ _).2 ⟨_, (g.mon.map (eval (Fin.cons 1 (ratio_sequence (s y))))).ne_zero, Polynomial.natDegree_map_le.trans
    (g.deg.trans_le (by nlinarith)), fun i => ?_, (Polynomial.eval_map _ _).trans z⟩, _, g.mon, fun i => ⟨g.deg ▸ g.co i, c i⟩, fun _ _ => z⟩
  have := submodule_span_and_algebraicity.eval_in_V_pow (Fin.cons 1 (ratio_sequence (s y))) Q _ ((g.co i).totalDegree_le.trans (le_trans (by gcongr <;> omega) l)) (c i)
  rwa [submodule_span_and_algebraicity.V, Fin.range_cons, Set.insert_eq_of_mem (Set.mem_insert _ _), ← Polynomial.coeff_map] at this
theorem main_implies_auxiliary_integral_condition : main_implies_auxiliary := fun lie_main_result n => ⟨1 + n ^ 2 + n + n * n + 1, fun D r M w z Δ hn hM E A M' k a y proper_subgroup_existence M0 d f v => by
  obtain ⟨β, hβ⟩ := (lie_main_result D).1
  obtain ⟨cd, c⟩ := ex lie_main_result hβ
  have S : automorphic_data_structure_automorphic_equivariance_bounds M' w z (option_degree_weight k) (fun y (o : Option _) => o.elim (a y) (z y)) some := ⟨fun o => by
    cases o; exacts [f, (mul_one w).symm ▸ bound_monotone_in_modulus (E.theta_specialization _) d], fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨m, l, H, h1, -, h2, -⟩ := c.base_case_zero_index E S (degree_2 E M0 E.pos.2.2.2.1 S.theta_specialization le_rfl) (subalgebra_containment E M0 S proper_subgroup_existence) (k := k) (isWeightedHomogeneous_X ℂ _ none)
  refine bounded_field_operations_property_holds h1 (by simpa only [eval_X, Option.elim_none] using h2) v ((Nat.mul_le_mul_right _ l).trans ?_)
  have h1 : derivation_as_end D ≤ n := (Nat.div_le_self _ _).trans ((Matrix.rank_le_width _).trans hn)
  have h2 := E.pos.2.2.2.2
  generalize derivation_as_end D = e at h1 ⊢
  have p : ∀ {a i j}, a ≤ Δ + M' + k + 2 → i ≤ j → a ^ i ≤ (Δ + M' + k + 2) ^ j := fun a b =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  simp only [pow_add, pow_one, pow_mul]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (p (by omega) (by gcongr))) (p (by omega) h1))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (p (by omega) h1)) _))) (by omega)⟩

end almost_complex_lattice_automorphic.smoothness_elimination_density.H.F
