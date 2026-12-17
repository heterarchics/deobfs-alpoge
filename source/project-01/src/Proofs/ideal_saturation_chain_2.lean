import Proofs.bounded_height_framework_2
import Proofs.valuation_embedding_norm_bound
set_option autoImplicit false

noncomputable section
open MvPolynomial bounded_height_framework_2 bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation
namespace ideal_saturation_main_theorems

theorem chain_of_implications_derivation_frame_existence : matrix_shift_integrality → bounded_ratio_of_polynomial_evaluations → derivation_frame_existence.auxiliary_derivations_analytic_property → analytic_log_convexity_condition → derivation_frame_existence.equiv_structure → derivation_frame_existence.bounded_solvability_iteration →
    valuation_bound_with_derivations_derivation_frame_existence := by
  intro partial_in_weierstrass mollified_bound approx_eq_base_case term_ulpycd h_triangle_ineq sys k E J _ _ _ _ _ p A _ τ δ W κ _ a b p0 fg tb du ex pos hb
  have := (algebraMap k ℂ).charZero
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨1, 1, one_pos, one_ne_zero, fun _ _ _ j => isEmptyElim j⟩
  have := (Subalgebra.fg_iff_finiteType A).1 fg
  obtain ⟨q, z, Y, T, z0, gen, hx, up, back⟩ := sys k E J p A τ κ a b fg fun j => ⟨(hb j).1, by_contra fun n => by
    obtain ⟨φ, h⟩ := derivation_frame_existence.final_height_dichotomy.evaluation_2 (k := k) (hb j).1
    obtain ⟨B, l⟩ := (hb j).2
    have e : ∀ β, a j β = 0 := fun β => not_not.1 fun r => n ⟨β, r⟩
    exact ((l φ).trans_eq (by simp [e])).not_gt (mul_pos (pos.1 φ) (pow_pos (norm_pos_iff.2 h) 2))⟩
  have term_one_x : (z 0 : E) ≠ 0 := fun e => z0 (Subtype.ext e)
  have spec_condition_a : (T 0 : E) ≠ 0 := fun e => Y.x_ne 0 (by rw [hx, e, div_zero])
  obtain ⟨ζ, sp, obtain_laurent, h_weierstrass_point, dom⟩ := partial_in_weierstrass k E _ p (fun i => (z i : E)) 0 ⟨_, tb⟩ term_one_x gen
  obtain ⟨ξ, h_trans_basis, cs⟩ : ∃ ξ : Fin p → E, IsTranscendenceBasis k ξ ∧ ∀ j, (Fin.cons 1 ξ : Fin (p + 1) → E) j = ζ j / ζ 0 := ⟨_, h_weierstrass_point, derivation_frame_existence.final_height_dichotomy.primrec_fin_cons obtain_laurent⟩
  obtain ⟨B, hB⟩ := up W (fun φ => (pos.1 φ).le) fun j => (hb j).2
  obtain ⟨t, Δ, Z, R, h, ev, val_compatibility, hu, aeval_homogeneous_scaling_independence_valuation, sh⟩ := approx_eq_base_case k E _ p A τ δ ξ
    (Sum.elim Y.x (Sum.elim (fun i => (z i : E) / ζ 0) ![(ζ 0)⁻¹, ζ 0 / T 0])) ⟨Y⟩ fg tb du ex h_trans_basis
  choose mem S hS using hu
  have case_q_with_bool_or_opaque : ∀ P : MvPolynomial (Fin p) k, eval_mv_poly_at_transcendence_basis ξ t (Polynomial.C P) = aeval ξ P := fun P => Polynomial.eval₂_C _ _
  have inverse_twelve_k_sq : ∀ (P : MvPolynomial (Fin p) k) y, ring_hom_from_pq (map_polynomial_to_complex (Polynomial.C P)) y = eval y.1 (map (algebraMap k ℂ) P) := fun P y => by
    rw [map_polynomial_to_complex, Polynomial.map_C, ring_hom_from_pq, Polynomial.eval₂_C]
  have key : ∀ (F : Polynomial (MvPolynomial (Fin p) k)) (r : R), eval_mv_poly_at_transcendence_basis ξ t F = aeval ξ Δ * (r : E) →
      ∀ y ∈ Z.matrix_factorization_consequence, ring_hom_from_pq (map_polynomial_to_complex F) y = eval y.1 Z.field_sum_sq_bound * ev y r := fun F r e y m => by
    obtain ⟨_, e1⟩ := aeval_homogeneous_scaling_independence_valuation F
    obtain ⟨_, e2⟩ := aeval_homogeneous_scaling_independence_valuation (Polynomial.C Δ)
    rw [← e1 y m, val_compatibility.1, ← inverse_twelve_k_sq, ← e2 y m, ← map_mul]
    exact congrArg (ev y) (Subtype.ext (e.trans (congrArg (· * (r : E)) (case_q_with_bool_or_opaque Δ).symm)))
  obtain ⟨Q, elliptic_curve_axioms, hQ⟩ : ∃ Q : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k), Q 0 = Polynomial.C Δ ∧ ∀ b, eval_mv_poly_at_transcendence_basis ξ t (Q b) = aeval ξ Δ * Y.x b :=
    ⟨Fin.cons (Polynomial.C Δ) fun i => S (.inl i.succ), rfl, Fin.cases (by rw [Y.x_zero, mul_one]; exact case_q_with_bool_or_opaque Δ) fun i => hS (.inl i.succ)⟩
  obtain ⟨G, g1, g2⟩ : ∃ G : Fin (p + 1) → MvPolynomial (Fin p) k, (∀ j, aeval ξ (G j) = ζ j / ζ 0) ∧
      ∀ (y : Fin p → ℂ) j, eval y (map (algebraMap k ℂ) (G j)) = (Fin.cons 1 y : Fin (p + 1) → ℂ) j :=
    ⟨Fin.cons 1 X, fun j => by rw [← cs]; refine Fin.cases ?_ (fun i => ?_) j <;> simp, fun y j => by refine Fin.cases ?_ (fun i => ?_) j <;> simp⟩
  obtain ⟨c, hc⟩ : ∃ c : R, (c : E) = (ζ 0)⁻¹ := ⟨⟨_, mem (.inr (.inr 0))⟩, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : R, (c' : E) = ζ 0 / T 0 := ⟨⟨_, mem (.inr (.inr 1))⟩, rfl⟩
  obtain ⟨x, quadratic_form_value_digit_decomposition_quadratic_forms⟩ : ∃ x : Fin (Y.M + 1) → R, ∀ b, (x b : E) = Y.x b := ⟨fun b => ⟨_, mem (.inl b)⟩, fun _ => rfl⟩
  let ι := Subalgebra.inclusion h
  have g_at_base : ∀ y, ev y (ι (T 0) * c) ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (b := ev y c') (by
    rw [← map_mul, show ι (T 0) * c * c' = 1 from Subtype.ext (by
      show (T 0 : E) * c * c' = 1
      rw [hc, hc']
      field_simp), map_one])
  choose D hD using fun i => mollified_bound k E _ p ξ t Δ Z (S (.inr (.inl i))) (fun j => Polynomial.C (Δ * G j)) val_compatibility fun O o => (dom i O o).imp fun j l => by
    have e : eval_mv_poly_at_transcendence_basis ξ t (Polynomial.C (Δ * G j)) = aeval ξ Δ * (ζ j / ζ 0) := by rw [case_q_with_bool_or_opaque, map_mul, g1]
    show O.valuation (eval_mv_poly_at_transcendence_basis ξ t (S _)) ≤ O.valuation (eval_mv_poly_at_transcendence_basis ξ t (Polynomial.C (Δ * G j)))
    rw [hS, e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    show O.valuation ((z i : E) / ζ 0) ≤ _
    rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul]
    exact mul_le_mul' l le_rfl
  obtain ⟨m, s, s0, sec⟩ := h_triangle_ineq k E p Y ξ t Δ Z Q (fun y => Real.log (W ((ev y).comp ι) * ‖ev y (ι (T 0) * c)‖ ^ 2)) (|B| * ∑ i, D i) p0 h_trans_basis val_compatibility elliptic_curve_axioms hQ
    (fun U σ u => by
      obtain ⟨and_of_pred, V, -, hV⟩ := sh U σ u
      exact term_ulpycd k A p δ W U (fun y => (ev (y, σ y)).comp ι) (fun y => ev (y, σ y) (ι (T 0) * c)) V p0 pos u.1 (fun a => and_of_pred (ι a)) (and_of_pred _)
        fun y m => ⟨g_at_base _, hV y m⟩) fun y m => by
      have r : Z.boltzmann_factor (fun b => map_polynomial_to_complex (Q b)) 1 y = fun b => ev y (x b) := funext fun b => by
        show ring_hom_from_pq (map_polynomial_to_complex (Q b)) y / eval y.1 Z.field_sum_sq_bound ^ 1 = _
        rw [key _ (x b) ((hQ b).trans (by rw [quadratic_form_value_digit_decomposition_quadratic_forms])) y m, pow_one, mul_div_cancel_left₀ _ m.2]
      rw [r]
      refine derivation_frame_existence.final_height_dichotomy.bound (o := 0) (c := ev y c) (x := fun b => ev y (x b)) (X := fun b => ev y (ι (T b))) (z := fun i => ev y (ι (z i))) (pos.1 _) (g_at_base y)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ (fun b => ?_) (hB ((ev y).comp ι)) fun i => derivation_frame_existence.final_height_dichotomy.map_gl_mul_inv (ξ := y.1) m.2 ?_
      · show ev y (x 0) ≠ 0
        rw [show x 0 = 1 from Subtype.ext ((quadratic_form_value_digit_decomposition_quadratic_forms 0).trans Y.x_zero), map_one]
        exact one_ne_zero
      · show _ * ev y (x b) = ev y (ι (T b)) * _
        rw [← map_mul, ← map_mul]
        refine congrArg (ev y) (Subtype.ext ?_)
        show (T 0 : E) * c * x b = T b * c
        rw [quadratic_form_value_digit_decomposition_quadratic_forms, hx]
        field_simp
      · have := hD i y m
        rw [key _ (ι (z i) * c) ((hS _).trans (by
          show _ * ((z i : E) / ζ 0) = _ * ((z i : E) * c)
          rw [hc, div_eq_mul_inv])) y m] at this
        simp only [squared_norm_vector, inverse_twelve_k_sq] at this
        simp only [map_mul, g2, ← val_compatibility.1] at this
        exact this
  refine ⟨m + 1, s * ζ 0 ^ m / (T 0 : E) ^ (m + 1) * z 0, m.succ_pos,
    mul_ne_zero (div_ne_zero (mul_ne_zero s0 (pow_ne_zero _ obtain_laurent)) (pow_ne_zero _ spec_condition_a)) term_one_x, fun O o => back O m _ fun i => ?_⟩
  obtain ⟨i', l⟩ := derivation_frame_existence.final_height_dichotomy.matrix_image O o fun i => (z i : E)
  obtain ⟨j, n⟩ := sec i O o
  have n' : O.valuation (s * Y.x i ^ (m + 1)) ≤ O.valuation ((ζ j / ζ 0) ^ m) := by rw [← cs]; exact n
  refine ⟨i', le_trans ?_ (pow_le_pow_left' (l _ (sp j)) m)⟩
  rw [← map_pow, show s * ζ 0 ^ m / (T 0 : E) ^ (m + 1) * (T i : E) ^ (m + 1) = ζ 0 ^ m * (s * Y.x i ^ (m + 1)) by rw [hx, div_pow]; ring,
    show ζ j ^ m = ζ 0 ^ m * (ζ j / ζ 0) ^ m by rw [div_pow]; field_simp, map_mul, map_mul _ (ζ 0 ^ m)]
  exact mul_le_mul' le_rfl n'

end ideal_saturation_main_theorems
