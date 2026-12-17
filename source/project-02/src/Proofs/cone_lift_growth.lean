import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

private theorem aeval_option_elim_eq_eval2_cone_fundamental_theory {σ S : Type} [CommRing S] (t : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x t) R = (optionEquivLeft ℤ σ R).eval₂ (aeval t).toRingHom x := by
  have h : (aeval (fun o : Option σ => o.elim x t)).toRingHom =
      (Polynomial.eval₂RingHom (aeval t).toRingHom x).comp
        (optionEquivLeft ℤ σ).toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (_ | i) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  simpa using RingHom.congr_fun h R

private theorem option_equiv_pderiv_none {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with _ | i <;>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_none, optionEquivLeft_X_some,
        Polynomial.derivative_mul] <;> ring

private theorem lift_growth_lower_bound_height_bound_implication_chain {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem iterate_grow_fun_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    have := lift_growth_lower_bound_height_bound_implication_chain hG (G^[k] b)
    omega

private theorem two_mul_two_a_plus_one_le_pow (a : ℕ) : 2 * (2 * a + 1) ≤ (a + 2) ^ (a + 2) :=
  calc 2 * (2 * a + 1) ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem main_cone_theorem_lift_preserves_over_triviality : cone_lift_preserves_over_triviality := by
  intro bounded_integral_power_and_root G G' hlift hsize hgen complex_sign_to_zmod2 s n X F E _ _ _ _ z v over_field h_cyclotomic hint
  obtain ⟨cone_satisfaction, hG'⟩ := hlift
  obtain ⟨hnS, tau_fixes_f, r, w, weighted_monomial_function, h_approx_bound_14, hadj⟩ := over_field
  have mono : ∀ {g g' : ℕ} {x : X.K}, g ≤ g' → bounded_dependence_with_constant g X.τ x → bounded_dependence_with_constant g' X.τ x := by
    rintro g g' x hg ⟨H, hH, hb, he⟩
    exact ⟨H, hH, (bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) g g' H 0).1 hg hb, he⟩
  have lifted_polynomial : ∀ {e : ℕ}, e ≤ G' s → X.good_hypothesis z e := fun he f hf => h_cyclotomic f (mono he hf)
  set a := G s with ha
  have hsa : s + 2 ≤ a := lift_growth_lower_bound_height_bound_implication_chain cone_satisfaction s
  have h_sum_le_tower : 2 * (2 * a + 1) ≤ G a := (two_mul_two_a_plus_one_le_pow a).trans (cone_satisfaction.2 a)
  have h_implication_3 : G (G (G a)) ≤ G' s := by
    have h := iterate_grow_fun_monotone cone_satisfaction s (show 4 ≤ 99 by norm_num)
    exact h.trans (hG' s)
  have field_descent_to_valuation : G (G (2 * (2 * a + 1))) ≤ G' s := (cone_satisfaction.1 (cone_satisfaction.1 h_sum_le_tower)).trans h_implication_3
  have w_analytic_at : G a ≤ G' s := (cone_satisfaction.1 ((by have := lift_growth_lower_bound_height_bound_implication_chain cone_satisfaction a; omega : a ≤ G a).trans
    (by have := lift_growth_lower_bound_height_bound_implication_chain cone_satisfaction (G a); omega))).trans h_implication_3
  set S := G (2 * (2 * a + 1)) with hS
  have h_s_upper_bound : S ≤ G' s := (by have := lift_growth_lower_bound_height_bound_implication_chain cone_satisfaction S; omega : S ≤ G S).trans field_descent_to_valuation
  have haS : a ≤ S := by have := lift_growth_lower_bound_height_bound_implication_chain cone_satisfaction (2 * (2 * a + 1)); omega
  let B : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hτ : ∀ l, bounded_dependence_with_constant 2 X.τ (X.τ l) := by
    intro l
    have hL := bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))
    have hL' := bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0
    refine ⟨MvPolynomial.X none - MvPolynomial.X (some l),
      sub_ne_zero.mpr fun h => by simpa using MvPolynomial.X_injective (σ := Option (Fin n)) (R := ℤ) h, ?_, by simp⟩
    rw [sub_eq_add_neg]
    exact hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL'.2.2.2.2.1 (hL.2.2.1 (some l)))
  have hB1 : ∀ (σ : Type) (g : ℕ), bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := fun σ g => by
    simpa using (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨y, W, ⟨h_int_structure, cont_diff_at, zero_le_w_mul_d, hyg⟩, h_bound_99, unique_derivation_implies_homogeneous_irreducibility⟩ :=
    hgen s X.K n X.τ ⟨X.basis.1, hnS, r, weighted_monomial_function.1, w, weighted_monomial_function.2, h_approx_bound_14⟩
  choose b hb using fun l => RingHom.mem_range.mp (tau_fixes_f l)
  obtain ⟨-, hinv, h_closed_bound⟩ := complex_sign_to_zmod2 S n X E z (by omega) (lifted_polynomial field_descent_to_valuation)
  have h_dependence : ∀ o, bounded_dependence_with_constant S X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono haS unique_derivation_implies_homogeneous_irreducibility
    · exact mono (by omega) (hτ l)
  obtain ⟨coefficients_realizable_as_mvpolynomials, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h_closed_bound (Option (Fin n)) (fun o => o.elim y X.τ) h_dependence
  obtain ⟨h_mono_6, -⟩ := h_closed_bound (Fin n) X.τ fun l => mono (by omega) (hτ l)
  have z_comp_eq : (z.val ∘ fun o : Option (Fin n) => o.elim y X.τ) =
      fun o : Option (Fin n) => o.elim (z.val y) (z.val ∘ X.τ) := by
    funext o; cases o <;> rfl
  have hspec : ∀ Q : MvPolynomial (Option (Fin n)) ℤ,
      z.val ((optionEquivLeft ℤ (Fin n) Q).eval₂ (aeval X.τ).toRingHom y) =
        ((optionEquivLeft ℤ (Fin n) Q).map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) := by
    intro Q
    rw [Polynomial.eval_map, ← aeval_option_elim_eq_eval2_cone_fundamental_theory, ← aeval_option_elim_eq_eval2_cone_fundamental_theory, (coefficients_realizable_as_mvpolynomials Q).1, z_comp_eq]
  have norm_nonneg_z : z.val 0 = 0 := by
    have h0 : (0 : X.K) ∈ z.A := z.A.zero_mem
    simp only [ring_hom_data.val, h0, ↓reduceDIte]
    exact map_zero z.φ
  set R := (optionEquivLeft ℤ (Fin n)).symm W with hR
  have h_intro_var_34 : optionEquivLeft ℤ (Fin n) R = W := by simp [hR]
  have h_deriv_eq_4 : optionEquivLeft ℤ (Fin n) (pderiv none R) = W.derivative := by
    rw [option_equiv_pderiv_none, h_intro_var_34]
  have h_b_le_c_n : bounded_height_number_field_structure (2 * a + 1) R :=
    (bounded_poly_closure_properties_holds (Fin n) (Fin n) a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R (h_intro_var_34 ▸ h_bound_99)
  have h_bounded_height_11 : bounded_height_number_field_structure (2 * (2 * a + 1)) (pderiv none R) :=
    (bounded_poly_closure_properties_holds (Option (Fin n)) (Fin n) (2 * a + 1) 0 R 0).2.2.2.2.2.2.2.2.1 h_b_le_c_n none
  have hd : aeval (fun o : Option (Fin n) => o.elim y X.τ) (pderiv none R) =
      eval_poly_at_point_lift_preservation_main_theorems X.τ y W.derivative := by
    rw [aeval_option_elim_eq_eval2_cone_fundamental_theory, h_deriv_eq_4]; rfl
  have bounded_dependence_16 : ∀ o, bounded_dependence_with_constant (2 * (2 * a + 1)) X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono (by omega) unique_derivation_implies_homogeneous_irreducibility
    · exact mono (by omega) (hτ l)
  have h_sum_in_span : bounded_dependence_with_constant S X.τ (eval_poly_at_point_lift_preservation_main_theorems X.τ y W.derivative) :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ bounded_dependence_16
      ⟨pderiv none R, 1, h_bounded_height_11, hB1 _ _, by simp, by rw [hd, map_one, one_mul]⟩
  have h_substitute_boundary_2 : bounded_dependence_with_constant S X.τ (eval_poly_at_point_lift_preservation_main_theorems X.τ y W.derivative)⁻¹ :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ bounded_dependence_16
      ⟨1, pderiv none R, hB1 _ _, h_bounded_height_11, by rw [hd]; exact zero_le_w_mul_d, by rw [hd, mul_inv_cancel₀ zero_le_w_mul_d, map_one]⟩
  obtain ⟨inv_witness, h_inv_result⟩ := hinv _ zero_le_w_mul_d h_sum_in_span
  have h_val_lt_one_12 : v (z.val (eval_poly_at_point_lift_preservation_main_theorems X.τ y W.derivative)) = 1 := by
    have h1 := hint _ (mono h_s_upper_bound h_sum_in_span)
    have h2 := hint _ (mono h_s_upper_bound h_substitute_boundary_2)
    rw [h_inv_result, map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (NumberField.FinitePlace.pos_iff.mpr inv_witness)).mp h2)
  have hcoeff : ∀ i, (W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i ∈ IntermediateField.adjoin F (∅ : Set E) ∧
      v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    refine ⟨?_, ?_⟩
    · have alg_indep_result : z.val ∘ X.τ = algebraMap F E ∘ b := funext fun l => (hb l).symm
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [alg_indep_result, MvPolynomial.aeval_algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ _
    · have hc : bounded_dependence_with_constant (G a) X.τ (aeval X.τ (W.coeff i)) :=
        (hsize.2.1 B a (Fin n)).1 _ _ (fun l => mono (by omega) (hτ l))
          ⟨W.coeff i, 1, h_bound_99.2 i, hB1 _ _, by simp, by simp⟩
      have := hint _ (mono w_analytic_at hc)
      simpa [(h_mono_6 (W.coeff i)).1] using this
  have heval : (W.map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) = 0 := by
    rw [← h_intro_var_34, ← hspec R, h_intro_var_34]
    exact (congrArg z.val cont_diff_at).trans norm_nonneg_z
  have hderiv : v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).derivative.eval (z.val y)) = 1 := by
    rw [Polynomial.derivative_map, ← h_deriv_eq_4, ← hspec, h_deriv_eq_4]
    exact h_val_lt_one_12
  have h_place_factors : place_factors_through_base F v (∅ : Set E) := by
    intro x hx
    rw [IntermediateField.adjoin_empty] at hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨c, rfl⟩
  have h_surj_9 := bounded_integral_power_and_root F E v ∅ (z.val y) _ h_place_factors (h_int_structure.map _) hcoeff heval hderiv
  rw [LawfulSingleton.insert_empty_eq] at h_surj_9
  have htop : IntermediateField.adjoin F {z.val y} = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hmem := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (by simp; omega) (w j) (by rw [hyg]; trivial) (mono (by omega) (weighted_monomial_function.2 j))
    refine (Subfield.closure_le (t := (IntermediateField.adjoin F {z.val y}).toSubfield)).mpr ?_ hmem
    rintro _ ⟨(_ | l), rfl⟩
    · exact IntermediateField.subset_adjoin F _ rfl
    · show z.val (X.τ l) ∈ _
      rw [← hb l]
      exact IntermediateField.algebraMap_mem _ (b l)
  intro x _
  exact h_surj_9 x (htop ▸ trivial)

end bounded_height_framework.height_bound_conjectures_2.Cone
