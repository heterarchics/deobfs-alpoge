import Proofs.symmetric_form_smul
import Proofs.integral_extension_degree
import Proofs.nonsingular_submatrix_existence
import Proofs.theta_series_deformation
import Proofs.lattice_analytic_vanishing

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K MvPolynomial

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : abelian_variety_data g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

private theorem theta_structure_matrix_quadratic_forms.free_extension_exists [Fintype ι] (h : theta_structure_matrix_quadratic_forms f Λ) (hp : homogeneous_vanishing_height.noetherian_property_homogeneous_vanishing_height f) :
    ∃ e : Option (Fin g) → ι, ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ z, eval (f z ∘ e) Q = 0) → Q = 0 := by
  refine homogeneous_vanishing_height.free_extension_exists (fun z => Matrix.of fun b j => j.elim (f z b) fun i => fderiv ℂ f z (Pi.single i 1) b) hp
    (fun n Q hQ Q₀ z j => ?_) fun z => full_rank_matrix_has_nonsingular_submatrix fun v ratio_le_sum_cross => ?_
  · obtain _ | i := j
    · have e := deriv_eval_mvPoly_zero (x := fun s : ℝ => (1 + s : ℂ) • f z) (x' := f z) (t := 0)
        (fun b => by simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const (f z b)) Q
      simp only [eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ, Q₀, mul_zero] at e
      simpa using e.unique (hasDerivAt_const _ _)
    · have d := has_deriv_at_complex_shift_complex_exponential_fundamentals h.differentiable z 0 (Pi.single i 1)
      rw [← Complex.ofReal_zero] at d
      have e := deriv_eval_mvPoly_zero (fun b => (hasDerivAt_pi.1 d b).comp_ofReal) Q
      simp only [Q₀] at e
      simpa using e.unique (hasDerivAt_const _ _)
  · have hb : v none • f z + fderiv ℂ f z (fun i => v (some i)) = 0 := by
      rw [← ratio_le_sum_cross, ← Finset.univ_sum_single fun i => v (some i), map_sum]
      funext b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply, Option.elim, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (f z b)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_one (v (some i)), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    have h1 := h.fderiv_condition z _ (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hb)
    rw [h1, map_zero, add_zero] at hb
    funext j
    obtain _ | i := j
    · exact (smul_eq_zero.1 hb).resolve_right (h.ne_zero z)
    · exact congrFun h1 i

private theorem abelian_variety_data.entropy_axioms_full.eval_equivalence_under_linear_map [Fintype ι] (h : X.entropy_axioms_full ψ f Λ) {κ : Type}
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    (∀ z, eval (L (f z)) Q = 0) ↔ ∀ x, eval (L fun i => ψ i x) Q = 0 := by
  obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
  have e : ∀ a, eval (L (f (P a))) Q = 0 ↔ eval (L fun i => ψ i (16 • a)) Q = 0 := fun a => by
    obtain ⟨c, c₀, hc⟩ := h.value a
    rw [hP, hc, map_smul, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ, mul_eq_zero_iff_left (pow_ne_zero n c₀)]
  refine ⟨fun H x => ?_, fun H z => ?_⟩
  · have := (e ((16 : ℝ)⁻¹ • x)).1 (H _)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num)] at this
  · obtain ⟨a, rfl⟩ := P.surjective z
    exact (e a).2 (H _)

private theorem abelian_variety_data.theta_span_condition_theta_galois_modular.modular_form_even_weight [Fintype ι] (s : X.theta_span_condition_theta_galois_modular ψ) {κ : Type} (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    periodic_eigenform_structure (16 * k) X.Ω n fun x => eval (L fun i => ψ i x) Q := by
  classical
  refine periodic_eigenform_structure.eval (w := 1) (fun v => ?_) hQ
  have e : (fun x => L (fun i => ψ i x) v) = ∑ i, (fun _ => L (fun j => if i = j then 1 else 0) v) * ψ i := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => periodic_eigenform_structure.add) periodic_eigenform_structure.zero_2 fun i _ =>
    (periodic_eigenform_structure.const _).mul (s.isTheta i).modular_form_even_weight

theorem abelian_variety_data.entropy_axioms_full.zmodq_module_extension [Fintype ι] (h : X.entropy_axioms_full ψ f Λ) (s : X.theta_span_condition_theta_galois_modular ψ) {y : ι → ℂ} (y₀ : y ≠ 0)
    (off : ∀ z (c : ℂ), y ≠ c • f z) : ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) ∧
      (∀ x, eval (fun i => ψ i x) Q = 0) ∧ eval y Q ≠ 0 := by
  have N₀ : 16 * k ≠ 0 := mul_ne_zero (by norm_num) X.ne_zero
  have hN : Even (16 * k) := Even.mul_right (by norm_num) k
  have T : group_action_lifting.T.T_analytic_structure (RingHom.id ℂ) Λ f := ⟨h.embeds.differentiable, h.embeds.ne_zero, h.embeds.fibre,
    h.embeds.fderiv_condition, h.embeds.compact, fun z _ _ _ => ⟨1, f z, (one_smul _ _).symm⟩⟩
  obtain ⟨P, d, hP, zero, ne⟩ : ∃ (P : MvPolynomial ι ℂ) (d : ℕ), P.IsHomogeneous d ∧ (∀ z, eval (f z) P = 0) ∧
      eval y P ≠ 0 := by
    by_contra! H
    obtain ⟨z, c, hz⟩ := T.implies_alg_closed y₀ H
    exact off z c hz
  obtain ⟨e, free⟩ := h.embeds.free_extension_exists fun τ _ H hH => by
    have := Fintype.ofFinite τ
    choose n hn using fun t => (hH t).1
    have h_apply_14 : (∏ t, H t).IsHomogeneous (∑ t, n t) := IsHomogeneous.prod _ _ _ fun t _ => hn t
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (periodic_eigenform_structure.weighted_homogeneous_prod_nonvanishing X.symm_implies Finset.univ
      (fun t _ => s.modular_form_even_weight LinearMap.id (hn t)) fun t _ => Function.ne_iff.2
        (not_forall.1 fun H₀ => not_forall.2 (hH t).2 ((h.eval_equivalence_under_linear_map LinearMap.id (hn t)).2 H₀)))
    obtain ⟨z, hz⟩ := not_forall.1 fun H₀ => hx (by simpa using (h.eval_equivalence_under_linear_map LinearMap.id h_apply_14).1 H₀ x)
    rw [map_prod] at hz
    exact ⟨z, fun t => Finset.prod_ne_zero_iff.1 hz t (Finset.mem_univ t)⟩
  obtain ⟨Q, hQ, Q₀, Q₁⟩ := homogeneous_nonvanishing_existence (p := f) (r := tower_exponent_bound_matrix_quadratic_forms g (16 * k)) 0 (fun Q Q' H => by
    by_contra! H'
    obtain ⟨z, _, c, _, _, hz⟩ := T.join_adjoin_refinement H'.1 H'.2
    exact hz (H z c)) free (fun L => by
    obtain ⟨R, hR, hi⟩ := homogeneous_vanishing_height.linear_independent_homogeneous_option_polynomials (κ := Option (Fin g)) (((g + 1) * (16 * k) ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at hR
    obtain ⟨Q, Q₀, hQ, Q₁⟩ := homogeneous_vanishing_height.dependent_eval_yields_common_vanishing_polynomial (fun x => L fun i => ψ i x) hR hi fun hi => by
      have e := periodic_eigenform_structure.nat_exp_growth_bound X.symm_implies hN N₀ (by positivity) (fun u => s.modular_form_even_weight L (hR u)) hi
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
        mul_pow _ (_ ^ g), ← pow_succ'] at e
      exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)
    exact ⟨Q, Q₀, hQ, (h.eval_equivalence_under_linear_map L hQ).2 Q₁⟩) hP zero ne
  exact ⟨Q, hQ, (h.eval_equivalence_under_linear_map LinearMap.id hQ).1 Q₀, Q₁⟩

end matrix_quadratic_forms_2
