import Proofs.symplectic_pairing_kernel
import Proofs.lattice_congruence_mod
import Proofs.gauss_sum_kahler_potential

section

open multivariate_polynomial_homogeneous.galois_evaluation_ideal_2 multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open MvPolynomial

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : abelian_data g k C Γ}
  {F F' F'' G G' : phase_space_pair (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → phase_space_pair (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

private theorem theta_structure_matrix_quadratic_forms.existence_free_composition_map [Fintype ι] (h : theta_structure_matrix_quadratic_forms f Λ) (hp : homogeneous_vanishing_height.noetherian_property_homogeneous_vanishing_height f) :
    ∃ e : Option (Fin g) → ι, ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ z, eval (f z ∘ e) Q = 0) → Q = 0 := by
  refine homogeneous_vanishing_height.existence_free_composition_map (fun z => Matrix.of fun b j => j.elim (f z b) fun i =>
    fderiv ℂ f z (Pi.single i 1) b) hp
    (fun n Q hQ Q₀ z j => ?_) fun z => injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination fun v boolean_component_weight => ?_
  · obtain _ | i := j
    · have e := deriv_eval_mvPoly_zero (x := fun s : ℝ => (1 + s : ℂ) • f z) (x' := f z) (t := 0)
        (fun b => by simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const (f
          z b)) Q
      simp only [eval_homogeneous_smul_matrix_quadratic_forms hQ, Q₀, mul_zero] at e
      simpa using e.unique (hasDerivAt_const _ _)
    · have d := has_deriv_at_complex_shift_gaussian_sum_identities h.differentiable z 0 (Pi.single i 1)
      rw [← Complex.ofReal_zero] at d
      have e := deriv_eval_mvPoly_zero (fun b => (hasDerivAt_pi.1 d b).comp_ofReal) Q
      simp only [Q₀] at e
      simpa using e.unique (hasDerivAt_const _ _)
  · have hb : v none • f z + fderiv ℂ f z (fun i => v (some i)) = 0 := by
      rw [← boolean_component_weight, ← Finset.univ_sum_single fun i => v (some i), map_sum]
      funext b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply, Option.elim,
        Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (f z b)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_one (v (some i)), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    have h1 := h.fderiv_condition z _ (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hb)
    rw [h1, map_zero, add_zero] at hb
    funext j
    obtain _ | i := j
    · exact (smul_eq_zero.1 hb).resolve_right (h.ne_zero z)
    · exact congrFun h1 i

private theorem abelian_data.entropy_axioms_full.eval_composition_equiv [Fintype ι] (h : X.entropy_axioms_full ψ f Λ) {κ : Type}
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    (∀ z, eval (L (f z)) Q = 0) ↔ ∀ x, eval (L fun i => ψ i x) Q = 0 := by
  obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
  have e : ∀ a, eval (L (f (P a))) Q = 0 ↔ eval (L fun i => ψ i (16 • a)) Q = 0 := fun a => by
    obtain ⟨c, c₀, hc⟩ := h.value a
    rw [hP, hc, map_smul, eval_homogeneous_smul_matrix_quadratic_forms hQ, mul_eq_zero_iff_left (pow_ne_zero n c₀)]
  refine ⟨fun H x => ?_, fun H z => ?_⟩
  · have := (e ((16 : ℝ)⁻¹ • x)).1 (H _)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num)] at this
  · obtain ⟨a, rfl⟩ := P.surjective z
    exact (e a).2 (H _)

private theorem abelian_data.theta_system.lattice_function_even_multiple [Fintype ι] (s : X.theta_system ψ) {κ : Type} (L : (ι →
    ℂ) →ₗ[ℂ] (κ → ℂ))
    {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    periodic_function_structure (16 * k) X.Ω n fun x => eval (L fun i => ψ i x) Q := by
  classical
  refine periodic_function_structure.eval (w := 1) (fun v => ?_) hQ
  have e : (fun x => L (fun i => ψ i x) v) = ∑ i,
    (fun _ => L (fun j => if i = j then 1 else 0) v) * ψ i := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => periodic_function_structure.add) periodic_function_structure.zero_2 fun i _ =>
    (periodic_function_structure.const _).mul (s.isTheta i).lattice_function_even_multiple

theorem abelian_data.entropy_axioms_full.zmodq_module_extension [Fintype ι] (h : X.entropy_axioms_full ψ f Λ) (s : X.theta_system ψ) {y : ι →
    ℂ} (y₀ : y ≠ 0)
    (off : ∀ z (c : ℂ), y ≠ c • f z) :
      ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) ∧
      (∀ x, eval (fun i => ψ i x) Q = 0) ∧ eval y Q ≠ 0 := by
  have N₀ : 16 * k ≠ 0 := mul_ne_zero (by norm_num) X.ne_zero
  have hN : Even (16 * k) := Even.mul_right (by norm_num) k
  have T : theta_function_analyticity (RingHom.id ℂ) Λ f :=
    ⟨h.embeds.differentiable, h.embeds.ne_zero, h.embeds.fibre,
    h.embeds.fderiv_condition, h.embeds.compact, fun z _ _ _ => ⟨1, f z, (one_smul _ _).symm⟩⟩
  obtain ⟨P, d, hP, zero, ne⟩ : ∃ (P : MvPolynomial ι ℂ) (d : ℕ), P.IsHomogeneous d ∧
    (∀ z, eval (f z) P = 0) ∧
      eval y P ≠ 0 := by
    by_contra! H
    obtain ⟨z, c, hz⟩ := T.vanishing_polynomials_imply_scalar_multiple y₀ H
    exact off z c hz
  obtain ⟨e, free⟩ := h.embeds.existence_free_composition_map fun τ _ H hH => by
    have := Fintype.ofFinite τ
    choose n hn using fun t => (hH t).1
    have h_apply_4 : (∏ t, H t).IsHomogeneous (∑ t, n t) := IsHomogeneous.prod _ _ _ fun t _ => hn t
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (periodic_function_structure.product_nonzero_weighted_homogeneous_algebra X.symmetric_implies Finset.univ
      (fun t _ => s.lattice_function_even_multiple LinearMap.id (hn t)) fun t _ => Function.ne_iff.2
        (not_forall.1 fun H₀ => not_forall.2 (hH t).2 ((h.eval_composition_equiv LinearMap.id (hn t)).2 H₀)))
    obtain ⟨z, hz⟩ :=
      not_forall.1 fun H₀ => hx (by simpa using (h.eval_composition_equiv LinearMap.id h_apply_4).1 H₀ x)
    rw [map_prod] at hz
    exact ⟨z, fun t => Finset.prod_ne_zero_iff.1 hz t (Finset.mem_univ t)⟩
  obtain ⟨Q, hQ, Q₀, Q₁⟩ :=
    homogeneous_dependence_from_prime_filter (p := f) (r := tower_exponent_bound_matrix_quadratic_forms g (16 * k)) 0 (fun Q Q' H => by
    by_contra! H'
    obtain ⟨z, _, c, _, _, hz⟩ := T.product_nonvanishing_on_lattice_points H'.1 H'.2
    exact hz (H z c)) free (fun L => by
    obtain ⟨R, hR, hi⟩ :=
      homogeneous_vanishing_height.linear_independent_homogeneous_powers (κ := Option (Fin g)) (((g + 1) * (16 * k) ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at hR
    obtain ⟨Q, Q₀, hQ, Q₁⟩ :=
      homogeneous_vanishing_height.dependent_homogeneous_polynomial_existence (fun x => L fun i => ψ i x) hR hi fun hi => by
      have e := periodic_function_structure.plus_two_bounded_by_l X.symmetric_implies hN N₀ (by positivity) (fun u => s.lattice_function_even_multiple L (hR u)) hi
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
        mul_pow _ (_ ^ g), ← pow_succ'] at e
      exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)
    exact ⟨Q, Q₀, hQ, (h.eval_composition_equiv L hQ).2 Q₁⟩) hP zero ne
  exact ⟨Q, hQ, (h.eval_composition_equiv LinearMap.id hQ).1 Q₀, Q₁⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : abelian_data g k C Γ}
  {F F' F'' G G' : phase_space_pair (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → phase_space_pair (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem abelian_data.theta_system.linear_dependence_from_kernel [Fintype ι] (h : X.theta_system ψ)
    {t : phase_space_pair (Fin g)}
    (ht : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • t)) :
      ∃ c : ι → ℂ, ∀ y, gauss_kernel_twist 1 t (gauss_sum_shifted X.Ω) y = c ⬝ᵥ fun i => ψ i y := by
  have k₀ : 16 * k ≠ 0 := mul_ne_zero (by decide) X.ne_zero
  obtain ⟨l, hl⟩ := integral_pairing_implies_lattice_membership_matrix_quadratic_forms_3 (x := ((16 * k : ℕ) : ℝ) • t) fun l => by
    obtain ⟨n, hn⟩ := ht _ (X.exponent l)
    rw [← Nat.cast_smul_eq_nsmul ℝ, bilinear_smul_left, bilinear_smul_right] at hn
    exact ⟨-n, by rw [bilinear_smul_right, bilinear_antisymmetric]; push_cast; linarith⟩
  obtain ⟨b, l', e⟩ :=
    (congruence_zero_iff_lattice.2 ⟨l,
    (eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 k₀)).2 hl⟩).congruence_map_shift k₀
  obtain rfl : t = scale_lattice_point b + cast_integer_to_real_pair l' := by
    simpa [scaled_lattice_vector_matrix_quadratic_forms_3, sub_eq_iff_eq_add'] using e
  have hb : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point b) := fun y hy => by
    obtain ⟨n, hn⟩ := ht y hy
    obtain ⟨m, rfl⟩ := X.integral y hy
    rw [bilinear_smul_left, bilinear_add_left_gaussian_sum_identities,
      bilinear_on_lattice_components] at hn
    generalize l'.1 ⬝ᵥ m.2 - l'.2 ⬝ᵥ m.1 = z at hn
    exact ⟨n - 16 * z, by rw [bilinear_smul_left]; push_cast; linarith⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.y_bound_implies_integral b)
  have e' := gaussian_integral_composition 1 (scale_lattice_point b) (cast_integer_to_real_pair l')
    (gauss_sum_shifted X.Ω)
  rw [X.symmetric_implies.theta_shift_sign, translation_smul_compat,
    ← inv_smul_eq_iff₀ (complex_exp_never_zero _), smul_smul] at e'
  rw [abelian_data.torsion_theta_value, ite_eq_left hb] at hc
  exact ⟨(_ : ℂ) • c, fun y => by
    rw [← e', ← hc, smul_dotProduct, Pi.smul_apply, Finset.sum_apply]; rfl⟩

theorem abelian_data.theta_system.existence_of_independence_data [Fintype ι] (h : X.theta_system ψ) : ∃ f Λ, X.entropy_axioms_full ψ f Λ := by
  obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
  choose φ hφ val using fun i => (h.isTheta i).1
  have e (a : phase_space_pair (Fin g)) : (16 : ℝ) • a = 16 • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  let f (z : Fin g → ℂ) (i : ι) := φ i (16 • z)
  let E (a : phase_space_pair (Fin g)) :=
    complex_exponential_factor ((1 : ℝ) * (embed_real_to_complex_gaussian_sum_identities (16 • a).1 ⬝ᵥ shifted_momentum X.Ω (16 • a)))
  have value (a) : (fun i => ψ i (16 • a)) = E a • f (P a) := funext fun i =>
    (val i _).trans (congrArg (E a * φ i ·) (by rw [← hP, map_nsmul]))
  have value' (a) : f (P a) = (E a)⁻¹ • fun i => ψ i (16 • a) := by
    rw [value, inv_smul_smul₀ (complex_exp_never_zero _)]
  have diff : Differentiable ℂ f :=
    differentiable_pi.2 fun i => (hφ i).comp (differentiable_id.const_smul 16)
  choose L hL using fun b : pair_of_fin_functions (Fin g) 2 =>
    h.linear_dependence_from_kernel (scaled_element_in_lattice_matrix_quadratic_forms (Λ := X.map.ker) X.integral b)
  have two (z) :
    gauss_sum_full_term 2 X.Ω ((8 : ℂ) • z) = (of L).mulVecLin.toContinuousLinearMap (f z) := by
    obtain ⟨a, rfl⟩ := P.surjective z
    have h₁ := X.symmetric_implies.gaussian_expansion 2 ((8 : ℝ) • a)
    have h₂ : complex_exponential_factor ((2 : ℕ) ^ 2 * (embed_real_to_complex_gaussian_sum_identities ((8 : ℝ) • a).1 ⬝ᵥ shifted_momentum X.Ω
      ((8 : ℝ) • a))) = E a := by
      simp only [E, ← e, Prod.smul_fst, complex_map_smul, bilinear_form_smul_gaussian_sum_identities, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h₂, bilinear_form_smul_gaussian_sum_identities, ← inv_smul_eq_iff₀ (complex_exp_never_zero _), Complex.ofReal_ofNat] at h₁
    rw [value', ContinuousLinearMap.map_smul, hP, ← h₁]
    refine congrArg _ (funext fun b => ?_)
    rw [gauss_sum_eval_scaled, hL, smul_smul, ← e]
    norm_num [mulVec, dotProduct]
  have mem (a) : P a ∈ X.map.ker.map (P : _ →+ _) ↔ X.map a = 0 :=
    AddSubgroup.mem_map_iff_mem P.injective
  refine ⟨f, X.map.ker.map (P : _ →+ _), ⟨diff, fun z o => ?_, fun z t c o => ?_, fun z w => ?_,
    P '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩,
      hP ▸ mem,
    fun a => ⟨_, inv_ne_zero (complex_exp_never_zero _), hP ▸ value' a⟩⟩
  · exact (two_2 X.symmetric_implies).ne_zero _ ((two z).trans (by rw [o, map_zero]))
  · have h₁ := (((two_2 X.symmetric_implies).differentiable _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (8 : ℂ))).unique
        (((of L).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp z
          (diff z).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall two))
    have h₂ := DFunLike.congr_fun h₁ t
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, o, map_smul, ← two] at h₂
    simpa using (two_2 X.symmetric_implies).fderiv_condition _ _ _ h₂
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [← map_sub, mem]
    refine ⟨fun ⟨c, hc⟩ =>
      difference_in_lattice_from_kernel (Λ := X.map.ker) (c := E a * c * (E a')⁻¹) X.symmetric_implies X.integral
      fun t ht => ?_, fun o =>
        ⟨(E a)⁻¹ * (complex_exponential_factor ((1 : ℝ) * symplectic_form_gaussian_sum_identities (16 • (a - a')) (16 • a')))⁻¹ * E a', ?_⟩⟩
    · obtain ⟨u, hu⟩ := h.linear_dependence_from_kernel ht
      rw [hu, hu, e, e, value, hc, value', smul_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    · rw [mul_smul, ← value, mul_smul, value']
      refine congrArg _ ((eq_inv_smul_iff₀ (complex_exp_never_zero _)).2 (funext fun i => ?_))
      rw [← congrFun ((h.isTheta i).2 _ o) (16 • a'), gauss_kernel_twist, ← smul_add, add_sub_cancel]
      rfl
  · obtain ⟨a, rfl⟩ := P.surjective z
    have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    refine ⟨P (a - k • cast_integer_to_real_pair (fun i => ⌊a.1 i / k⌋, fun i => ⌊a.2 i / k⌋)), ⟨_, ?_, rfl⟩,
      ?_⟩
    · have hx (x : ℝ) : ‖x - k * ⌊x / k⌋‖ ≤ k := by
        rw [mul_comm, Real.norm_of_nonneg (Int.sub_floor_div_mul_nonneg x k₀)]
        exact (Int.sub_floor_div_mul_lt x k₀).le
      exact mem_closedBall_zero_iff.2 (max_le ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by
        simpa [cast_integer_to_real_pair] using hx _)
        ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [cast_integer_to_real_pair] using hx _))
    · rw [← map_sub, sub_sub_cancel, mem, X.exponent]

end matrix_quadratic_forms

end
