import Proofs.abelian_variety_heights_2
import Proofs.scheme_section_evaluation_4
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.dual_transcendence_basis_transcendence_bounded_freeness
open CategoryTheory AlgebraicGeometry galois_stabilizer_arithmetic Additive
open bounded_height_framework_2.gaussian_theta_transformations (proper_integral_group_scheme)
open bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme (evaluate_section)
section
variable {R R' : Type} [Field R] [Field R'] {Y : Scheme} (P : Spec (.of R) ⟶ Y) {U : Y.Opens}
theorem section_eval_when_supported (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : evaluate_section P U s = ev P h s := by
  unfold evaluate_section
  rw [dif_pos h, ev_factors_through_spec_iso]
theorem section_eval_when_not_supported (h : ¬ ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : evaluate_section P U s = 0 := by
  unfold evaluate_section
  rw [dif_neg h]
theorem section_eval_compat_ring_hom (ψ : R →+* R') (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : evaluate_section (Spec.map (CommRingCat.ofHom ψ) ≫ P) U s = ψ (evaluate_section P U s) := by
  rw [section_eval_when_supported _ ((sigma_iff_under_map P ψ).2 h), section_eval_when_supported _ h, eval_comp_ring_hom P ψ h]
theorem section_eval_nonzero_iff_support (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : evaluate_section P U s ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s := by
  rw [section_eval_when_supported P h]
  exact ev_nonzero P h s
theorem linear_combination_nonvanishing_iff_open (π : Y ⟶ Spec (.of R')) {m n : ℕ} (σ : Fin m → Γ(Y, U)) (p : (Fin n → Fin m) → R') : ∃ O ≤ U, ∀ (R : Type) [Field R] (e : R' →+* R) (P : Spec (.of R) ⟶ Y),
    P ≫ π = Spec.map (CommRingCat.ofHom e) → ⊤ ≤ P ⁻¹ᵁ U → (∑ w, e (p w) * ∏ s, evaluate_section P U (σ (w s)) ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ O) := by
  obtain ⟨κ, hκ⟩ := const_nat_is_pred π U
  refine ⟨Y.basicOpen (∑ w, κ (p w) * ∏ s, σ (w s)), Y.basicOpen_le _, fun R _ e P w h => ?_⟩
  rw [← ev_nonzero P h]
  simp only [map_sum, map_mul, map_prod, hκ R e P h w, section_eval_when_supported P h]
end
variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {m : ℕ} (c : cover_data_theta_abelian_variety_heights A m) {R : Type} [Field R] {e : K →+* R}
def transition_matrix_entry (P : A.morphism_group e) (j : Fin m) : Fin m → R := fun i => evaluate_section (toMul P).left _ (c.s j i)
theorem one_2 {P : A.morphism_group e} {j : Fin m} (h : divisibility_condition_construction_data P (c.U j)) : transition_matrix_entry c P j j = 1 := by
  unfold transition_matrix_entry
  rw [c.self, section_eval_when_supported _ h, map_one]
theorem G_base_constant {P : A.morphism_group e} {i j : Fin m} (h : divisibility_condition_construction_data P (c.U i)) (h' : divisibility_condition_construction_data P (c.U j)) : ∃ a : R, a ≠ 0 ∧ transition_matrix_entry c P j = a • transition_matrix_entry c P i :=
  ⟨transition_matrix_entry c P j i, left_ne_zero_of_mul_eq_one ((c.mul R e P i j j h h').symm.trans (one_2 c h')), funext fun k => c.mul R e P i j k h h'⟩
theorem nonzero_entry_implies_support {P : A.morphism_group e} {i j : Fin m} (h : divisibility_condition_construction_data P (c.U j)) (n : transition_matrix_entry c P j i ≠ 0) : divisibility_condition_construction_data P (c.U i) :=
  mono (toMul P).left ((c.inf i j).ge.trans inf_le_right) ((section_eval_nonzero_iff_support (toMul P).left h (c.s j i)).1 n)
theorem support_equiv_under_algebra_map (P : ratio_in_submodule A) (U : A.toOver.left.Opens) : divisibility_condition_construction_data (A := A) (i := algebraMap K Q) (up A P) U ↔ divisibility_condition_construction_data P U := sigma_iff_under_map (toMul P).left (algebraMap K Q)
theorem coordinate_map_algebra_map_compat {P : ratio_in_submodule A} {j : Fin m} (h : divisibility_condition_construction_data P (c.U j)) : transition_matrix_entry (e := algebraMap K Q) c (up A P) j = algebraMap K Q ∘ transition_matrix_entry c P j :=
  funext fun i => section_eval_compat_ring_hom (toMul P).left (algebraMap K Q) h (c.s j i)
theorem smul_mem_valuation_subring (s : stabilizer_of_intermediate_field K) (P : main_structure_unitary_approximation_setup A) (U : A.toOver.left.Opens) : divisibility_condition_construction_data (A := A) (i := algebraMap K Q) (s • P : main_structure_unitary_approximation_setup A) U ↔ divisibility_condition_construction_data (A := A) (i := algebraMap K Q) P U :=
  sigma_iff_under_map P.additive_spec_hom_left_component (s.1 : Q →+* Q)
theorem coordinate_map_smul (s : stabilizer_of_intermediate_field K) {P : main_structure_unitary_approximation_setup A} {j : Fin m} (h : divisibility_condition_construction_data (A := A) (i := algebraMap K Q) P (c.U j)) :
    transition_matrix_entry (e := algebraMap K Q) c (s • P : main_structure_unitary_approximation_setup A) j = s.1 ∘ transition_matrix_entry (e := algebraMap K Q) c P j :=
  funext fun i => section_eval_compat_ring_hom P.additive_spec_hom_left_component (s.1 : Q →+* Q) h (c.s j i)
theorem inj {P P' : A.morphism_group e} {i j : Fin m} (h : divisibility_condition_construction_data P (c.U i)) (h' : divisibility_condition_construction_data P' (c.U j)) {a : R} (q : transition_matrix_entry c P i = a • transition_matrix_entry c P' j) : P = P' := by
  have u := nonzero_entry_implies_support c h' (right_ne_zero_of_mul_eq_one ((congrFun q i).symm.trans (one_2 c h)))
  obtain ⟨b, -, r⟩ := G_base_constant c u h'
  rw [r, smul_smul] at q
  have t := congrFun q i
  rw [Pi.smul_apply, one_2 c h, one_2 c u, smul_eq_mul, mul_one] at t
  rw [← t, one_smul] at q
  exact c.inj R e P P' i h u (congrFun q)
theorem eval_2 (j : Fin m) {n : ℕ} (p : (Fin n → Fin m) → K) : ∃ O ≤ c.U j, ∀ (R : Type) [Field R] (e : K →+* R) (P : A.morphism_group e), divisibility_condition_construction_data P (c.U j) →
    (∑ w, e (p w) * ∏ s, transition_matrix_entry c P j (w s) ≠ 0 ↔ divisibility_condition_construction_data P O) := by
  obtain ⟨O, l, h⟩ := linear_combination_nonvanishing_iff_open A.toOver.hom (c.s j) p
  exact ⟨O, l, fun R _ e P => h R e (toMul P).left (Over.w (toMul P))⟩
end theta_abelian_variety_heights.P.dual_transcendence_basis_transcendence_bounded_freeness

open theta_abelian_variety_heights.P.dual_transcendence_basis_transcendence_bounded_freeness in
theorem theta_abelian_variety_heights.P.main_result_3_2 (he : theta_abelian_variety_heights.height_logheight_formula) : theta_abelian_variety_heights.good_height_property := by
  intro K _ A m c
  refine ⟨?_, fun P P' q => ?_, fun y hy => ?_⟩
  · choose j hj using fun P : main_structure_unitary_approximation_setup A => val_compatibility P.additive_spec_hom_left_component c.cover
    exact ⟨fun P => transition_matrix_entry (e := algebraMap K Q) c P (j P), fun P => ⟨j P, hj P, rfl⟩⟩
  · obtain ⟨j, h⟩ : ∃ j, divisibility_condition_construction_data P (c.U j) := val_compatibility (Additive.toMul P).left c.cover
    have h' : divisibility_condition_construction_data P' (c.U j) := (support_equiv_under_algebra_map P' _).1 ((congrArg (fun Z : main_structure_unitary_approximation_setup A => divisibility_condition_construction_data (A := A) (i := algebraMap K Q) Z (c.U j)) q).mp ((support_equiv_under_algebra_map P _).2 h))
    have := (coordinate_map_algebra_map_compat c h).symm.trans ((congrArg (fun Z : main_structure_unitary_approximation_setup A => transition_matrix_entry (e := algebraMap K Q) c Z j) q).trans (coordinate_map_algebra_map_compat c h'))
    exact c.inj _ _ P P' j h h' fun i => (algebraMap K Q).injective (congrFun this i)
  replace hy : ∀ P : main_structure_unitary_approximation_setup A, ∃ j, divisibility_condition_construction_data (A := A) (i := algebraMap K Q) P (c.U j) ∧ y P = transition_matrix_entry (e := algebraMap K Q) c P j := hy
  choose j three_p_pow_j_pos moment_generating_function using hy
  refine ⟨fun P z => one_ne_zero ((dual_transcendence_basis_transcendence_bounded_freeness.one_2 c (three_p_pow_j_pos P)).symm.trans (congrFun ((moment_generating_function P).symm.trans z) _)), fun P P' ⟨a, _, q⟩ => ?_, fun s P => ?_, fun P => ?_,
    fun S hS P n p h => ?_⟩
  · exact inj c (three_p_pow_j_pos P) (three_p_pow_j_pos P') ((moment_generating_function P).symm.trans (q.trans (congrArg (a • ·) (moment_generating_function P'))))
  · obtain ⟨a, a0, q⟩ := G_base_constant c ((smul_mem_valuation_subring s P _).2 (three_p_pow_j_pos P)) (three_p_pow_j_pos (s • P))
    exact ⟨a, a0, (moment_generating_function _).trans (q.trans (congrArg (a • ·) ((coordinate_map_smul c s (three_p_pow_j_pos P)).trans (congrArg (s.1 ∘ ·) (moment_generating_function P).symm))))⟩
  · have h := (support_equiv_under_algebra_map P _).1 (three_p_pow_j_pos (up A P))
    have e1 : y (up A P) = algebraMap K Q ∘ transition_matrix_entry c P (j (up A P)) := (moment_generating_function _).trans (coordinate_map_algebra_map_compat c h)
    have e2 := sup_2 (transition_matrix_entry c P) (j (up A P)) fun i => (em (divisibility_condition_construction_data P (c.U i))).elim (fun u => .inr (G_base_constant c h u))
      fun u => .inl (funext fun k => section_eval_when_not_supported (Additive.toMul P).left u (c.s i k))
    rw [e1, he, ← e2]
    unfold cover_data_theta_abelian_variety_heights.conductor_sum transition_matrix_entry
    first | rfl | congr!
  · refine coprime_decomposition_bound_proved (K := K) p _ fun φ => by_contra fun z => ?_
    rw [moment_generating_function] at z
    obtain ⟨O, l, hO⟩ := eval_2 c (j P) fun w => φ (p w)
    obtain ⟨a, validity_of_universal_property, unit_submodule⟩ := hS O (tower_morphism_exists P.additive_spec_hom_left_component ((hO Q (algebraMap K Q) P (three_p_pow_j_pos P)).1 z))
    have eval_multivariate_polynomial_galois_valuation_descent : divisibility_condition_construction_data a (c.U (j P)) := mono (Additive.toMul a).left l unit_submodule
    obtain ⟨t, t0, q⟩ := G_base_constant c ((support_equiv_under_algebra_map a _).2 eval_multivariate_polynomial_galois_valuation_descent) (three_p_pow_j_pos (up A a))
    have e1 : y (up A a) = t • (algebraMap K Q ∘ transition_matrix_entry c a (j P)) := (moment_generating_function _).trans (q.trans (congrArg (t • ·) (coordinate_map_algebra_map_compat c eval_multivariate_polynomial_galois_valuation_descent)))
    have := h _ ⟨a, validity_of_universal_property, rfl⟩
    rw [e1] at this
    exact (hO K (RingHom.id K) a eval_multivariate_polynomial_galois_valuation_descent).2 unit_submodule (index_var p t0 this φ)
