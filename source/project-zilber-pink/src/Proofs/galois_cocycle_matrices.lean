import Proofs.adic_fixed_point_matrix
import Proofs.p_adic_valuation_galois_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)
variable {n l p N M : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : sq_matrix n A} {Z : vec_2 n A} {φ : A →+* A}

theorem prime_adic_implication {Q : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop}
    (h : ∀ p n l (H : graded_structure n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → hypothesis_structure_nonzero_weights H μ A) → Q p H μ Λ c) : uniform_predicate_for_all_primes Q :=
  fun n l H s => (lift_preserves_property_probabilistic_independence_bounds s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
theorem twisted_discriminant (h : p_adic_complete_regular p A) : (p : A) ∈ Ideal.jacobson ⊥ :=
  have := h.2
  IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem matrix_map_phi_iterate_succ (M : sq_matrix n A) (N : ℕ) : (M.map (φ ^ N : A →+* A)).map φ = M.map (φ ^ (N + 1) : A →+* A) := by
  rw [pow_succ']; rfl
theorem phi_galois_cocycle_identity (h : commutes_with_all_tovs φ G G' c) (N : ℕ) : iterate_map_multiply φ G' N * c = c.map (φ ^ N : A →+* A) * iterate_map_multiply φ G N := by
  induction N with
  | zero => exact (one_mul c).trans (mul_one c).symm
  | succ N ih => rw [iterate_map_multiply, iterate_map_multiply, mul_assoc, h, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, matrix_map_phi_iterate_succ, mul_assoc]
theorem phi_galois_succ_decomposition (N : ℕ) : iterate_map_multiply φ G (N + 1) = G.map (φ ^ N : A →+* A) * iterate_map_multiply φ G N := by
  induction N with
  | zero => exact ((congrArg (· * G) (Matrix.map_one _ (map_zero φ) (map_one φ))).trans (one_mul G)).trans (mul_one G).symm
  | succ N ih => rw [← matrix_map_phi_iterate_succ]; exact (congrArg (·.map φ * G) ih).trans ((congrArg (· * G) Matrix.map_mul).trans (mul_assoc _ _ _))
theorem sandwich_mul_distrib {G'' c' : sq_matrix n A} (a : commutes_with_all_tovs φ G G' c) (b : commutes_with_all_tovs φ G' G'' c') : commutes_with_all_tovs φ G G'' (c' * c) := by
  rw [commutes_with_all_tovs, ← mul_assoc, b, mul_assoc, a, Matrix.map_mul, mul_assoc]
theorem phi_galois_inverse (a : commutes_with_all_tovs φ G G' c) (u : IsUnit c.det) : commutes_with_all_tovs φ G' G c⁻¹ := by
  rw [commutes_with_all_tovs, ← mul_nonsing_inv_cancel_right c G' u, a, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem phi_galois_ring_map_compat {ψ : B →+* B} (a : commutes_with_all_tovs φ G G' c) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : commutes_with_all_tovs ψ (G.map τ) (G'.map τ) (c.map τ) := by
  rw [commutes_with_all_tovs, ← Matrix.map_mul, a, Matrix.map_mul]
  exact congrArg (· * _) (Matrix.ext fun i j => (DFunLike.congr_fun e _).symm)
theorem map_preservation_p_adic_approximation_main_3 (a : index_type_third_coproduct p H μ Λ G) (τ : A →+* B) : index_type_third_coproduct p H μ Λ (G.map τ) :=
  let ⟨_, a, e⟩ := a; ⟨_, map_weight_support_and_adic_conditions_3 a τ, by rw [e, Matrix.map_mul, map_weight_support_and_adic_conditions_4]⟩
theorem additive_weight_support_and_adic_conditions (a : p_adic_field_data p H Λ N Γ) (b : p_adic_field_data p H Λ M Γ') : p_adic_field_data p H Λ (N + M) (Γ * Γ') := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  obtain ⟨bound_iterated, ⟨v, k_leq_R_bound⟩, card_le_two_pow_T⟩ := b
  refine ⟨fun x => ?_, ⟨v * u, ?_⟩, multiplicative_submultiplicative.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a3 card_le_two_pow_T fun _ s _ t => Λ.add_mem s t⟩
  · rw [pow_add, mul_smul, mul_assoc, ← mul_smul_comm, bound_iterated, ← mul_assoc, ← smul_mul_assoc, a1, mulVec_mulVec, mul_assoc]
  · rw [mul_assoc, ← mul_assoc Γ', k_leq_R_bound, smul_mul_assoc, one_mul, mul_smul_comm, a2, smul_smul, ← pow_add, mul_add, add_comm]
theorem matrix_condition_map_ring_hom (a : p_adic_field_data p H Λ N Γ) (τ : A →+* B) : p_adic_field_data p H Λ N (Γ.map τ) := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  refine ⟨fun x => by simpa using map_congruence τ a1 x, ⟨u.map τ, ?_⟩, multiplicative_submultiplicative.map (H := H) (S := Λ) a3 τ⟩
  rw [← Matrix.map_mul, a2]
  ext i j
  simp [one_apply, apply_ite τ]
theorem zero_case_weight_support_and_adic_conditions (a : weight_condition_and_lattice_diff H Λ g) : p_adic_field_data p H Λ 0 g :=
  ⟨fun x => by rw [pow_zero, one_smul, a.1.2], ⟨g⁻¹, by rw [mul_nonsing_inv _ (bounded_det_F a), pow_zero, one_smul]⟩, a.2⟩
theorem conjugation_weight_support_and_adic_conditions (a : weight_condition_and_lattice_diff H Λ g) (b : p_adic_field_data p H Λ N Γ) (d : weight_condition_and_lattice_diff H Λ g') : p_adic_field_data p H Λ N (g * Γ * g') := by
  simpa using additive_weight_support_and_adic_conditions (additive_weight_support_and_adic_conditions (zero_case_weight_support_and_adic_conditions a) b) (zero_case_weight_support_and_adic_conditions (p := p) d)
theorem regular_det_of_regular_p (r : IsRegular (p : A)) (a : p_adic_field_data p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨u, e⟩ := a.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem truncated_composition_in_kernel (l : Lift p φ) (r : prime_power_divisibility_property p A) {a : A} (h : (p : A) ∣ φ a) : (p : A) ∣ a :=
  r a ((dvd_sub_right h).1 (Ideal.mem_span_singleton.1 (l a)))
theorem constant_coeff_comp_commute (embed_to_r_vector : power_series_ring_properties) (hp : p.Prime) {m : ℕ} {ψ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A} (w : frobenius_lift_condition_p_adic_valuation_galois_2 p φ ψ) :
    MvPowerSeries.constantCoeff.comp ψ = φ.comp MvPowerSeries.constantCoeff :=
  ((embed_to_r_vector p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique
    ⟨RingHom.ext fun a => congrArg MvPowerSeries.constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
    ⟨rfl, fun i => by simp⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
