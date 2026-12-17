module
public import Proofs.gluing_data_height_bound
public import Proofs.jacobian_determinant_ratio
public import Proofs.det_dual_basis
public import Proofs.derivation_invariant_submodule
public import Proofs.derivation_transcendence_2
public import Proofs.finite_dual_basis_kernel
public import Proofs.dual_matrix_rank
public import Proofs.submodule_rank_dual_basis
public import Proofs.commuting_derivations_basis


@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

theorem existence_of_derivation_basis (h_option_equiv_eq : commuting_derivations_kernel_condition) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k} {deg : w_type → ℕ}
    (h_main_hyp : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : gluing_data ρ) (hω : ω.ring_like_structure_on_relation) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    (rho_negative : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.reindexed_matrix_det (fun a i => Z.submodule_2 ω a (Z.D i)) I₀ ≠ 0)
    (hnot : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.ratio_def ω I₀))) (Z.ξ l)) :
    ∃ (c d : ℕ) (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n), 0 < d ∧
      (Matrix.of fun i j => Z.D (C (.inl j)) (Z.ratio_def ω I₀ (R i))).det ≠ 0 ∧
      (∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.ratio_def ω I₀ (R i)) = 0) →
        ∀ I, δ (Z.ratio_def ω I₀ I) = 0) ∧
      ∀ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K),
        (∀ j I, V j (Z.ratio_def ω I₀ I) = 0) →
        (∀ i j, Z.submodule_2 ω (P i) (V j) = if i = j then 1 else 0) →
        (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.submodule_2 ω a (V j)) = 0 := by
  classical
  obtain ⟨δ, hδ, h_decomp_11, h_z_nonzero⟩ := dual_basis_existence_and_ratio Z.D (Z.derivation_from_index ω) I₀ hI₀
  have h_delta_prime_bound : ∀ i p, Z.submodule_2 ω (I₀ i) (δ p) = if i = p then 1 else 0 := hδ
  have log_height_rational_bound : ∀ I, Z.ratio_def ω I₀ I = (Matrix.of fun i p => Z.submodule_2 ω (I i) (δ p)).det := h_decomp_11
  have complex_sign_to_zmod2 : ∀ a p, Z.submodule_2 ω a (δ p) = Z.ratio_def ω I₀ (Function.update I₀ p a) :=
    fun a p => (h_z_nonzero a p).trans (log_height_rational_bound _).symm
  set N := derivation_annihilator_submodule_derivations_and_power_series_independence (fun p => δ p) fun val_in_ring_of_int : Fin ω.g × Fin Z.n => Z.submodule_2 ω val_in_ring_of_int.1 (δ val_in_ring_of_int.2)
  have hmem : ∀ u, u ∈ N ↔ ∀ a q, ∑ p, u p * δ p (Z.submodule_2 ω a (δ q)) = 0 :=
    fun u => ⟨fun h a q => h (a, q), fun h val_in_ring_of_int => h val_in_ring_of_int.1 val_in_ring_of_int.2⟩
  have hcomm : ∀ p q y, δ p (δ q y) = δ q (δ p y) := fun p q y => by
    have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D y)
      (number_field_data_structure_derivations_and_power_series_independence.lie_bracket_of_dual_basis_derivations_vanishes h_main_hyp hω rho_negative δ h_delta_prime_bound p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v frame_derivative_formula u hu
    rw [hmem] at frame_derivative_formula hu ⊢
    exact h_option_equiv_eq Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.submodule_2 ω t (δ q)) hcomm
      (fun t p q => number_field_data_structure_derivations_and_power_series_independence.deriv_dual_basis_symmetry h_main_hyp hω rho_negative δ h_delta_prime_bound t p q) v u frame_derivative_formula hu
  obtain ⟨m, e, σ, heN, h_height_bound_34, h_deformation, h_forall_b_y⟩ := derivation_invariant_submodule_basis (fun p => δ p) N hN
  have h_b_prime : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.submodule_2 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => h_deformation u ((hmem u).2 hu)
  have hfin := number_field_data_structure_derivations_and_power_series_independence.kernel_intersection_rank δ log_height_rational_bound complex_sign_to_zmod2 e σ (fun s => (hmem _).1 (heN s)) h_height_bound_34 h_b_prime
  obtain ⟨c, R, h_radius_bound_3, h_c_r⟩ :=
    finite_dual_basis_existence fun I => eval_derivation (Z.ratio_def ω I₀ I)
  have existence_of_differentiable_determinant_function : (⨅ i, LinearMap.ker (eval_derivation (Z.ratio_def ω I₀ (R i)))) =
      ⨅ I, LinearMap.ker (eval_derivation (Z.ratio_def ω I₀ I)) := by
    apply le_antisymm <;> intro X hX <;>
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, eval_derivation_apply] at hX ⊢
    · exact h_c_r X hX
    · exact fun i => hX (R i)
  obtain ⟨C, hC⟩ := dual_matrix_nonsingular_subblock Z.D
    (fun i => eval_derivation (Z.ratio_def ω I₀ (R i))) h_radius_bound_3 (by rw [existence_of_differentiable_determinant_function, hfin])
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => h_c_r X hX I, fun P V hV prime_lift => ?_⟩
  ·
    refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine algebraic_from_derivations _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (eval_derivation (Z.ratio_def ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (number_field_data_structure_derivations_and_power_series_independence.deriv_adjoin_iff_generators I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact number_field_data_structure_derivations_and_power_series_independence.commuting_derivations_existence h_main_hyp hω rho_negative δ h_delta_prime_bound e σ h_b_prime
      (fun u hu => h_forall_b_y u ((hmem u).2 hu)) P V
      (fun j => (number_field_data_structure_derivations_and_power_series_independence.deriv_annihilator_equiv δ log_height_rational_bound complex_sign_to_zmod2 (V j)).1 (hV j)) prime_lift

end valuation_height_bounds_3.derivations_and_power_series_independence
