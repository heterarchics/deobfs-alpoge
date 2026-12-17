module
public import Proofs.derivation_basis_existence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Module MvPolynomial derivations_and_power_series_independence

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
  {ρ : w_type → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data ρ} {Z : number_field_data_structure_derivations_and_power_series_independence k r}

theorem dual_basis_bracket_zero
    (commutator_in_r : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.submodule_x ω a δ') - δ' (Z.submodule_x ω a δ) = Z.submodule_x ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  rw [number_field_data_structure_derivations_and_power_series_independence.derivation_basis_expansion_derivation_basis_and_jacobian δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← commutator_in_r]
  simp only [hδ]
  split_ifs <;> simp

theorem dual_basis_derivation_symmetry
    (commutator_in_r : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.submodule_x ω a δ') - δ' (Z.submodule_x ω a δ) = Z.submodule_x ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.submodule_x ω a (δ q)) = δ q (Z.submodule_x ω a (δ p)) := by
  have h := commutator_in_r a (δ p) (δ q)
  have h0 : Z.submodule_x ω a 0 = 0 := by simp [number_field_data_structure_derivations_and_power_series_independence.submodule_x]
  rw [dual_basis_bracket_zero commutator_in_r δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

private theorem derivation_expansion_dual_basis {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.submodule_x ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (number_field_data_structure_derivations_and_power_series_independence.derivation_basis_expansion_derivation_basis_and_jacobian δ hδ X)

private theorem coordinate_expand_via_basis {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.submodule_x ω a X = ∑ p, Z.submodule_x ω (I₀ p) X * Z.submodule_x ω a (δ p) := by
  have h := congrArg (Z.derivation_from_index ω a) (number_field_data_structure_derivations_and_power_series_independence.derivation_basis_expansion_derivation_basis_and_jacobian δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, number_field_data_structure_derivations_and_power_series_independence.derivation_from_index_eq] using h

theorem commuting_derivations_dual_basis
    (commutator_in_r : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.submodule_x ω a δ') - δ' (Z.submodule_x ω a δ) = Z.submodule_x ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (h_deformation : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.submodule_x ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (h_forall_b_y : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.submodule_x ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.submodule_x ω a (δ q)) = 0)
    (prime_lift : ∀ i j, Z.submodule_x ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.submodule_x ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.submodule_x ω (I₀ p) (V j) * δ p (Z.submodule_x ω a (δ q)) = 0 := fun j a q => by
    rw [← derivation_expansion_dual_basis δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.submodule_x ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.submodule_x ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.submodule_x ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.submodule_x ω (P i) (δ p), fun _ _ => rfl⟩
  have h_continuous_within : ∀ j p, Z.submodule_x ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (h_deformation _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have coeff_equality : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← prime_lift i j, coordinate_expand_via_basis δ hδ (P i) (V j)]
    simp only [hH, h_continuous_within, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_diff_on_entries : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [derivation_expansion_dual_basis δ hδ]
    exact h_forall_b_y _ (hu c) s p
  have h_v_le_sub : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, h_diff_on_entries, hV]
  have v_gamma_zero : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => derivation_vanishes_on_inverse_matrix (V c) (mul_eq_one_comm.mp coeff_equality) (h_v_le_sub c) s j
  have h_sup_property : ∀ i j a, V i (Z.submodule_x ω a (V j)) = 0 := fun i j a => by
    rw [coordinate_expand_via_basis δ hδ a (V j)]
    simp [h_continuous_within, Finset.sum_mul, Derivation.leibniz, v_gamma_zero, h_diff_on_entries, hV]
  refine ⟨fun i j => ?_, h_sup_property⟩
  rw [number_field_data_structure_derivations_and_power_series_independence.derivation_basis_expansion_derivation_basis_and_jacobian δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← commutator_in_r (I₀ p) (V i) (V j), h_sup_property, h_sup_property, sub_zero, zero_smul]

theorem existence_of_commuting_dual_derivations (h_option_equiv_eq : commuting_derivations_kernel_condition)
    (commutator_in_r : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.submodule_x ω a δ') - δ' (Z.submodule_x ω a δ) = Z.submodule_x ω a ⁅δ, δ'⁆)
    (I₀ : Fin Z.n → Fin ω.g) (hI₀ : Z.cross_product_symmetry (fun a i => Z.submodule_x ω a (Z.D i)) I₀ ≠ 0)
    (hnot : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.ratio_def ω I₀))) (Z.ξ l)) :
    ∃ (c d : ℕ) (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n), 0 < d ∧
      (Matrix.of fun i j => Z.D (C (.inl j)) (Z.ratio_def ω I₀ (R i))).det ≠ 0 ∧
      (∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.ratio_def ω I₀ (R i)) = 0) →
        ∀ I, δ (Z.ratio_def ω I₀ I) = 0) ∧
      ∀ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K),
        (∀ j I, V j (Z.ratio_def ω I₀ I) = 0) →
        (∀ i j, Z.submodule_x ω (P i) (V j) = if i = j then 1 else 0) →
        (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.submodule_x ω a (V j)) = 0 := by
  classical
  obtain ⟨δ, hδ, h_decomp_9, h_z_nonzero⟩ := dual_basis_existence_and_ratio Z.D (Z.derivation_from_index ω) I₀ hI₀
  have h_delta_prime_bound : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0 := hδ
  have log_height_rational_bound : ∀ I, Z.ratio_def ω I₀ I = (Matrix.of fun i p => Z.submodule_x ω (I i) (δ p)).det := h_decomp_9
  have complex_sign_to_zmod2 : ∀ a p, Z.submodule_x ω a (δ p) = Z.ratio_def ω I₀ (Function.update I₀ p a) :=
    fun a p => (h_z_nonzero a p).trans (log_height_rational_bound _).symm
  set N := derivation_annihilator_submodule_derivations_and_power_series_independence (fun p => δ p) fun val_in_ring_of_int : Fin ω.g × Fin Z.n => Z.submodule_x ω val_in_ring_of_int.1 (δ val_in_ring_of_int.2)
  have hmem : ∀ u, u ∈ N ↔ ∀ a q, ∑ p, u p * δ p (Z.submodule_x ω a (δ q)) = 0 :=
    fun u => ⟨fun h a q => h (a, q), fun h val_in_ring_of_int => h val_in_ring_of_int.1 val_in_ring_of_int.2⟩
  have hcomm : ∀ p q y, δ p (δ q y) = δ q (δ p y) := fun p q y => by
    have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D y)
      (dual_basis_bracket_zero commutator_in_r δ h_delta_prime_bound p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v boolean_component_weight u hu
    rw [hmem] at boolean_component_weight hu ⊢
    exact h_option_equiv_eq Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.submodule_x ω t (δ q)) hcomm
      (fun t p q => dual_basis_derivation_symmetry commutator_in_r δ h_delta_prime_bound t p q) v u boolean_component_weight hu
  obtain ⟨m, e, σ, heN, h_height_bound_24, h_deformation, h_forall_b_y⟩ := derivation_invariant_submodule_basis (fun p => δ p) N hN
  have h_b_prime : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.submodule_x ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => h_deformation u ((hmem u).2 hu)
  have hfin := number_field_data_structure_derivations_and_power_series_independence.kernel_intersection_rank δ log_height_rational_bound complex_sign_to_zmod2 e σ (fun s => (hmem _).1 (heN s)) h_height_bound_24 h_b_prime
  obtain ⟨c, R, h_radius_bound_2, h_c_r⟩ :=
    finite_dual_basis_existence fun I => eval_derivation (Z.ratio_def ω I₀ I)
  have existence_of_differentiable_determinant_function : (⨅ i, LinearMap.ker (eval_derivation (Z.ratio_def ω I₀ (R i)))) =
      ⨅ I, LinearMap.ker (eval_derivation (Z.ratio_def ω I₀ I)) := by
    apply le_antisymm <;> intro X hX <;>
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, eval_derivation_apply] at hX ⊢
    · exact h_c_r X hX
    · exact fun i => hX (R i)
  obtain ⟨C, hC⟩ := dual_matrix_nonsingular_subblock Z.D
    (fun i => eval_derivation (Z.ratio_def ω I₀ (R i))) h_radius_bound_2 (by rw [existence_of_differentiable_determinant_function, hfin])
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => h_c_r X hX I, fun P V hV prime_lift => ?_⟩
  · refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine algebraic_from_derivations _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (eval_derivation (Z.ratio_def ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (number_field_data_structure_derivations_and_power_series_independence.deriv_adjoin_iff_generators I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact commuting_derivations_dual_basis commutator_in_r δ h_delta_prime_bound e σ h_b_prime
      (fun u hu => h_forall_b_y u ((hmem u).2 hu)) P V
      (fun j => (number_field_data_structure_derivations_and_power_series_independence.deriv_annihilator_equiv δ log_height_rational_bound complex_sign_to_zmod2 (V j)).1 (hV j)) prime_lift

end valuation_height_bounds_4.derivation_height_main
