import Proofs.equiv_polynomial_axioms
import Proofs.integral_degree_bounds

set_option autoImplicit false

open MvPolynomial NumberField Module derivation_frame_existence derivation_frame_existence.primcodable_structure

theorem ideal_saturation_main_theorems.E.minimal_prime_bounds.ring_hom_commutes_with_operation {s N : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A)
    (F : ideal_saturation_main_theorems.approximate_eigen_valuation s N A) : ideal_saturation_main_theorems.matrix_substitution_polynomial (g.map ψ) (map ψ F) = map ψ (ideal_saturation_main_theorems.matrix_substitution_polynomial g F) := by
  unfold ideal_saturation_main_theorems.matrix_substitution_polynomial
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    simp only [map_mul, map_X, aeval_X, map_sum, map_C, Matrix.map_apply]

theorem ideal_saturation_main_theorems.E.implies_chain_in_E : ideal_saturation_main_theorems.auxiliary_data_spectral_sl2_analytic → ideal_saturation_main_theorems.E.environment_bundle → ideal_saturation_main_theorems.E.embedding_height_bound_main_implication_chain_5 := by
  intro _ e
  obtain ⟨four_element_fin_vector, h4, bounded_degree_and_evaluation_matrix⟩ := e.height_transfer
  have pair_eliminate := e.closure_under_arithmetic_2
  have trace_ball := e.computable_height_bound_3
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((pair_eliminate _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((pair_eliminate _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have large_bound_formula : Computable fun σ => (σ + 1) ^ (σ * σ) := ((pair_eliminate _ _).2 (ad i0 (cs 1)) (mu i0 i0)).2.2.1
  have mono : ∀ {L : Type} [Field L] {x : L} {H H' : ℝ}, H ≤ H' → size_bound_class H x → size_bound_class H' x := fun l h =>
    ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩
  refine ⟨fun σ => four_element_fin_vector σ * ((σ + 1) ^ (σ * σ) + 1) + 0 + 1 + (σ + 1) ^ (σ * σ),
    ad (ad (ad (mu h4 (ad large_bound_formula (cs 1))) (cs 0)) (cs 1)) large_bound_formula, ?_⟩
  intro σ s N n d a b K _ _ F hσ _ _ k T p φ y τ H h_main_hypothesis_9 h_bound_44 H0 ⟨g, g', gg, component_2, ac⟩ sz
  beta_reduce
  obtain ⟨L, _, _, ψ, u, fd, dl, rfl, rfl⟩ := invertible_matrix_integral_realization φ gg fun i j => by
    obtain ⟨a, a0, v, z⟩ := component_2 i j
    choose P _ hP using v
    have q : ∀ k, φ (aeval y (P k)) = a k := fun k => (comp_aeval_apply y φ.toIntAlgHom (P k)).trans (hP k)
    exact ⟨fun k => aeval y (P k), fun o => a0 (_root_.funext fun k =>
      (q k).symm.trans ((congrArg φ (congrFun o k)).trans (map_zero φ))), by simpa only [q] using z⟩
  have := NumberField.of_module_finite K L
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have h_n_le_sigma : N ≤ σ := by omega
  have continuous_linear_map_pi_proj : finrank ℚ L ≤ (σ + 1) ^ (σ * σ) * finrank ℚ K := by
    rw [← finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ (dl.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ h_main_hypothesis_9) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul h_n_le_sigma h_n_le_sigma))))
  generalize (σ + 1) ^ (σ * σ) = m at continuous_linear_map_pi_proj ⊢
  have integral_operator_analytic := (trace_ball 0 0 _ 0 0 H H r1 H0).1
  have s2 : ∀ i, size_bound_class (mollified_bound 0 (finrank ℚ K) H) ((algebraMap K L ∘ τ) i) := fun i => mono integral_operator_analytic
    ⟨(sz i).1.imp fun c q => ⟨q.1, q.2.1, by
      have := q.2.2.algebraMap (B := L)
      rwa [map_mul, map_natCast] at this⟩, fun j => (sz i).2 (j.comp (algebraMap K L))⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, u, continuous_linear_map_pi_proj.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun α => ?_⟩
  refine mono (((trace_ball (four_element_fin_vector σ) _ _ _ m H H r1 H0).2.2.2.2.2.2.1 continuous_linear_map_pi_proj).1.trans
      ((trace_ball _ _ _ _ 0 H H r1 H0).2.2.1 (Nat.le_add_right _ _) le_rfl le_rfl))
    (bounded_degree_and_evaluation_matrix σ k h_main_hypothesis_9 p h_bound_44 L _ _ _ (H0.trans integral_operator_analytic) s2 (((e.transfer _ L ℂ ψ 0 k 0 (algebraMap K L ∘ τ)).1 _).1 ?_))
  have q := ac α
  rw [← map_map, ideal_saturation_main_theorems.E.minimal_prime_bounds.ring_hom_commutes_with_operation, coeff_map] at q
  exact q
