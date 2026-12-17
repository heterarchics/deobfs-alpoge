import Mathlib
import Proofs.transcendence_approximation
import Proofs.sigma_eval_separation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.B

open Filter Topology MvPolynomial
open ideal_geometry_conjectures.Z (matrix_entrywise_analytic_complex_structure_analytic_matrices unit_interval)

noncomputable section

abbrev separating_model_data (n : ℕ) : Type := (Fin n × Fin 4) ⊕ ((Fin n × Fin 4) ⊕ Unit)

def local_index_type {n : ℕ} (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (i : Fin n) : Fin 4 → matrix_entrywise_analytic_complex_structure_analytic_matrices :=
  ![sigma_k_component (z i) (hasFDeriv_im_of_hasDerivAt i), sigma_k1_component (z i) (hasFDeriv_im_of_hasDerivAt i), sigma_k2_component (z i) (hasFDeriv_im_of_hasDerivAt i), sigma_k3_component (z i) (hasFDeriv_im_of_hasDerivAt i)]

def construct_M_F [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] {n : ℕ} (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im)
    (e2_product_positive : Fin n → Fin 4 → ℂ) : separating_model_data n → FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices :=
  Sum.elim (fun p => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices _ (local_index_type z hasFDeriv_im_of_hasDerivAt p.1 p.2))
    (Sum.elim (fun p => algebraMap ℂ _ (e2_product_positive p.1 p.2)) fun _ => algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices _ real_embedding)

def option_to_index {n : ℕ} (q : Option (Fin n)) : separating_model_data n := q.elim (.inr (.inr ())) fun b => .inl (b, 0)

def select_element {n : ℕ} (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (q : Option (Fin n)) : matrix_entrywise_analytic_complex_structure_analytic_matrices :=
  q.elim real_embedding fun b => sigma_k_component (z b) (hasFDeriv_im_of_hasDerivAt b)

theorem eval_eq_algebra_map_select [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] {n : ℕ} (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im)
    (e2_product_positive : Fin n → Fin 4 → ℂ) (q : Option (Fin n)) :
    construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive (option_to_index q) = algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices _ (select_element z hasFDeriv_im_of_hasDerivAt q) := by cases q <;> rfl

theorem eval_at_point_select {n : ℕ} (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (s : unit_interval)
    (q : Option (Fin n)) : eval_at_point_sigma_embedding_derivations s (select_element z hasFDeriv_im_of_hasDerivAt q) = galois_orbit_finiteness_2 z q s := by cases q <;> rfl

theorem eval_algebra_map_complex (s : unit_interval) (c : ℂ) : eval_at_point_sigma_embedding_derivations s (algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices c) = c := rfl

theorem alg_hom_preserves_nonzero [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] {k : IntermediateField ℚ ℂ} {E : IntermediateField k (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)}
    (φ : E →ₐ[k] ℂ) {u : E} (h : (u : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) ≠ 0) : φ u ≠ 0 := fun h' =>
  h (by simp [(map_eq_zero φ).1 h'])

variable [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] {n : ℕ} {k : IntermediateField ℚ ℂ}

set_option maxHeartbeats 800000 in
theorem derivation_cross_ratio_identity_sigma_embedding_derivations (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (e2_product_positive : Fin n → Fin 4 → ℂ)
    (zero_pos_def : Derivation ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices))
    (hD0 : ∀ f : matrix_entrywise_analytic_complex_structure_analytic_matrices, ∃ g : matrix_entrywise_analytic_complex_structure_analytic_matrices, (g : unit_interval → ℂ) = ideal_geometry_conjectures.Z.dot_product_eval f ∧
      zero_pos_def (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) f) = algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) g)
    {E : IntermediateField k (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : separating_model_data n → E)
    (hy1 : ∀ j, (y' j : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) = construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive j)
    (l_ne_one : ∀ j, (l' j : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) = zero_pos_def (construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (s0 : unit_interval) (i : Fin n) :
    elliptic_curve_derivation_condition D (φ (y' (.inl (i, 0)))) (φ (y' (.inl (i, 1)))) (φ (y' (.inl (i, 2)))) (φ (y' (.inl (i, 3)))) := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    refine alg_hom_preserves_nonzero φ ?_
    push_cast [hy1]
    exact discriminant_nonzero_sigma_embedding_derivations (z i) (hasFDeriv_im_of_hasDerivAt i) s0
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 1)) : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) =
      ((l' (.inl (i, 0)) * (y' (.inl (i, 1)) ^ 2 - y' (.inl (i, 2))) : E) : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) by
        push_cast [l_ne_one, hy1]; exact (derivation_sigma_relations zero_pos_def hD0 (z i) (hasFDeriv_im_of_hasDerivAt i)).1))
    simpa only [map_mul, map_sub, map_pow] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 2)) : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) =
      ((l' (.inl (i, 0)) * (4 * (y' (.inl (i, 1)) * y' (.inl (i, 2)) - y' (.inl (i, 3)))) : E) :
        FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) by
        push_cast [l_ne_one, hy1]; exact (derivation_sigma_relations zero_pos_def hD0 (z i) (hasFDeriv_im_of_hasDerivAt i)).2.1))
    simpa only [map_mul, map_sub, map_ofNat] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 3)) : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) =
      ((l' (.inl (i, 0)) * (6 * (y' (.inl (i, 1)) * y' (.inl (i, 3)) - y' (.inl (i, 2)) ^ 2)) : E) :
        FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) by
        push_cast [l_ne_one, hy1]; exact (derivation_sigma_relations zero_pos_def hD0 (z i) (hasFDeriv_im_of_hasDerivAt i)).2.2))
    simpa only [map_mul, map_sub, map_ofNat, map_pow] using this

set_option synthInstance.maxHeartbeats 200000 in
theorem derivation_vanishes_iff_constant (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (e2_product_positive : Fin n → Fin 4 → ℂ)
    (zero_pos_def : Derivation ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices))
    (existence_of_differentiable_determinant_function : ∀ u : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices, zero_pos_def u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) c = u)
    {E : IntermediateField k (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : separating_model_data n → E)
    (l_ne_one : ∀ j, (l' j : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) = zero_pos_def (construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) : D (φ (y' (.inl (i, 0)))) = 0 ↔ ∃ c, ∀ s, (z i : unit_interval → ℂ) s = c := by
  rw [hD, map_eq_zero, ← ZeroMemClass.coe_eq_zero, l_ne_one]
  show zero_pos_def (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (sigma_k_component (z i) (hasFDeriv_im_of_hasDerivAt i))) = 0 ↔ _
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := existence_of_differentiable_determinant_function _ h
    rw [IsScalarTower.algebraMap_apply ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)] at hd
    have h2 := IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) hd
    refine ⟨12 * d / (2 * Real.pi * Complex.I), fun s => ?_⟩
    have h3 := congrArg (eval_at_point_sigma_embedding_derivations s) h2
    rw [eval_algebra_map_complex, sigma_k0_eval_eq] at h3
    rw [eq_div_iff hκ, h3]
    simp only [commuting_subalgebra_def]
    ring
  · rintro ⟨c, hc⟩
    have e : sigma_k_component (z i) (hasFDeriv_im_of_hasDerivAt i) = algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (2 * Real.pi * Complex.I * c / 12) := eval_separates_points fun s => by
      rw [eval_algebra_map_complex, sigma_k0_eval_eq]
      simp only [commuting_subalgebra_def, hc s]
    rw [e, ← IsScalarTower.algebraMap_apply, zero_pos_def.map_algebraMap]

theorem constant_sequence_in_subring (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (e2_product_positive : Fin n → Fin 4 → ℂ)
    (zero_pos_def : Derivation ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices))
    {E : IntermediateField k (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : separating_model_data n → E)
    (l_ne_one : ∀ j, (l' j : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) = zero_pos_def (construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) (e : Fin 4) : D (φ (y' (.inr (.inl (i, e))))) = 0 := by
  rw [hD]
  have : l' (.inr (.inl (i, e))) = 0 := Subtype.ext (by
    rw [l_ne_one, ZeroMemClass.coe_zero]
    exact zero_pos_def.map_algebraMap _)
  rw [this, map_zero]

theorem linear_fraction_identity_sigma_embedding_derivations (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (e2_product_positive : Fin n → Fin 4 → ℂ)
    {E : IntermediateField k (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)} (φ : E →ₐ[k] ℂ) (y' : separating_model_data n → E)
    (hy1 : ∀ j, (y' j : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) = construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive j) (s0 : unit_interval) (i : Fin n) (o : Option (Fin n))
    (hmo : ∀ s, e2_product_positive i 2 * galois_orbit_finiteness_2 z o s + e2_product_positive i 3 ≠ 0 ∧
      commuting_subalgebra_def (z i) s * (e2_product_positive i 2 * galois_orbit_finiteness_2 z o s + e2_product_positive i 3) = e2_product_positive i 0 * galois_orbit_finiteness_2 z o s + e2_product_positive i 1) :
    φ (y' (.inr (.inl (i, 2)))) * φ (y' (option_to_index o)) + φ (y' (.inr (.inl (i, 3)))) ≠ 0 ∧
      φ (y' (.inl (i, 0))) * (φ (y' (.inr (.inl (i, 2)))) * φ (y' (option_to_index o)) + φ (y' (.inr (.inl (i, 3))))) =
        φ (y' (.inr (.inl (i, 0)))) * φ (y' (option_to_index o)) + φ (y' (.inr (.inl (i, 1)))) := by
  have hAn : sigma_k_component (z i) (hasFDeriv_im_of_hasDerivAt i) * (algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (e2_product_positive i 2) * select_element z hasFDeriv_im_of_hasDerivAt o + algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (e2_product_positive i 3)) =
      algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (e2_product_positive i 0) * select_element z hasFDeriv_im_of_hasDerivAt o + algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (e2_product_positive i 1) := eval_separates_points fun s => by
    simp only [map_mul, map_add, eval_algebra_map_complex, eval_at_point_select, sigma_k0_eval_eq]
    exact (hmo s).2
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_add]
    refine alg_hom_preserves_nonzero φ ?_
    push_cast [hy1]
    rw [eval_eq_algebra_map_select]
    show algebraMap ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (e2_product_positive i 2) * _ + algebraMap ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (e2_product_positive i 3) ≠ 0
    rw [IsScalarTower.algebraMap_apply ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (e2_product_positive i 2),
      IsScalarTower.algebraMap_apply ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (e2_product_positive i 3), ← map_mul, ← map_add]
    refine eval_nonzero_implies_nonzero s0 ?_
    simp only [map_mul, map_add, eval_algebra_map_complex, eval_at_point_select]
    exact (hmo s0).1
  · have := congrArg φ (Subtype.ext (show
      ((y' (.inl (i, 0)) * (y' (.inr (.inl (i, 2))) * y' (option_to_index o) + y' (.inr (.inl (i, 3)))) : E) : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) =
      ((y' (.inr (.inl (i, 0))) * y' (option_to_index o) + y' (.inr (.inl (i, 1))) : E) : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) by
        push_cast [hy1]
        rw [eval_eq_algebra_map_select]
        have h := congrArg (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)) hAn
        simp only [map_mul, map_add, ← IsScalarTower.algebraMap_apply ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)] at h
        exact h))
    simpa only [map_mul, map_add] using this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem aeval_vanishing_iff (z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (e2_product_positive : Fin n → Fin 4 → ℂ)
    (hj : ∀ i, (fun s => ideal_geometry_conjectures.upper_half_part ((z i : unit_interval → ℂ) s)) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices)
    {E : IntermediateField k (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices)} (φ : E →ₐ[k] ℂ) (y' : separating_model_data n → E)
    (hy1 : ∀ j, (y' j : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) = construct_M_F z hasFDeriv_im_of_hasDerivAt e2_product_positive j) (s0 : unit_interval) (G : MvPolynomial (Fin n) k) :
    aeval (ideal_geometry_conjectures.append_five (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3))))) G = 0 ↔
      ∀ s, aeval (fun i => ideal_geometry_conjectures.upper_half_part ((z i : unit_interval → ℂ) s)) G = 0 := by
  let height_growth_seq : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices := fun i => ⟨_, hj i⟩
  let x_i_in_e : Fin n → E := fun i => 1728 * y' (.inl (i, 2)) ^ 3 / (y' (.inl (i, 2)) ^ 3 - y' (.inl (i, 3)) ^ 2)
  have e1 : ideal_geometry_conjectures.append_five (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3)))) = fun i => φ (x_i_in_e i) := by
    funext i; simp only [ideal_geometry_conjectures.append_five, x_i_in_e, map_div₀, map_mul, map_pow, map_sub, map_ofNat]
  have e2 : (fun i => E.val (x_i_in_e i)) = fun i => IsScalarTower.toAlgHom k matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (height_growth_seq i) := by
    funext i
    show ((x_i_in_e i : E) : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) = algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (height_growth_seq i)
    simp only [x_i_in_e]
    push_cast [hy1]
    exact j_invariant_formula_sigma_embedding_derivations (z i) (hasFDeriv_im_of_hasDerivAt i) s0 (height_growth_seq i) fun s => rfl
  rw [e1, ← comp_aeval_apply, map_eq_zero, ← map_eq_zero E.val, comp_aeval_apply, e2, ← comp_aeval_apply,
    map_eq_zero_iff _ (by exact IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices))]
  exact ⟨fun h s => by
      have := congrArg ((eval_at_point_sigma_embedding_derivations s).restrictScalars k) h
      rwa [map_zero, comp_aeval_apply] at this,
    fun h => eval_separates_points fun s => by
      have := comp_aeval_apply height_growth_seq ((eval_at_point_sigma_embedding_derivations s).restrictScalars k) G
      rw [AlgHom.restrictScalars_apply] at this
      rw [this, map_zero]
      exact h s⟩

end

end transcendence_approximation_main.B
