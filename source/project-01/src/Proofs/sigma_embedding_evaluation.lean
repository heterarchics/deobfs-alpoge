import Mathlib
import Proofs.transcendence_approximation
import Proofs.sigma_eval_separation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.B

open Filter Topology MvPolynomial
open ideal_geometry_conjectures.Z (height_growth_analytic unit_interval)

noncomputable section

abbrev extended_index_type_sieve_bilinear_intersection_axioms (n : ℕ) : Type := (Fin n × Fin 4) ⊕ ((Fin n × Fin 4) ⊕ Unit)

def local_index_type {n : ℕ} (z : Fin n → height_growth_analytic) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (i : Fin n) : Fin 4 → height_growth_analytic :=
  ![sigma_k_component (z i) (hasFDeriv_im_of_hasDerivAt i), sigma_k1_component (z i) (hasFDeriv_im_of_hasDerivAt i), sigma_k2_component (z i) (hasFDeriv_im_of_hasDerivAt i), sigma_k3_component (z i) (hasFDeriv_im_of_hasDerivAt i)]

def filtered_measure [IsDomain height_growth_analytic] {n : ℕ} (z : Fin n → height_growth_analytic) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im)
    (weighted_support_sup : Fin n → Fin 4 → ℂ) : extended_index_type_sieve_bilinear_intersection_axioms n → FractionRing height_growth_analytic :=
  Sum.elim (fun p => algebraMap height_growth_analytic _ (local_index_type z hasFDeriv_im_of_hasDerivAt p.1 p.2))
    (Sum.elim (fun p => algebraMap ℂ _ (weighted_support_sup p.1 p.2)) fun _ => algebraMap height_growth_analytic _ real_embedding)

def option_to_index {n : ℕ} (q : Option (Fin n)) : extended_index_type_sieve_bilinear_intersection_axioms n := q.elim (.inr (.inr ())) fun b => .inl (b, 0)

def select_element {n : ℕ} (z : Fin n → height_growth_analytic) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (q : Option (Fin n)) : height_growth_analytic :=
  q.elim real_embedding fun b => sigma_k_component (z b) (hasFDeriv_im_of_hasDerivAt b)

theorem eval_eq_algebra_map_select [IsDomain height_growth_analytic] {n : ℕ} (z : Fin n → height_growth_analytic) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im)
    (weighted_support_sup : Fin n → Fin 4 → ℂ) (q : Option (Fin n)) :
    filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup (option_to_index q) = algebraMap height_growth_analytic _ (select_element z hasFDeriv_im_of_hasDerivAt q) := by cases q <;> rfl

theorem eval_at_point_select {n : ℕ} (z : Fin n → height_growth_analytic) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (s : unit_interval)
    (q : Option (Fin n)) : bind1_into_constant_is_eval s (select_element z hasFDeriv_im_of_hasDerivAt q) = galois_orbit_finiteness_2 z q s := by cases q <;> rfl

theorem eval_algebra_map_complex (s : unit_interval) (c : ℂ) : bind1_into_constant_is_eval s (algebraMap ℂ height_growth_analytic c) = c := rfl

theorem alg_hom_preserves_nonzero [IsDomain height_growth_analytic] {k : IntermediateField ℚ ℂ} {E : IntermediateField k (FractionRing height_growth_analytic)}
    (φ : E →ₐ[k] ℂ) {u : E} (h : (u : FractionRing height_growth_analytic) ≠ 0) : φ u ≠ 0 := fun h' =>
  h (by simp [(map_eq_zero φ).1 h'])

variable [IsDomain height_growth_analytic] {n : ℕ} {k : IntermediateField ℚ ℂ}

set_option maxHeartbeats 800000 in
theorem derivation_cross_ratio_identity_sigma_embedding_derivations (z : Fin n → height_growth_analytic) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (weighted_support_sup : Fin n → Fin 4 → ℂ)
    (norm_quotient_bound : Derivation ℂ (FractionRing height_growth_analytic) (FractionRing height_growth_analytic))
    (hD0 : ∀ f : height_growth_analytic, ∃ g : height_growth_analytic, (g : unit_interval → ℂ) = ideal_geometry_conjectures.Z.pullback_section f ∧
      norm_quotient_bound (algebraMap height_growth_analytic (FractionRing height_growth_analytic) f) = algebraMap height_growth_analytic (FractionRing height_growth_analytic) g)
    {E : IntermediateField k (FractionRing height_growth_analytic)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : extended_index_type_sieve_bilinear_intersection_axioms n → E)
    (hy1 : ∀ j, (y' j : FractionRing height_growth_analytic) = filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup j)
    (l_ne_one : ∀ j, (l' j : FractionRing height_growth_analytic) = norm_quotient_bound (filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (s0 : unit_interval) (i : Fin n) :
    all_splitting_conditions D (φ (y' (.inl (i, 0)))) (φ (y' (.inl (i, 1)))) (φ (y' (.inl (i, 2)))) (φ (y' (.inl (i, 3)))) := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    refine alg_hom_preserves_nonzero φ ?_
    push_cast [hy1]
    exact discriminant_nonzero_sigma_embedding_derivations (z i) (hasFDeriv_im_of_hasDerivAt i) s0
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 1)) : FractionRing height_growth_analytic) =
      ((l' (.inl (i, 0)) * (y' (.inl (i, 1)) ^ 2 - y' (.inl (i, 2))) : E) : FractionRing height_growth_analytic) by
        push_cast [l_ne_one, hy1]; exact (derivation_sigma_relations norm_quotient_bound hD0 (z i) (hasFDeriv_im_of_hasDerivAt i)).1))
    simpa only [map_mul, map_sub, map_pow] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 2)) : FractionRing height_growth_analytic) =
      ((l' (.inl (i, 0)) * (4 * (y' (.inl (i, 1)) * y' (.inl (i, 2)) - y' (.inl (i, 3)))) : E) :
        FractionRing height_growth_analytic) by
        push_cast [l_ne_one, hy1]; exact (derivation_sigma_relations norm_quotient_bound hD0 (z i) (hasFDeriv_im_of_hasDerivAt i)).2.1))
    simpa only [map_mul, map_sub, map_ofNat] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 3)) : FractionRing height_growth_analytic) =
      ((l' (.inl (i, 0)) * (6 * (y' (.inl (i, 1)) * y' (.inl (i, 3)) - y' (.inl (i, 2)) ^ 2)) : E) :
        FractionRing height_growth_analytic) by
        push_cast [l_ne_one, hy1]; exact (derivation_sigma_relations norm_quotient_bound hD0 (z i) (hasFDeriv_im_of_hasDerivAt i)).2.2))
    simpa only [map_mul, map_sub, map_ofNat, map_pow] using this

set_option synthInstance.maxHeartbeats 200000 in
theorem derivation_vanishes_iff_constant (z : Fin n → height_growth_analytic) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (weighted_support_sup : Fin n → Fin 4 → ℂ)
    (norm_quotient_bound : Derivation ℂ (FractionRing height_growth_analytic) (FractionRing height_growth_analytic))
    (existence_of_differentiable_determinant_function : ∀ u : FractionRing height_growth_analytic, norm_quotient_bound u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing height_growth_analytic) c = u)
    {E : IntermediateField k (FractionRing height_growth_analytic)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : extended_index_type_sieve_bilinear_intersection_axioms n → E)
    (l_ne_one : ∀ j, (l' j : FractionRing height_growth_analytic) = norm_quotient_bound (filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) : D (φ (y' (.inl (i, 0)))) = 0 ↔ ∃ c, ∀ s, (z i : unit_interval → ℂ) s = c := by
  rw [hD, map_eq_zero, ← ZeroMemClass.coe_eq_zero, l_ne_one]
  show norm_quotient_bound (algebraMap height_growth_analytic (FractionRing height_growth_analytic) (sigma_k_component (z i) (hasFDeriv_im_of_hasDerivAt i))) = 0 ↔ _
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := existence_of_differentiable_determinant_function _ h
    rw [IsScalarTower.algebraMap_apply ℂ height_growth_analytic (FractionRing height_growth_analytic)] at hd
    have h2 := IsFractionRing.injective height_growth_analytic (FractionRing height_growth_analytic) hd
    refine ⟨12 * d / (2 * Real.pi * Complex.I), fun s => ?_⟩
    have h3 := congrArg (bind1_into_constant_is_eval s) h2
    rw [eval_algebra_map_complex, sigma_k0_eval_eq] at h3
    rw [eq_div_iff hκ, h3]
    simp only [action_e_n_k_definable]
    ring
  · rintro ⟨c, hc⟩
    have e : sigma_k_component (z i) (hasFDeriv_im_of_hasDerivAt i) = algebraMap ℂ height_growth_analytic (2 * Real.pi * Complex.I * c / 12) := eval_separates_points fun s => by
      rw [eval_algebra_map_complex, sigma_k0_eval_eq]
      simp only [action_e_n_k_definable, hc s]
    rw [e, ← IsScalarTower.algebraMap_apply, norm_quotient_bound.map_algebraMap]

theorem derivation_vanishes_on_secondary (z : Fin n → height_growth_analytic) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (weighted_support_sup : Fin n → Fin 4 → ℂ)
    (norm_quotient_bound : Derivation ℂ (FractionRing height_growth_analytic) (FractionRing height_growth_analytic))
    {E : IntermediateField k (FractionRing height_growth_analytic)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : extended_index_type_sieve_bilinear_intersection_axioms n → E)
    (l_ne_one : ∀ j, (l' j : FractionRing height_growth_analytic) = norm_quotient_bound (filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) (e : Fin 4) : D (φ (y' (.inr (.inl (i, e))))) = 0 := by
  rw [hD]
  have : l' (.inr (.inl (i, e))) = 0 := Subtype.ext (by
    rw [l_ne_one, ZeroMemClass.coe_zero]
    exact norm_quotient_bound.map_algebraMap _)
  rw [this, map_zero]

theorem linear_fraction_identity_sigma_embedding_derivations (z : Fin n → height_growth_analytic) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (weighted_support_sup : Fin n → Fin 4 → ℂ)
    {E : IntermediateField k (FractionRing height_growth_analytic)} (φ : E →ₐ[k] ℂ) (y' : extended_index_type_sieve_bilinear_intersection_axioms n → E)
    (hy1 : ∀ j, (y' j : FractionRing height_growth_analytic) = filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup j) (s0 : unit_interval) (i : Fin n) (o : Option (Fin n))
    (hmo : ∀ s, weighted_support_sup i 2 * galois_orbit_finiteness_2 z o s + weighted_support_sup i 3 ≠ 0 ∧
      action_e_n_k_definable (z i) s * (weighted_support_sup i 2 * galois_orbit_finiteness_2 z o s + weighted_support_sup i 3) = weighted_support_sup i 0 * galois_orbit_finiteness_2 z o s + weighted_support_sup i 1) :
    φ (y' (.inr (.inl (i, 2)))) * φ (y' (option_to_index o)) + φ (y' (.inr (.inl (i, 3)))) ≠ 0 ∧
      φ (y' (.inl (i, 0))) * (φ (y' (.inr (.inl (i, 2)))) * φ (y' (option_to_index o)) + φ (y' (.inr (.inl (i, 3))))) =
        φ (y' (.inr (.inl (i, 0)))) * φ (y' (option_to_index o)) + φ (y' (.inr (.inl (i, 1)))) := by
  have hAn : sigma_k_component (z i) (hasFDeriv_im_of_hasDerivAt i) * (algebraMap ℂ height_growth_analytic (weighted_support_sup i 2) * select_element z hasFDeriv_im_of_hasDerivAt o + algebraMap ℂ height_growth_analytic (weighted_support_sup i 3)) =
      algebraMap ℂ height_growth_analytic (weighted_support_sup i 0) * select_element z hasFDeriv_im_of_hasDerivAt o + algebraMap ℂ height_growth_analytic (weighted_support_sup i 1) := eval_separates_points fun s => by
    simp only [map_mul, map_add, eval_algebra_map_complex, eval_at_point_select, sigma_k0_eval_eq]
    exact (hmo s).2
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_add]
    refine alg_hom_preserves_nonzero φ ?_
    push_cast [hy1]
    rw [eval_eq_algebra_map_select]
    show algebraMap ℂ (FractionRing height_growth_analytic) (weighted_support_sup i 2) * _ + algebraMap ℂ (FractionRing height_growth_analytic) (weighted_support_sup i 3) ≠ 0
    rw [IsScalarTower.algebraMap_apply ℂ height_growth_analytic (FractionRing height_growth_analytic) (weighted_support_sup i 2),
      IsScalarTower.algebraMap_apply ℂ height_growth_analytic (FractionRing height_growth_analytic) (weighted_support_sup i 3), ← map_mul, ← map_add]
    refine nonzero_eval_implies_nonzero_in_fraction_ring s0 ?_
    simp only [map_mul, map_add, eval_algebra_map_complex, eval_at_point_select]
    exact (hmo s0).1
  · have := congrArg φ (Subtype.ext (show
      ((y' (.inl (i, 0)) * (y' (.inr (.inl (i, 2))) * y' (option_to_index o) + y' (.inr (.inl (i, 3)))) : E) : FractionRing height_growth_analytic) =
      ((y' (.inr (.inl (i, 0))) * y' (option_to_index o) + y' (.inr (.inl (i, 1))) : E) : FractionRing height_growth_analytic) by
        push_cast [hy1]
        rw [eval_eq_algebra_map_select]
        have h := congrArg (algebraMap height_growth_analytic (FractionRing height_growth_analytic)) hAn
        simp only [map_mul, map_add, ← IsScalarTower.algebraMap_apply ℂ height_growth_analytic (FractionRing height_growth_analytic)] at h
        exact h))
    simpa only [map_mul, map_add] using this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem aeval_vanishing_iff (z : Fin n → height_growth_analytic) (hasFDeriv_im_of_hasDerivAt : ∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) (weighted_support_sup : Fin n → Fin 4 → ℂ)
    (hj : ∀ i, (fun s => ideal_geometry_conjectures.upper_half_part ((z i : unit_interval → ℂ) s)) ∈ height_growth_analytic)
    {E : IntermediateField k (FractionRing height_growth_analytic)} (φ : E →ₐ[k] ℂ) (y' : extended_index_type_sieve_bilinear_intersection_axioms n → E)
    (hy1 : ∀ j, (y' j : FractionRing height_growth_analytic) = filtered_measure z hasFDeriv_im_of_hasDerivAt weighted_support_sup j) (s0 : unit_interval) (G : MvPolynomial (Fin n) k) :
    aeval (ideal_geometry_conjectures.append_five (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3))))) G = 0 ↔
      ∀ s, aeval (fun i => ideal_geometry_conjectures.upper_half_part ((z i : unit_interval → ℂ) s)) G = 0 := by
  let height_growth_seq : Fin n → height_growth_analytic := fun i => ⟨_, hj i⟩
  let x_i_in_e : Fin n → E := fun i => 1728 * y' (.inl (i, 2)) ^ 3 / (y' (.inl (i, 2)) ^ 3 - y' (.inl (i, 3)) ^ 2)
  have e1 : ideal_geometry_conjectures.append_five (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3)))) = fun i => φ (x_i_in_e i) := by
    funext i; simp only [ideal_geometry_conjectures.append_five, x_i_in_e, map_div₀, map_mul, map_pow, map_sub, map_ofNat]
  have e2 : (fun i => E.val (x_i_in_e i)) = fun i => IsScalarTower.toAlgHom k height_growth_analytic (FractionRing height_growth_analytic) (height_growth_seq i) := by
    funext i
    show ((x_i_in_e i : E) : FractionRing height_growth_analytic) = algebraMap height_growth_analytic (FractionRing height_growth_analytic) (height_growth_seq i)
    simp only [x_i_in_e]
    push_cast [hy1]
    exact j_invariant_formula_sigma_embedding_derivations (z i) (hasFDeriv_im_of_hasDerivAt i) s0 (height_growth_seq i) fun s => rfl
  rw [e1, ← comp_aeval_apply, map_eq_zero, ← map_eq_zero E.val, comp_aeval_apply, e2, ← comp_aeval_apply,
    map_eq_zero_iff _ (by exact IsFractionRing.injective height_growth_analytic (FractionRing height_growth_analytic))]
  exact ⟨fun h s => by
      have := congrArg ((bind1_into_constant_is_eval s).restrictScalars k) h
      rwa [map_zero, comp_aeval_apply] at this,
    fun h => eval_separates_points fun s => by
      have := comp_aeval_apply height_growth_seq ((bind1_into_constant_is_eval s).restrictScalars k) G
      rw [AlgHom.restrictScalars_apply] at this
      rw [this, map_zero]
      exact h s⟩

end

end transcendence_approximation_main.B
