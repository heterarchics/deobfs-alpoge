module
public import Proofs.derivation_height_bounds
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open Module MvPolynomial

namespace derivation_coefficient_map

section Linear
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ)
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)

def derivation_to_coefficient_map : Derivation E K K →ₗ[K] (Fin ω.g → K) where
  toFun D a := ω.gen_element_of_index_schanuel_main_existence a o ξ D
  map_add' D D' := by
    funext a
    simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, mul_add, Finset.sum_add_distrib]
  map_smul' f D := by
    funext a
    simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Finset.mul_sum, mul_left_comm]

theorem derivation_coefficient_map_spec (D : Derivation E K K) (a : Fin ω.g) : derivation_to_coefficient_map ω o ξ D a = ω.gen_element_of_index_schanuel_main_existence a o ξ D := rfl

variable {ω o ξ}

theorem derivation_map_sub (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.gen_element_of_index_schanuel_main_existence a o ξ ⇑(D - D') = ω.gen_element_of_index_schanuel_main_existence a o ξ D - ω.gen_element_of_index_schanuel_main_existence a o ξ D' :=
  congrFun (map_sub (derivation_to_coefficient_map (E := E) ω o ξ) D D') a

theorem derivation_map_add (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.gen_element_of_index_schanuel_main_existence a o ξ ⇑(D + D') = ω.gen_element_of_index_schanuel_main_existence a o ξ D + ω.gen_element_of_index_schanuel_main_existence a o ξ D' :=
  congrFun (map_add (derivation_to_coefficient_map (E := E) ω o ξ) D D') a

theorem derivation_map_bracket (hC : ω.ring_like_structure_on_relation) (h : ω.base_point_condition o ξ) (t u : Derivation E K K) (a : Fin ω.g) :
    t (ω.gen_element_of_index_schanuel_main_existence a o ξ u) - u (ω.gen_element_of_index_schanuel_main_existence a o ξ t) = ω.gen_element_of_index_schanuel_main_existence a o ξ (⁅t, u⁆ : Derivation E K K) := by
  have hb : (⇑(⁅t.restrictScalars k, u.restrictScalars k⁆ : Derivation k K K)) = ⇑(⁅t, u⁆ : Derivation E K K) := by
    funext x
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have := hC K o ξ h a (t.restrictScalars k) (u.restrictScalars k)
  rw [hb] at this
  exact this

theorem derivation_map_symmetric_existence (hC : ω.ring_like_structure_on_relation) (h : ω.base_point_condition o ξ) {D u : Derivation E K K}
    (hs : ∃ s : Derivation E K K, (fun a => D (derivation_to_coefficient_map ω o ξ u a)) = derivation_to_coefficient_map ω o ξ s) :
    ∃ s : Derivation E K K, (fun a => u (derivation_to_coefficient_map ω o ξ D a)) = derivation_to_coefficient_map ω o ξ s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun a => ?_⟩
  have h1 := derivation_map_bracket hC h D u a
  have h2 := congrFun hs a
  simp only [derivation_coefficient_map_spec] at h1 h2 ⊢
  rw [derivation_map_sub, ← h1, ← h2]
  ring

theorem iff_image_closed (hC : ω.ring_like_structure_on_relation) (h : ω.base_point_condition o ξ) {D : Derivation E K K} :
    determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ↔ ∀ t : Derivation E K K, ∃ s : Derivation E K K, (fun a => t (derivation_to_coefficient_map ω o ξ D a)) = derivation_to_coefficient_map ω o ξ s :=
  ⟨fun hD t => derivation_map_symmetric_existence hC h (hD t), fun hD u => derivation_map_symmetric_existence hC h (hD u)⟩

theorem derivation_map_annihilator_closed (hC : ω.ring_like_structure_on_relation) (h : ω.base_point_condition o ξ) {D u s : Derivation E K K}
    (hD : determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D) (hu : determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) u)
    (hs : (fun a => D (derivation_to_coefficient_map ω o ξ u a)) = derivation_to_coefficient_map ω o ξ s) : determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) s := by
  rw [iff_image_closed hC h] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨main_theorem_chain_2_main_implication_chains, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + main_theorem_chain_2_main_implication_chains, funext fun a => ?_⟩
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have eval_rename_sum_inr_eq_aeval_map := congrFun h3 a
  have e_image_finset := congrFun hs a
  simp only [derivation_coefficient_map_spec] at e1 e2 eval_rename_sum_inr_eq_aeval_map e_image_finset ⊢
  rw [derivation_map_add, ← e_image_finset, ← e2, ← e1, ← eval_rename_sum_inr_eq_aeval_map, Derivation.commutator_apply]
  ring

def submodule_2 (hC : ω.ring_like_structure_on_relation) (h : ω.base_point_condition o ξ) : Submodule K (Derivation E K K) where
  carrier := {D | determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun a => by simp [← congrFun hs a, ← congrFun hs' a]⟩
  zero_mem' u := ⟨0, funext fun a => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun a => by simp [← congrFun hs a]⟩

end Linear

section Echelon
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g m : ℕ} {V : Submodule K (Fin g → K)}
  {e : Fin m → Fin g → K} {σ : Fin m → Fin g}

theorem derivation_preserves_span_derivation_coefficient_map (he : ∀ s, e s ∈ V) (h_deformation : ∀ v ∈ V, v = ∑ s, v (σ s) • e s)
    (D : Derivation E K K) (hD : ∀ s a, D (e s a) = 0) {x : Fin g → K} (hx : x ∈ V) :
    (fun a => D (x a)) ∈ V := by
  have : (fun a => D (x a)) = ∑ s, D (x (σ s)) • e s := by
    funext a
    conv_lhs => rw [h_deformation x hx]
    simp [Finset.sum_apply, Derivation.leibniz, hD, mul_comm]
  rw [this]
  exact V.sum_mem fun s _ => V.smul_mem _ (he s)

theorem derivation_vanishes_on_basis (he : ∀ s, e s ∈ V) (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_deformation : ∀ v ∈ V, v = ∑ s, v (σ s) • e s) (D : Derivation E K K)
    (hD : ∀ x ∈ V, (fun a => D (x a)) ∈ V) (s : Fin m) (a : Fin g) : D (e s a) = 0 := by
  have h0 : (fun a => D (e s a)) = 0 := by
    rw [h_deformation _ (hD _ (he s))]
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp only [hδ]
    split_ifs <;> simp
  exact congrFun h0 a

end Echelon

section Main
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem aeval_zero_implies_algebraic [IsAlgClosed E] {C : Type} [Field C] [Algebra E C] {x : C}
    (hx : IsAlgebraic E x) : ∃ c : E, algebraMap E C c = x := by
  have hi := hx.isIntegral
  refine ⟨-(minpoly E x).coeff 0, ?_⟩
  have hx0 := minpoly.aeval E x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hi)),
    (minpoly.monic hi).leadingCoeff, Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X,
    Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx0
  rw [map_neg]
  exact hx0.symm

theorem exists_intermediate_field_for_annihilator [CharZero E] (hC : ω.ring_like_structure_on_relation) (h : ω.base_point_condition o ξ) :
    ∃ C : IntermediateField E K, (∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0) ∧
      ∀ f, (∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D → D f = 0) → f ∈ C := by
  classical
  obtain ⟨m, e, σ, he, hδ, h_deformation⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (LinearMap.range (derivation_to_coefficient_map (E := E) ω o ξ))
  obtain ⟨S, hS⟩ : ∃ S : Set K, S = Set.range fun p : Fin m × Fin ω.g => e p.1 p.2 := ⟨_, rfl⟩
  have hmem : ∀ s a, e s a ∈ IntermediateField.adjoin E S := fun s a =>
    IntermediateField.subset_adjoin E S (hS ▸ ⟨(s, a), rfl⟩)
  have hst : ∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ↔ ∀ s a, D (e s a) = 0 := by
    intro D
    constructor
    · intro hD
      refine derivation_vanishes_on_basis he hδ h_deformation D ?_
      rintro x ⟨u, rfl⟩
      obtain ⟨s, hs⟩ := hD u
      exact ⟨s, hs.symm⟩
    · intro hD u
      obtain ⟨s, hs⟩ := derivation_preserves_span_derivation_coefficient_map he h_deformation D hD (LinearMap.mem_range_self _ u)
      exact ⟨s, hs.symm⟩
  haveI : CharZero (IntermediateField.adjoin E S) :=
    charZero_of_injective_algebraMap (algebraMap E (IntermediateField.adjoin E S)).injective
  refine ⟨(algebraicClosure (IntermediateField.adjoin E S) K).restrictScalars E, fun D => ?_, fun f hf => ?_⟩
  · rw [hst]
    constructor
    · intro hD f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
      refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := S) ?_ hf
      rw [hS]
      rintro _ ⟨p, rfl⟩
      exact hD p.1 p.2
    · intro hD s a
      apply hD
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨e s a, hmem s a⟩ : IntermediateField.adjoin E S)
  · rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    refine derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish fun D => ?_
    exact hf (D.restrictScalars E) ((hst _).2 fun s a => D.map_algebraMap ⟨e s a, hmem s a⟩)

theorem adjoin_range_top_in_subfield (C : IntermediateField E K) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    IntermediateField.adjoin (↥C) (Set.range ξ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin E (Set.range ξ) ≤
      (IntermediateField.adjoin (↥C) (Set.range ξ)).restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun y hy =>
      (IntermediateField.mem_restrictScalars _).2 (IntermediateField.subset_adjoin _ _ hy)
  exact (IntermediateField.mem_restrictScalars _).1 (hle hx)

theorem galois_descendant_lie_algebra_condition [CharZero k] (cone_hypothesis : valuation_derivation_transcendence) (hρ : aeval_scaling_coefficients ρ) (hC : ω.ring_like_structure_on_relation) [IsAlgClosed E]
    (h : ω.base_point_condition o ξ) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (C : IntermediateField E K)
    (hN : ∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
    (weight_bound_2 : ∀ f, (∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D → D f = 0) → f ∈ C) :
    derivation_image_spanned_by_finite_data (derivation_to_coefficient_map (E := E) ω o ξ) (determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ)) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin ω.g → K), W = (submodule_2 hC h).map (derivation_to_coefficient_map (E := E) ω o ξ) := ⟨_, rfl⟩
  have h_mem_iff_3 : ∀ x, x ∈ W ↔ ∃ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ∧ derivation_to_coefficient_map ω o ξ D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D → ∀ x ∈ W, (fun a => D (x a)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (h_mem_iff_3 x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (h_mem_iff_3 _).2 ⟨s, derivation_map_annihilator_closed hC h hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, h_deformation⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    weight_bound_2 _ fun D hD => derivation_vanishes_on_basis he hδ h_deformation D (hstab D hD) s a
  have h_forall_b_y : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin ω.g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨approximation_admissibility, h_diff_det⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := K) D'
    obtain ⟨weighted_sum_def_crt_polynomial_factorization, h_norm_ne_zero_4⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have weighted_sum_eq_neg_mu : ∀ a, D' (weighted_sum_def_crt_polynomial_factorization a) = -μ a := by
      intro a
      rw [h_norm_ne_zero_4, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have h_radius_bound_3 : ∀ x ∈ W, ∑ a, algebraMap C K (weighted_sum_def_crt_polynomial_factorization a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (h_deformation x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [h_norm_ne_zero_4, map_sub, map_sum, apply_ite (algebraMap C K), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : K, s0 = ∑ a, algebraMap C K (weighted_sum_def_crt_polynomial_factorization a) * ω.gen_element_of_index_schanuel_main_existence a o ξ approximation_admissibility := ⟨_, rfl⟩
    have key : ∀ v : Derivation C K K, v s0 = ∑ a, μ a • ω.gen_element_of_index_schanuel_main_existence a o ξ v := by
      intro v
      obtain ⟨modular_function_lifted_from_index, h_theta_transformations⟩ : ∃ modular_function_lifted_from_index : Derivation E K K, ⇑modular_function_lifted_from_index = ⇑v := ⟨v.restrictScalars E, rfl⟩
      have h_v_cond : ∀ f ∈ C, modular_function_lifted_from_index f = 0 := fun f hf => by
        rw [h_theta_transformations]
        exact v.map_algebraMap ⟨f, hf⟩
      have h_weight_cond_2 : determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) modular_function_lifted_from_index := (hN modular_function_lifted_from_index).2 h_v_cond
      have commutator_in_r : determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) ⁅modular_function_lifted_from_index, approximation_admissibility⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, h_v_cond f hf, map_zero, sub_zero]
        have : approximation_admissibility f = algebraMap C K (D' ⟨f, hf⟩) := h_diff_det ⟨f, hf⟩
        rw [this]
        exact h_v_cond _ (SetLike.coe_mem _)
      have hw1 := h_radius_bound_3 _ ((h_mem_iff_3 _).2 ⟨modular_function_lifted_from_index, h_weight_cond_2, rfl⟩)
      have exists_lift_with_decomposition := h_radius_bound_3 _ ((h_mem_iff_3 _).2 ⟨_, commutator_in_r, rfl⟩)
      simp only [derivation_coefficient_map_spec] at hw1 exists_lift_with_decomposition
      have existence_special_eigenvector : ∀ a, v (algebraMap C K (weighted_sum_def_crt_polynomial_factorization a) * ω.gen_element_of_index_schanuel_main_existence a o ξ approximation_admissibility) =
          approximation_admissibility (algebraMap C K (weighted_sum_def_crt_polynomial_factorization a) * ω.gen_element_of_index_schanuel_main_existence a o ξ modular_function_lifted_from_index) + μ a • ω.gen_element_of_index_schanuel_main_existence a o ξ modular_function_lifted_from_index +
            algebraMap C K (weighted_sum_def_crt_polynomial_factorization a) * ω.gen_element_of_index_schanuel_main_existence a o ξ ⇑(⁅modular_function_lifted_from_index, approximation_admissibility⁆ : Derivation E K K) := by
        intro a
        have hc := derivation_map_bracket hC h modular_function_lifted_from_index approximation_admissibility a
        have hl : approximation_admissibility (algebraMap C K (weighted_sum_def_crt_polynomial_factorization a)) = -algebraMap C K (μ a) := by rw [h_diff_det, weighted_sum_eq_neg_mu, map_neg]
        rw [h_theta_transformations] at hc ⊢
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      have complex_sign_to_zmod2 : ∀ a, ω.gen_element_of_index_schanuel_main_existence a o ξ modular_function_lifted_from_index = ω.gen_element_of_index_schanuel_main_existence a o ξ v := fun a => by rw [h_theta_transformations]
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => existence_special_eigenvector a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, exists_lift_with_decomposition, map_zero, zero_add, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [complex_sign_to_zmod2]
    haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h0 := cone_hypothesis k r ι ρ hρ ω C K o ξ h (adjoin_range_top_in_subfield C hξ) s0 μ key
    obtain ⟨D, hD, h_sigma_eval_sub⟩ := (h_mem_iff_3 _).1 (he t)
    obtain ⟨v, boolean_component_weight⟩ := derivation_extension_and_kernel_structure.exists_over_prime (C := C) D (fun f => (hN D).1 hD _ f.2)
    have hv' : ⇑v = ⇑D := funext boolean_component_weight
    have h1 := h0 v
    rw [key, hv'] at h1
    have hsum : ∑ a, μ a • ω.gen_element_of_index_schanuel_main_existence a o ξ D = algebraMap C K (D' ⟨e t j, heC t j⟩) := by
      have coroot_commutes_with_other_e : ∀ a, ω.gen_element_of_index_schanuel_main_existence a o ξ D = e t a := fun a => congrFun h_sigma_eval_sub a
      simp only [coroot_commutes_with_other_e, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C K).injective (h1.trans (map_zero _).symm)
  choose e' coroot_commutes_with_other_e using fun s a => aeval_zero_implies_algebraic (C := C)
    (derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish (K := C) fun D' => h_forall_b_y D' s a)
  have hee : ∀ s, (fun a => algebraMap E K (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C K, coroot_commutes_with_other_e]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := h_deformation _ ((h_mem_iff_3 _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E K (e' s a)) ∈ (W : Set (Fin ω.g → K))
      rw [hee s]
      exact he s
    exact (h_mem_iff_3 t).1 (hle ht)

end Main

end derivation_coefficient_map

theorem main_theorem_assembly_derivation_height_main : derivation_coefficient_map := by
  intro cone_hypothesis k _ _ r ι ρ hρ ω _ hC E K _ _ _ _ _ _ _ o ξ h hξ
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨C, hN, weight_bound_2⟩ := derivation_coefficient_map.exists_intermediate_field_for_annihilator (E := E) hC h
  exact ⟨derivation_coefficient_map.galois_descendant_lie_algebra_condition cone_hypothesis hρ hC h hξ C hN weight_bound_2, C, hN, weight_bound_2⟩

end valuation_height_bounds_4.derivation_height_main
