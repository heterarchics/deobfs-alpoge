module
public import Proofs.linear_system_equivalence
public import Proofs.transcendence_setup
public import Proofs.projective_aeval_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_basis_and_linear_systems
open MvPolynomial

variable (S : number_field_setup) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

theorem derivation_evaluation_formula_derivation_basis_and_linear_systems {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (opaque_X_property_from_group_data : S.ω.base_point_condition o ξ)
    (hP : P.compatibility_condition_extension_data_boundedness ξ) (D : Derivation S.E Ω Ω) (a : Fin S.ω.g) :
    S.derivation_component D P a = ∑ l, aeval ξ (S.ω.c a o l) * D (ξ l) := by
  change S.G.submodule_x S.homogeneous a (D.restrictScalars S.k) P = _
  rw [gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a _ hP opaque_X_property_from_group_data]
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.coe_restrictScalars]

theorem chain_factorization {g : ℕ} {θ : S.k} {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C) :
    ∃ (n : ℕ) (D : Fin n → Derivation S.E Ω Ω) (e : Fin n → Fin S.ω.g → S.E) (σ : Fin n → Fin S.ω.g),
      (∀ i j, e i (σ j) = if i = j then 1 else 0) ∧
      (∀ i a, algebraMap S.E Ω (e i a) ∈
        IntermediateField.adjoin ℚ (Set.range fun x : Fin Γ.p × Fin S.ω.g => algebraMap S.E Ω (Γ.lam x.1 x.2))) ∧
      (∀ i, S.derivation_component (D i) P = fun a => algebraMap S.E Ω (e i a)) ∧
      (∀ i j, D i (algebraMap C Ω (Γ.u j)) = 0) ∧
      ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
        D' = ∑ s, S.derivation_component D' P (σ s) • D s := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let F₀ : IntermediateField ℚ S.E :=
    IntermediateField.adjoin ℚ (Set.range fun x : Fin Γ.p × Fin S.ω.g => Γ.lam x.1 x.2)
  let A : Fin Γ.p → Fin S.ω.g → F₀ := fun i b => ⟨Γ.lam i b, IntermediateField.subset_adjoin _ _ ⟨(i, b), rfl⟩⟩
  obtain ⟨m, e₀, σ, hδ, existence_of_differentiable_determinant_function⟩ := linear_system_solution_equivalence A
  let e : Fin m → Fin S.ω.g → S.E := fun s a => (e₀ s a : S.E)
  have h_exp_eq_2 : ∀ i j, e i (σ j) = if i = j then 1 else 0 := fun i j => by
    simp only [e, hδ i j]
    split_ifs <;> rfl
  have is_homogeneous_2 : ∀ s i, ∑ b, Γ.lam i b * e s b = 0 := by
    intro s i
    have hrep : ∀ b, e s b = ∑ s', e s (σ s') * algebraMap F₀ S.E (e₀ s' b) := fun b => by
      rw [Finset.sum_eq_single s (fun s' _ hs' => by rw [h_exp_eq_2, if_neg fun h => hs' h.symm, zero_mul])
        (by simp), h_exp_eq_2, if_pos rfl, one_mul]
      rfl
    exact (existence_of_differentiable_determinant_function S.E (e s)).2 hrep i
  choose D hD using fun s => (Γ.constant (e s)).1 (is_homogeneous_2 s)
  have h_dual_deriv_2 : ∀ s j, D s (algebraMap C Ω (Γ.u j)) = 0 := fun s => (Γ.kernel (D s)).2 fun i => by
    rw [hD s]
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, is_homogeneous_2 s i, map_zero]
  have hmem : ∀ s a, algebraMap S.E Ω (e s a) ∈
      IntermediateField.adjoin ℚ (Set.range fun x : Fin Γ.p × Fin S.ω.g => algebraMap S.E Ω (Γ.lam x.1 x.2)) := by
    intro s a
    let φ := IsScalarTower.toAlgHom ℚ S.E Ω
    have h : φ (e s a) ∈ F₀.map φ := (IntermediateField.mem_map F₀).2 ⟨_, (e₀ s a).2, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
    exact h
  refine ⟨m, D, e, σ, h_exp_eq_2, hmem, hD, h_dual_deriv_2, fun D' hD' => ?_⟩
  have hk := (Γ.kernel D').1 hD'
  letI : Algebra F₀ Ω := ((algebraMap S.E Ω).comp (algebraMap F₀ S.E)).toAlgebra
  have boolean_component_weight := (existence_of_differentiable_determinant_function Ω (S.derivation_component D' P)).1 fun i => by
    have h := hk i
    simp only [Algebra.smul_def] at h
    exact h
  have hsum : ∀ (f : Fin m → Derivation S.E Ω Ω) (t : Ω), (∑ i, f i) t = ∑ i, f i t := fun f t => by
    change ((∑ i, f i : Derivation S.E Ω Ω) : Ω →ₗ[S.E] Ω) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  set v : Fin S.ω.g → Ω := S.derivation_component D' P with v_def_2
  let D'' : Derivation S.E Ω Ω := D' - ∑ s, v (σ s) • D s
  have size_l_bound : ∀ x, D'' x = D' x - ∑ s, v (σ s) * D s x := fun x => by
    simp only [D'', Derivation.sub_apply, hsum, Derivation.smul_apply, smul_eq_mul]
  have h0 : ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a o ξ (D''.restrictScalars S.k) = 0 := by
    intro a
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.coe_restrictScalars, size_l_bound, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ s, ∑ l, aeval ξ (S.ω.c a o l) * (v (σ s) * D s (ξ l)) = v (σ s) * algebraMap S.E Ω (e s a) :=
      fun s => by
        rw [← congrFun (hD s) a, derivation_evaluation_formula_derivation_basis_and_linear_systems S Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds Γ.map_4, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    simp only [h1]
    rw [← derivation_evaluation_formula_derivation_basis_and_linear_systems S Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds Γ.map_4, sub_eq_zero]
    exact boolean_component_weight a
  have xi_ne_zero := S.spanning Ω o ξ Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds (D''.restrictScalars S.k) h0
  have hu0 : ∀ j, D'' (algebraMap C Ω (Γ.u j)) = 0 := fun j => by
    rw [size_l_bound, hD' j, Finset.sum_eq_zero fun s _ => by rw [h_dual_deriv_2 s j, mul_zero], sub_zero]
  have house_zero_eq_zero_house_function_and_theta_polynomials : D'' = 0 := by
    ext x
    rw [Derivation.zero_apply]
    refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D''.restrictScalars ℚ)
      (S := Set.range (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)) ?_
      (Γ.basis.isAlgebraic_field.isAlgebraic x)
    rintro _ ⟨j | t, rfl⟩
    · exact hu0 j
    · exact xi_ne_zero t
  exact sub_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials

end valuation_height_bounds_4.derivation_height_main.derivation_basis_and_linear_systems
