module
public import Proofs.transcendence_setup
public import Proofs.derivation_coefficient_map_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.transcendence_derivation_height
open MvPolynomial

namespace adjoin_derivation_lift_2
variable (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

def pad_with_one (ξ : Fin (S.r + 1) → Ω) : Fin (S.r + 1) → IntermediateField.adjoin S.E (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem adjoin_subtype_cons_one_eq_top (ξ : Fin (S.r + 1) → Ω) :
    IntermediateField.adjoin S.E (Set.range (pad_with_one S ξ)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem aeval_gen_eq_aeval (ξ : Fin (S.r + 1) → Ω) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (pad_with_one S ξ) p : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem base_point_condition_preserved_under_lift {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (ho : S.ω.base_point_condition o ξ) :
    S.ω.base_point_condition o (pad_with_one S ξ) :=
  ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((aeval_gen_eq_aeval S ξ (S.ρ i)).trans (ho.2.2 i))⟩

def restrict_embedding_to_smaller_subalgebra {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) :
    Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)) where
  toFun x := ⟨D x, hD x x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [Derivation.leibniz])

theorem restricted_derivation_coercion {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ))
    (x : IntermediateField.adjoin S.E (Set.range ξ)) : (restrict_embedding_to_smaller_subalgebra S D hD x : Ω) = D x := rfl

theorem derivation_on_solution {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (D' : Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)))
    (hD : ∀ x, (D' x : Ω) = D x) (a : Fin S.ω.g) (o : Fin (S.r + 1)) :
    ((S.ω.gen_element_of_index_schanuel_main_existence a o (pad_with_one S ξ) D' : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = S.ω.gen_element_of_index_schanuel_main_existence a o ξ D := by
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, IntermediateField.coe_sum, IntermediateField.coe_mul, aeval_gen_eq_aeval, hD]
  rfl

theorem p_omega_derivation_identity {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (hP : P.compatibility_condition_extension_data_boundedness ξ)
    (ho : S.ω.base_point_condition o ξ) (D : Derivation S.E Ω Ω) (a : Fin S.ω.g) : S.derivation_component D P a = S.ω.gen_element_of_index_schanuel_main_existence a o ξ D := by
  rw [number_field_setup.derivation_component, gluing_data_structure_derivation_height_main.group_structure_data.p_map_decomposition S.G S.homogeneous a _ hP ho]
  rfl

end adjoin_derivation_lift_2

open adjoin_derivation_lift_2 in
theorem derivation_span_decomposition_transcendence_derivation_height (hCK : derivation_kernel_is_intermediate_field) (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.base_point_condition o ξ) (hP : P.compatibility_condition_extension_data_boundedness ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω) (σ : Fin q → Fin S.ω.g)
    (he : ∀ s, ∃ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
      D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) ∧ S.derivation_component D P = e s)
    (h_deformation : ∀ D : Derivation S.E Ω Ω, S.derivation_component D P = ∑ s, S.derivation_component D P (σ s) • e s) :
    ∃ (m : ℕ) (f : Fin m → Fin S.ω.g → S.E),
      (∀ j, ∃ D : Derivation S.E Ω Ω, S.derivation_component D P = fun a => algebraMap S.E Ω (f j a)) ∧
      ∀ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
        D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) → (∀ s a, D (e s a) = 0) →
        S.derivation_component D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  set K := IntermediateField.adjoin S.E (Set.range ξ) with h_k_def_2
  have h_good_axioms := (hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o (pad_with_one S ξ)
    (base_point_condition_preserved_under_lift S ho) (adjoin_subtype_cons_one_eq_top S ξ)).1
  obtain ⟨m, f, hf⟩ := h_good_axioms
  refine ⟨m, f, fun j => ?_, fun D hD h_forall_b_y => ?_⟩
  · obtain ⟨D', -, hD'⟩ := (hf fun a => algebraMap S.E K (f j a)).2
      (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨D, hD⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := Ω) D'
    refine ⟨D, funext fun a => ?_⟩
    rw [p_omega_derivation_identity S hP ho, ← derivation_on_solution S D D' (fun x => (hD x).symm) a o]
    exact congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hD'
  · set D' := restrict_embedding_to_smaller_subalgebra S D hD
    choose partition_product_lift hDs using he
    have hwe : ∀ s a, ((S.ω.gen_element_of_index_schanuel_main_existence a o (pad_with_one S ξ) (restrict_embedding_to_smaller_subalgebra S (partition_product_lift s) (hDs s).1) : K) : Ω) = e s a :=
      fun s a => (derivation_on_solution S (partition_product_lift s) _ (fun _ => rfl) a o).trans
        ((p_omega_derivation_identity S hP ho (partition_product_lift s) a).symm.trans (congrFun (hDs s).2 a))
    have h_threshold_2 : determinant_height_bound (fun (D : Derivation S.E K K) a => S.ω.gen_element_of_index_schanuel_main_existence a o (pad_with_one S ξ) D) D' := by
      intro U
      obtain ⟨U', hU'⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := Ω) U
      have h_mul_le_12 : ∀ b, ((D' (S.ω.gen_element_of_index_schanuel_main_existence b o (pad_with_one S ξ) U) : K) : Ω) = D (S.derivation_component U' P b) := by
        intro b
        rw [restricted_derivation_coercion, derivation_on_solution S U' U (fun x => (hU' x).symm) b o, p_omega_derivation_identity S hP ho]
      refine ⟨∑ s, D' (S.ω.gen_element_of_index_schanuel_main_existence (σ s) o (pad_with_one S ξ) U) • restrict_embedding_to_smaller_subalgebra S (partition_product_lift s) (hDs s).1, funext fun a => ?_⟩
      have h_linear_map_2 := congrFun (map_sum (derivation_coefficient_map.derivation_to_coefficient_map (E := S.E) S.ω o (pad_with_one S ξ))
        (fun s => D' (S.ω.gen_element_of_index_schanuel_main_existence (σ s) o (pad_with_one S ξ) U) • restrict_embedding_to_smaller_subalgebra S (partition_product_lift s) (hDs s).1) Finset.univ) a
      simp only [map_smul, derivation_coefficient_map.derivation_coefficient_map_spec, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at h_linear_map_2
      have homogeneous_submodule_as_span := congrFun (h_deformation U') a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at homogeneous_submodule_as_span
      apply Subtype.ext
      calc ((D' (S.ω.gen_element_of_index_schanuel_main_existence a o (pad_with_one S ξ) U) : K) : Ω) = D (S.derivation_component U' P a) := h_mul_le_12 a
        _ = D (∑ s, S.derivation_component U' P (σ s) * e s a) := by rw [homogeneous_submodule_as_span]
        _ = ∑ s, D (S.derivation_component U' P (σ s)) * e s a := by
          simp [map_sum, Derivation.leibniz, h_forall_b_y, mul_comm]
        _ = _ := by
          beta_reduce
          rw [h_linear_map_2, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [IntermediateField.coe_mul, h_mul_le_12, hwe]
    have hmem := (hf fun a => S.ω.gen_element_of_index_schanuel_main_existence a o (pad_with_one S ξ) D').1 ⟨D', h_threshold_2, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun j => (c j : Ω), funext fun a => ?_⟩
    have hca := congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
      IntermediateField.coe_mul] at hca ⊢
    rw [p_omega_derivation_identity S hP ho, ← derivation_on_solution S D D' (fun _ => rfl) a o, ← hca]
    rfl

end valuation_height_bounds_3.derivation_height_main.transcendence_derivation_height
