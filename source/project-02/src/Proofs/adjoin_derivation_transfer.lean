module
public import Proofs.derivation_basis_decomposition
public import Proofs.solution_normalization_transfer
public import Proofs.algebraic_dependence_pullback

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.derivation_basis_and_linear_systems
open MvPolynomial Module

variable (S : number_field_setup) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (k' : IntermediateField ℚ Ω) (ξ : Fin (S.r + 1) → Ω)

def adjoin_inclusion_derivation_basis_and_linear_systems : Fin (S.r + 1) → IntermediateField.adjoin k' (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin k' _ ⟨l, rfl⟩⟩

theorem aeval_commutes_with_algebra_map_derivation_basis_and_linear_systems (f : S.k →+* k') (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (adjoin_inclusion_derivation_basis_and_linear_systems S k' ξ) (map f p) : IntermediateField.adjoin k' (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hf]
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem derivation_preserves_adjoin_derivation_basis_and_linear_systems (D : Derivation S.E Ω Ω) (hk : ∀ x ∈ k', D x = 0)
    (hξ : ∀ l, D (ξ l) ∈ IntermediateField.adjoin k' (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k' (Set.range ξ)) : D x ∈ IntermediateField.adjoin k' (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact hξ l
  | algebraMap c =>
    rw [show D (algebraMap k' Ω c) = 0 from hk _ c.2]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

set_option maxHeartbeats 800000 in
theorem derivation_basis_transfer_derivation_basis_and_linear_systems (abs_fp_eq_fp : derivation_expansion_property_derivation_height_main) (hΛ : ∀ b, S.ω.Λ b = ∅) (K : Type) [Field K]
    [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.good_point_condition_good_points_derivations o₁ ζ)
    {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} (opaque_X_property_from_group_data : S.ω.base_point_condition o ξ) (hP : P.compatibility_condition_extension_data_boundedness ξ) (f : S.k →+* k')
    (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (e : Fin n → Fin S.ω.g → S.E) (σ : Fin n → Fin S.ω.g) (hδ : ∀ i j, e i (σ j) = if i = j then 1 else 0)
    (he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k')
    (h_tuple_eq_2 : ∀ i, S.derivation_component (D i) P = fun a => algebraMap S.E Ω (e i a)) (mul_ineq : ∀ i, ∀ x ∈ k', D i x = 0)
    (h_deformation : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.derivation_component D' P (σ s) • D s) :
    ∃ (Φ : (S.ω.base_change_along_field_ext f).good_basis_structure_derivation_height_main o (adjoin_inclusion_derivation_basis_and_linear_systems S k' ξ)) (a : Fin Φ.n → Fin S.ω.g),
      (∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
        ∀ i l, ∃ j, (Φ.D i (adjoin_inclusion_derivation_basis_and_linear_systems S k' ξ l) : Ω) = D j (ξ l) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let index_map_2 := adjoin_inclusion_derivation_basis_and_linear_systems S k' ξ
  have homogeneous_form_eval_diophantine_approximation_main_2 := aeval_commutes_with_algebra_map_derivation_basis_and_linear_systems S k' ξ f hf
  have torsion_pow_bound : (S.ω.base_change_along_field_ext f).base_point_condition o index_map_2 :=
    ⟨opaque_X_property_from_group_data.1, Subtype.ext opaque_X_property_from_group_data.2.1, fun i => Subtype.ext ((homogeneous_form_eval_diophantine_approximation_main_2 (S.ρ i)).trans (opaque_X_property_from_group_data.2.2 i))⟩
  obtain ⟨d, hd⟩ := abs_fp_eq_fp S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen o (hΛ o)
  have norm_sum_pos : ∀ i l, D i (ξ l) ∈ K' := by
    intro i l
    have h := hd Ω ξ opaque_X_property_from_group_data ((D i).restrictScalars S.k) l
    simp only [Derivation.coe_restrictScalars] at h
    rw [h]
    refine K'.sum_mem fun a _ => K'.mul_mem ?_ ?_
    · have frame_derivative_formula : S.ω.gen_element_of_index_schanuel_main_existence a o ξ (D i) = algebraMap S.E Ω (e i a) := by
        rw [← congrFun (h_tuple_eq_2 i) a, derivation_evaluation_formula_derivation_basis_and_linear_systems S opaque_X_property_from_group_data hP]
        rfl
      rw [frame_derivative_formula]
      exact K'.algebraMap_mem (⟨_, he i a⟩ : k')
    · rw [← homogeneous_form_eval_diophantine_approximation_main_2]
      exact (aeval index_map_2 (map f (d a l))).2
  have prod_ne_zero_3 : ∀ i, ∀ x ∈ K', D i x ∈ K' := fun i x hx =>
    derivation_preserves_adjoin_derivation_basis_and_linear_systems S k' ξ (D i) (mul_ineq i) (norm_sum_pos i) hx
  let R : Fin n → Derivation k' K' K' := fun i =>
    { toFun := fun x => ⟨D i x, prod_ne_zero_3 i x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (D i) (x : Ω) y)
      map_smul' := fun c x => Subtype.ext (by
        change D i ((c : Ω) * x) = (c : Ω) * D i x
        rw [Derivation.leibniz, mul_ineq i _ c.2, smul_zero, add_zero, smul_eq_mul])
      map_one_eq_zero' := Subtype.ext (D i).map_one_eq_zero
      leibniz' := fun x y => Subtype.ext (by
        change D i ((x : Ω) * y) = (x : Ω) * D i y + (y : Ω) * D i x
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) }
  have forall_symmetric_matrix : ∀ (E : Derivation k' K' K') a,
      (((S.ω.base_change_along_field_ext f).gen_element_of_index_schanuel_main_existence a o index_map_2 E : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * (E (index_map_2 l) : Ω) := by
    intro E a
    have hc : ∀ l, (S.ω.base_change_along_field_ext f).c a o l = map f (S.ω.c a o l) := fun l => rfl
    have eval_diophantine_fn : ∀ p, ((aeval index_map_2 (map f p) : K') : Ω) = aeval ξ p := homogeneous_form_eval_diophantine_approximation_main_2
    unfold gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [IntermediateField.coe_mul, hc, eval_diophantine_fn]
  let e' : Fin n → Fin S.ω.g → k' := fun i a => ⟨_, he i a⟩
  have e_sigma_identity : ∀ i j, e' i (σ j) = if i = j then 1 else 0 := fun i j => by
    apply Subtype.ext
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  have det_entropy_bound : ∀ i a, (S.ω.base_change_along_field_ext f).gen_element_of_index_schanuel_main_existence a o index_map_2 (R i) = algebraMap k' K' (e' i a) := by
    intro i a
    apply Subtype.ext
    rw [forall_symmetric_matrix, IntermediateField.coe_algebraMap_apply]
    have h1 : ∑ l, aeval ξ (S.ω.c a o l) * ((R i (index_map_2 l) : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * D i (ξ l) := rfl
    rw [h1, ← derivation_evaluation_formula_derivation_basis_and_linear_systems S opaque_X_property_from_group_data hP (D i) a, h_tuple_eq_2 i]
    rfl
  let val : Derivation k' K' K' →ₗ[K'] (Fin S.ω.g → K') :=
    { toFun := fun E a => (S.ω.base_change_along_field_ext f).gen_element_of_index_schanuel_main_existence a o index_map_2 E
      map_add' := fun E E' => by
        funext a
        simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c E => by
        funext a
        simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Finset.mul_sum, mul_left_comm] }
  have hli : LinearIndependent K' R := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg val hc) (σ j)
    have hR : ∀ i, val (R i) (σ j) = if i = j then 1 else 0 := fun i => by
      refine (det_entropy_bound i (σ j)).trans ?_
      rw [e_sigma_identity]
      split_ifs <;> simp
    simpa [map_sum, hR] using h
  have h_sum_eq_20 : ∀ (c : Fin n → Ω) (t : Ω), (∑ s, c s • D s) t = ∑ s, c s * D s t := fun c t => by
    change ((∑ s, c s • D s : Derivation S.E Ω Ω) : Ω →ₗ[S.E] Ω) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have h_sum_eq_11 : ∀ (c : Fin n → K') (x : K'), ((∑ s, c s • R s) x : Ω) = ∑ s, (c s : Ω) * D s x := by
    intro c x
    change (((∑ s, c s • R s : Derivation k' K' K') : K' →ₗ[k'] K') x : Ω) = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply, IntermediateField.coe_sum]
    rfl
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span K' (Set.range R) := by
    intro E _
    obtain ⟨D₁, obtain_extra⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (E := k') (C := K') (K := Ω) E
    have h_deriv_eq_5 : ∀ s : S.E, D₁.restrictScalars ℚ (algebraMap S.E Ω s) = 0 := fun s => by
      have hs : IsAlgebraic S.k (algebraMap S.E Ω s) := (Algebra.IsAlgebraic.isAlgebraic s).algebraMap
      exact derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_polynomial_eval (D₁.restrictScalars ℚ) (hs.restrictScalars_of_isIntegral ℚ)
    obtain ⟨D', hD'⟩ := derivation_extension_and_kernel_structure.exists_place_over_prime (E := ℚ) (C := S.E) (K := Ω) (D₁.restrictScalars ℚ) h_deriv_eq_5
    have h_d_prime_zero : ∀ x ∈ k', D' x = 0 := fun x hx => by
      rw [hD']
      exact D₁.map_algebraMap (⟨x, hx⟩ : k')
    have h_tuple_eq : ∀ s, S.derivation_component D' P (σ s) = (val E (σ s) : Ω) := by
      intro s
      rw [derivation_evaluation_formula_derivation_basis_and_linear_systems S opaque_X_property_from_group_data hP]
      refine Eq.trans ?_ (forall_symmetric_matrix E (σ s)).symm
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hD']
      exact congrArg _ (obtain_extra (index_map_2 l))
    have hE : E = ∑ s, val E (σ s) • R s := by
      ext x
      rw [h_sum_eq_11]
      have h := congrArg (fun D'' : Derivation S.E Ω Ω => D'' x) (h_deformation D' h_d_prime_zero)
      rw [hD', h_sum_eq_20] at h
      have h2 : D₁ (x : Ω) = (E x : Ω) := obtain_extra x
      have h3 : (D₁.restrictScalars ℚ) (x : Ω) = D₁ x := rfl
      rw [← h2, ← h3, h]
      exact Finset.sum_congr rfl fun s _ => by rw [h_tuple_eq]
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hadj : IntermediateField.adjoin k' (Set.range index_map_2) = ⊤ :=
    adjoin_range_eq_top_of_adjoin_eq K'.val index_map_2 fun z => z.2
  have q_exists := gluing_data_structure_derivation_height_main.solution_normalization abs_fp_eq_fp S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o index_map_2
    torsion_pow_bound
  have h_val_pos : ∀ i a, (S.ω.base_change_along_field_ext f).gen_element_of_index_schanuel_main_existence a o index_map_2 (Basis.mk hli homogeneous_submodule_as_span i) = algebraMap k' K' (e' i a) := by
    intro i a
    rw [Basis.mk_apply]
    exact det_entropy_bound i a
  have hreg : ∀ b, (S.ω.base_change_along_field_ext f).Λ b = ∅ → ∀ i l,
      Basis.mk hli homogeneous_submodule_as_span i (index_map_2 l / index_map_2 b) ∈ Algebra.adjoin k' (Set.range fun j => index_map_2 j / index_map_2 b) := by
    intro b _ i l
    rw [Basis.mk_apply]
    exact q_exists (R i) (fun a => ⟨e' i a, (det_entropy_bound i a).symm⟩) b l
  have hind : LinearIndependent k' e' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have := congrFun hc (σ s)
    simpa [Finset.sum_apply, e_sigma_identity] using this
  exact ⟨⟨torsion_pow_bound, hadj, n, Basis.mk hli homogeneous_submodule_as_span, e', hind, h_val_pos, hreg⟩, σ, e_sigma_identity, fun i l =>
    ⟨i, by rw [Basis.mk_apply]; rfl⟩⟩

end valuation_height_bounds_3.derivation_height_main.derivation_basis_and_linear_systems
