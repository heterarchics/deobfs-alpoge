import Proofs.lattice_galois_extension

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem basis_change_int_matrix {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t : Matrix κ ι ℤ) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (matrix_map_int_to_ring S t) = matrix_map_int_to_ring R (scalar_block_matrix_algebraic_number_theory_minkowski_3 n t) := by
  ext k i
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_3, scalar_block_matrix_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem basis_map_preserves_matrix_product {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
    (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (t * s) = left_mul_matrix_block_algebraic_number_theory_minkowski_3 b t * left_mul_matrix_block_algebraic_number_theory_minkowski_3 b s := by
  ext k i
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_3, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem basis_map_preserves_matrix_addition {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t t' : Matrix κ ι S) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (t + t') = left_mul_matrix_block_algebraic_number_theory_minkowski_3 b t + left_mul_matrix_block_algebraic_number_theory_minkowski_3 b t' := by
  ext k i
  simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3]

omit [Fintype n] in
theorem block_matrix_map_f (f : κ → ι) : scalar_block_matrix_algebraic_number_theory_minkowski_3 n (if_then_pick ℤ f) = if_then_pick ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [scalar_block_matrix_algebraic_number_theory_minkowski_3, if_then_pick, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem basis_map_scalar_identity_matrix [DecidableEq ι] (q : ℤ) : scalar_block_matrix_algebraic_number_theory_minkowski_3 n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [scalar_block_matrix_algebraic_number_theory_minkowski_3, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem repr_agrees_for_integer_basis {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem basis_map_commutes_with_lifting {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) = matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) := by
  ext k i
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_3, matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← repr_agrees_for_integer_basis b_eq]
  rfl

end bounded_height_framework.algebraic_number_theory_minkowski

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

section section_ctx_4
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem basis_map_commutes_with_reindex {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (if_then_pick 𝔽 f) = if_then_pick ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, if_then_pick, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end section_ctx_4

namespace lattice_homomorphism_data
variable {T T' : ring_like_structure_on_relation} {n : Type} [Fintype n] [DecidableEq n] (h : lattice_homomorphism_data T T' n) {ι κ : Type}
  [Fintype ι] [Fintype κ]

theorem sub_iff_under_equiv (S : T'.Sub ι) : T'.is_admissible_sub S ↔ T.is_admissible_sub (h.e ι S) := by
  unfold ring_like_structure_on_relation.is_admissible_sub
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.power_2, ← h.power_2, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem cardinality_scaling_under_equiv (S : T'.Sub ι) : T.rank_in_subset (h.e ι S) = Fintype.card n * T'.rank_in_subset S := by
  unfold ring_like_structure_on_relation.rank_in_subset
  rw [← h.o ι, ← h.power_2, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem action_is_finite {ℓ : ℕ} (hT : T.scalar_map_padic_val_property ℓ) : T'.scalar_map_padic_val_property ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, basis_map_scalar_identity_matrix, h.power_2]
  exact hT _ ((h.mem S).1 hS) q hq

theorem e_decompose_sum (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.Sub_sum S') = (h.e ι S).reindex_T (if_then_pick ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').reindex_T (if_then_pick ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_eq_inf_map, (h.e _).map_inf, h.comap, h.comap, block_matrix_map_f, block_matrix_map_f]

theorem e_unit_equals_pow : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] using h.o Unit

end lattice_homomorphism_data

namespace bounded_lattice_extension_data
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : finite_strict_complete_distance.{0} ℚ}
  {N : finite_strict_complete_distance.{0} 𝔽} (st : bounded_lattice_extension_data b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem e_decompose_sum (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.Sub_sum S') = (st.e ι S).reindex_T (if_then_pick ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').reindex_T (if_then_pick ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_eq_inf_map, map_inf, st.comap, st.comap, basis_map_commutes_with_reindex, basis_map_commutes_with_reindex]

theorem e_map_commute (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matrix_map_int_to_ring 𝔽 t)) = (st.e ι S).map (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_3 n t)) := by
  rw [st.map, basis_change_int_matrix]

theorem e_vmap_commute (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.reindex_T (matrix_map_int_to_ring 𝔽 t)) = (st.e κ S).reindex_T (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_3 n t)) := by
  rw [st.comap, basis_change_int_matrix]

end bounded_lattice_extension_data

theorem map_scalar_identity_submodule {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_coe, matrix_toLin_smul, matrix_linear_map_one, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end bounded_height_framework.algebraic_number_theory_minkowski

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

variable {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : number_field_lattice_compatibility A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) (ℓ : Nat.Primes) {T' : ring_like_structure_on_relation}
  (h : lattice_homomorphism_data (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def number_field_lattice_compatibility.submodule_transfer_morphism (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.map_stab ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.map_stab ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace number_field_lattice_compatibility

@[simp] theorem submodule_transfer_simp (S : E.B.M.Sub ι) : h.e ι (E.submodule_transfer_morphism ℓ h ι S) = A.map_stab ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem transfer_preserves_two_properties (S : E.B.M.Sub ι) : T'.is_admissible_sub (E.submodule_transfer_morphism ℓ h ι S) ∧ T'.rank_in_subset (E.submodule_transfer_morphism ℓ h ι S) =
    finite_strict_complete_distance.log_cubed_bound S := by
  refine ⟨(h.sub_iff_under_equiv _).2 (by rw [submodule_transfer_simp]; exact (A.approx_dual_basis ℓ _).1), ?_⟩
  have key := h.cardinality_scaling_under_equiv (E.submodule_transfer_morphism ℓ h ι S)
  rw [submodule_transfer_simp, (A.approx_dual_basis ℓ _).2, E.st.log_cubed_bound] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem submodule_transfer_additive (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.submodule_transfer_morphism ℓ h (ι ⊕ κ) (S.Sub_sum S') = (E.submodule_transfer_morphism ℓ h ι S).Sub_sum (E.submodule_transfer_morphism ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.e_decompose_sum, submodule_transfer_simp, submodule_transfer_simp, submodule_transfer_simp, E.st.e_decompose_sum, ← top_inf_eq ((E.st.e ι S).reindex_T _),
    ← closed_sub_lattice_presentation.change_ring_map_index (R := ℚ), ← closed_sub_lattice_presentation.change_ring_map_index (R := ℚ), A.index_map_matrix, A.index_map_matrix,
    show A.map_stab ℓ ⊤ = _ from (A.T_structure_bundle ℓ).matrix_sub_top_eq_pow A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.le_iff_forall_b_le]
  intro x hx
  have h1 := (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem.1 hx.1)
  have h2 := (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem.1 hx.2)
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_pow]
  rintro ⟨j | j, m⟩
  · exact matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_pow.1 ((A.approx_dual_basis ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_pow.1 ((A.approx_dual_basis ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem transfer_commutes_with_meet_and_map (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.submodule_transfer_morphism ℓ h ι (S ⊓ S'.reindex_T (matrix_map_int_to_ring 𝔽 t)) =
        E.submodule_transfer_morphism ℓ h ι S ⊓ (E.submodule_transfer_morphism ℓ h κ S').reindex_T t := by
  apply (h.e ι).injective
  rw [submodule_transfer_simp, map_inf, E.st.e_vmap_commute, A.index_map_matrix, map_inf, h.comap, submodule_transfer_simp, submodule_transfer_simp]

theorem transfer_commutes_with_group_action (a : T'.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.universal_parametrization_main ℓ).app g (h.e ι S))
    (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.submodule_transfer_morphism ℓ h ι S) =
        E.submodule_transfer_morphism ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, submodule_transfer_simp, submodule_transfer_simp, A.param_eq_average, E.act]

theorem transfer_relation_formula (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.submodule_transfer_morphism ℓ h κ (S.map (matrix_map_int_to_ring 𝔽 t)))
        ((E.submodule_transfer_morphism ℓ h ι S).map t) =
      A.local_relation_at_prime ℓ (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.submodule_transfer_morphism ℓ h κ (S.map (matrix_map_int_to_ring 𝔽 t))) ((E.submodule_transfer_morphism ℓ h ι S).map t)
  rw [Fintype.card_fin, submodule_transfer_simp, h.map, submodule_transfer_simp, E.st.e_map_commute] at key
  exact key

end number_field_lattice_compatibility
end bounded_height_framework.algebraic_number_theory_minkowski

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace lattice_homomorphism_data
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : ring_like_structure_on_relation} (h : lattice_homomorphism_data T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def def_pullback_via_transfer (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ :=
  (h.e κ).symm ((h.e ι X).map (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t))

theorem pullback_via_transfer_is_map (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.def_pullback_via_transfer ω (matrix_map_int_to_ring (𝓞 𝔽) t) X =
    X.map t := by
  have hc : matrix_map_int_to_ring ℤ (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t) = scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [def_pullback_via_transfer, basis_change_int_matrix, hc, ← h.map, OrderIso.symm_apply_apply]

theorem matrix_action_mul_matrix_action_submodule_transfer (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.def_pullback_via_transfer ω (t * s) X = h.def_pullback_via_transfer ω t (h.def_pullback_via_transfer ω s X) := by
  rw [def_pullback_via_transfer, def_pullback_via_transfer, def_pullback_via_transfer, OrderIso.apply_symm_apply, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, basis_map_preserves_matrix_product]

theorem matrix_action_sup (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.def_pullback_via_transfer ω t (X ⊔ X') = h.def_pullback_via_transfer ω t X ⊔ h.def_pullback_via_transfer ω t X' := by
  rw [def_pullback_via_transfer, def_pullback_via_transfer, def_pullback_via_transfer, (h.e ι).map_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2, (h.e κ).symm.map_sup]

theorem matrix_action_add_le (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.def_pullback_via_transfer ω (t + t') X ≤ h.def_pullback_via_transfer ω t X ⊔ h.def_pullback_via_transfer ω t' X := by
  rw [def_pullback_via_transfer, def_pullback_via_transfer, def_pullback_via_transfer, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, basis_map_preserves_matrix_addition]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [mulVec_add_2]
  exact add_mem (matroid_structure_entropy_decomposition_determinant_2.Sub.le_iff_forall_b_le.1 le_sup_left (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map.2 ⟨x, hx, rfl⟩))
    (matroid_structure_entropy_decomposition_determinant_2.Sub.le_iff_forall_b_le.1 le_sup_right (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map.2 ⟨x, hx, rfl⟩))

end lattice_homomorphism_data

namespace number_field_lattice_compatibility
variable {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : number_field_lattice_compatibility A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) (ℓ : Nat.Primes) {T' : ring_like_structure_on_relation}
  (h : lattice_homomorphism_data (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_action_module_bound (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.def_pullback_via_transfer ω t (E.submodule_transfer_morphism ℓ h ι S) ≤ E.submodule_transfer_morphism ℓ h κ (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t)) := by
  change (h.e κ).symm ((h.e ι (E.submodule_transfer_morphism ℓ h ι S)).map (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t)) ≤
    (h.e κ).symm (A.map_stab ℓ (E.st.e κ (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t))))
  rw [submodule_transfer_simp, (h.e κ).symm.le_iff_le, E.st.map, basis_map_commutes_with_lifting E.b_eq]
  exact A.op_commutes_with_map ℓ _ _

end number_field_lattice_compatibility
end bounded_height_framework.algebraic_number_theory_minkowski

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace number_field_lattice_compatibility
variable {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : number_field_lattice_compatibility A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) (ℓ : Nat.Primes) {T' : ring_like_structure_on_relation}
  (h : lattice_homomorphism_data (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem scalar_map_preserves_standard_eval (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (Matrix.of fun _ _ : Unit => c) =
      (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_3]
  rw [← basis_map_commutes_with_lifting E.b_eq, ← E.st.map, ht, map_scalar_identity_submodule hc']

private theorem scalar_map_le_identity (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.map_stab ℓ (E.st.e Unit S)).map (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (Matrix.of fun _ _ : Unit => c)) ≤
        A.map_stab ℓ (E.st.e Unit S) := by
  have key := A.op_commutes_with_map ℓ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [scalar_map_preserves_standard_eval E c hc S] at key

private theorem meet_with_powers_absorbed_by_scalar_map (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.map_stab ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
        (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (Matrix.of fun _ _ : Unit => a)) =
      (A.map_stab ℓ (E.st.e Unit S)).map (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set index_type_sum_product := A.map_stab ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.approx_dual_basis ℓ (E.st.e Unit S)).1
  have hC : index_type_sum_product ∈ T.C _ := hpure.1
  have o_in_class : O ∈ T.C _ := ring_like_structure_on_relation.pow_in_class
  refine le_antisymm ?_ (le_inf (scalar_map_le_identity E ℓ a ha S) (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ hpure.2.1))
  set Y := index_type_sum_product ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.map_preserves R O o_in_class)
  set Z := O ⊓ Y.reindex_T R
  have morphism_evaluation_at_points : Z ∈ T.C _ := T.inf_map_2 R O o_in_class Y hY
  have map_eq_target : Z.map R = Y := by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have h_a_ne_zero : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (Matrix.of fun _ _ : Unit => a')
  have h_matrix_eq : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        matrix_map_int_to_ring (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, matrix_map_int_to_ring,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω _ * left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω _ = _
    rw [← basis_map_preserves_matrix_product, e1, basis_change_int_matrix, basis_map_scalar_identity_matrix]
    exact Matrix.ext fun i j => by simp only [matrix_map_int_to_ring, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.power_2 (padicValInt ℓ q) Z := A.action_is_finite ℓ Z morphism_evaluation_at_points q hq
  have h2 : index_type_sum_product ⊓ O.map (q • 1) = T.power_2 (padicValInt ℓ q) index_type_sum_product := by
    rw [A.action_is_finite ℓ O o_in_class q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ index_type_sum_product ⊓ O.map (q • 1) := by
    rw [← h_matrix_eq, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, map_eq_target]
    exact le_inf ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ inf_le_left).trans (scalar_map_le_identity E ℓ a' h_a_ne_zero S))
      (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ inf_le_right)
  rw [h1, h2] at h3
  rw [← map_eq_target]
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ ((ring_like_structure_on_relation.shift_le_iff _ morphism_evaluation_at_points hC).1 h3)

theorem transfer_relation_padic_norm_formula (hs : E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit)
    (ha : a ≠ 0) :
    T'.rel (E.submodule_transfer_morphism ℓ h Unit S) (h.def_pullback_via_transfer ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * finite_strict_complete_distance.log_cubed_bound S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [adelic_structure.local_relation_at_prime] at hidx
  rw [scalar_map_preserves_standard_eval E a ha S] at hidx
  have hrel := h.rel (E.submodule_transfer_morphism ℓ h Unit S) (h.def_pullback_via_transfer ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have base_result_concludes_main_package : h.e Unit (h.def_pullback_via_transfer ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
          (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [lattice_homomorphism_data.def_pullback_via_transfer, OrderIso.apply_symm_apply, h.e_unit_equals_pow]
  rw [E.submodule_transfer_simp, base_result_concludes_main_package, ← (A.pl ℓ).T.rel_inf_eq_rel,
    meet_with_powers_absorbed_by_scalar_map E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * finite_strict_complete_distance.log_cubed_bound S =
      padicValInt ℓ (Algebra.norm ℤ a) * finite_strict_complete_distance.log_cubed_bound S / finrank ℚ 𝔽 by
        ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne')
        (ENNReal.natCast_ne_top _)]
  exact hrel

end number_field_lattice_compatibility
end bounded_height_framework.algebraic_number_theory_minkowski

end

end
