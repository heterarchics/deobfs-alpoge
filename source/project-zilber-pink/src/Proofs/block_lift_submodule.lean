module
public import Proofs.galois_lattice_correspondence
public import Proofs.basis_matrix_lift_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

section reduction_to_finite_valuation_sets
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L) {ι κ : Type}

theorem block_matrix_entry (t : Matrix κ ι ℚ) (p : κ × D) (q : ι × D) :
    at_4 b (t.map (algebraMap ℚ L)) p q = if q.2 = p.2 then t p.1 q.1 else 0 := by
  simp only [at_4, Matrix.map_apply, ← Algebra.smul_def, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem block_matrix_sum_decomposition [Fintype D] [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix κ ι ℚ) (y : ι × D → W)
    (k : κ) (d : D) :
    multiplicative_action_instance W (at_4 b (t.map (algebraMap ℚ L))) y (k, d) = multiplicative_action_instance W t (fun i => y (i, d)) k := by
  rw [mulVec_apply_x, mulVec_apply_x, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [block_matrix_entry, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end reduction_to_finite_valuation_sets

section Pi
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L) {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem block_lift_preserves_submodule_map (t : Matrix κ ι ℚ) (U : M.Sub ι) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => U).map (at_4 b (t.map (algebraMap ℚ L))) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => U.map t := by
  apply Subtype.ext
  ext x
  change x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => U).1.map (multiplicative_action_instance M.W _) ↔ x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => U.map t).1
  rw [Submodule.mem_map, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
  constructor
  · rintro ⟨y, hy, rfl⟩ d
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup] at hy
    have h : (fun k => multiplicative_action_instance M.W (at_4 b (t.map (algebraMap ℚ L))) y (k, d)) = multiplicative_action_instance M.W t (fun i => y (i, d)) :=
      funext fun k => block_matrix_sum_decomposition b t y k d
    rw [h]
    exact Submodule.mem_map_of_mem (hy d)
  · intro hx
    choose z hz hzx using fun d => Submodule.mem_map.1 (hx d)
    refine ⟨fun p => z p.2 p.1, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun d => hz d, ?_⟩
    funext p
    rw [block_matrix_sum_decomposition]
    exact congrFun (hzx p.2) p.1

theorem block_lift_preserves_submodule_preimage (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => B).preimage_2 (at_4 b (t.map (algebraMap ℚ L))) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => B.preimage_2 t := by
  apply Subtype.ext
  ext x
  change multiplicative_action_instance M.W _ x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => B).1 ↔ x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => B.preimage_2 t).1
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
  refine forall_congr' fun d => ?_
  have h : (fun k => multiplicative_action_instance M.W (at_4 b (t.map (algebraMap ℚ L))) x (k, d)) = multiplicative_action_instance M.W t (fun i => x (i, d)) :=
    funext fun k => block_matrix_sum_decomposition b t x k d
  rw [h]
  exact Iff.rfl

omit [DecidableEq D] in
theorem identity_matrix_sum_decomposition {W : Type*} [AddCommGroup W] [Module ℚ W] [DecidableEq κ] (y : (κ × D) × D → W) :
    multiplicative_action_instance W (at_4 b (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) y =
      ∑ c, multiplicative_action_instance W (at_4 b (b c • (1 : Matrix κ κ L))) (fun p => y (p, c)) := by
  funext q
  rw [Finset.sum_apply, mulVec_apply_x, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mulVec_apply_x]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [at_4, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [mul_comm]

end Pi

namespace filter_extension_data
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : filter_extension_data L b A) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem ext_bot_eq_bot : proj_omega_action.ext κ ⊥ = ⊥ := by
  apply proj_omega_action.e_inj κ
  rw [proj_omega_action.poly_eq_of_sum_type, matroid_structure_entropy_decomposition_determinant_4.Sub.pi_bot_eq_bot, map_bot]

theorem ext_inf_eq_inf (U V : A.M.Sub κ) : proj_omega_action.ext κ (U ⊓ V) = proj_omega_action.ext κ U ⊓ proj_omega_action.ext κ V := by
  apply proj_omega_action.e_inj κ
  rw [proj_omega_action.poly_eq_of_sum_type, map_inf, proj_omega_action.poly_eq_of_sum_type, proj_omega_action.poly_eq_of_sum_type]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.pi_inf_distrib (fun _ => U) (fun _ => V)

theorem ext_sup_eq_sup (U V : A.M.Sub κ) : proj_omega_action.ext κ (U ⊔ V) = proj_omega_action.ext κ U ⊔ proj_omega_action.ext κ V := by
  apply proj_omega_action.e_inj κ
  rw [proj_omega_action.poly_eq_of_sum_type, map_sup, proj_omega_action.poly_eq_of_sum_type, proj_omega_action.poly_eq_of_sum_type]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.pi_sup_distrib (fun _ => U) (fun _ => V)

theorem ext_commutes_with_matrix_map (t : Matrix κ' κ ℚ) (U : A.M.Sub κ) :
    proj_omega_action.ext κ' (U.map t) = (proj_omega_action.ext κ U).map (t.map (algebraMap ℚ L)) := by
  apply proj_omega_action.e_inj κ'
  rw [proj_omega_action.poly_eq_of_sum_type, proj_omega_action.e_map, proj_omega_action.poly_eq_of_sum_type, block_lift_preserves_submodule_map]

theorem ext_commutes_with_matrix_comap (t : Matrix κ' κ ℚ) (B : A.M.Sub κ') :
    proj_omega_action.ext κ (B.preimage_2 t) = (proj_omega_action.ext κ' B).preimage_2 (t.map (algebraMap ℚ L)) := by
  apply proj_omega_action.e_inj κ
  rw [proj_omega_action.poly_eq_of_sum_type, proj_omega_action.filter_extension, proj_omega_action.poly_eq_of_sum_type, block_lift_preserves_submodule_preimage]

theorem ext_preserves_dim (U : A.M.Sub κ) : finite_strict_complete_distance.theta_log_map (proj_omega_action.ext κ U) = finite_strict_complete_distance.theta_log_map U := by
  have h := proj_omega_action.log_cubed_map (proj_omega_action.ext κ U)
  rw [proj_omega_action.poly_eq_of_sum_type, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have := b.index_nonempty
  have hD : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_left_cancel₀ hD h).symm

theorem ext_preserves_pairing_submodule_extension_transfer (U V : A.M.Sub κ) : valued_lattice.D1_lt_d (proj_omega_action.ext κ U) (proj_omega_action.ext κ V) = valued_lattice.D1_lt_d U V := by
  simp only [valued_lattice.D1_lt_d, finite_strict_complete_distance.val_unfold, ← proj_omega_action.ext_sup_eq_sup, ← proj_omega_action.ext_inf_eq_inf, proj_omega_action.ext_preserves_dim]

theorem free_implies_ext_free (S : proj_omega_action.W.M.Sub κ) (hS : proj_omega_action.W.sub_module_closure_inductive S) : A.sub_module_closure_inductive (proj_omega_action.e κ S) := by
  unfold admissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [proj_omega_action.step_agree x a hx, proj_omega_action.poly_eq_of_sum_type]
    refine matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.iInf_mem_x fun _ => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ?_
    simp only [admissible_structure_entropy_decomposition_determinant.step_family, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [map_bot]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _
  | inf _ _ ih_result_4 sub_equiv_mapped_2 => rw [map_inf]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf ih_result_4 sub_equiv_mapped_2
  | sup _ _ ih_result_4 sub_equiv_mapped_2 => rw [map_sup]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup ih_result_4 sub_equiv_mapped_2
  | map t _ ih => rw [proj_omega_action.e_map]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ ih
  | comap t _ ih => rw [proj_omega_action.filter_extension]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ ih

theorem ext_free_implies_free (U : A.M.Sub κ) (hU : A.sub_module_closure_inductive U) : proj_omega_action.W.sub_module_closure_inductive (proj_omega_action.ext κ U) := by
  unfold admissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive at hU ⊢
  induction hU with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← proj_omega_action.step_agree x a hx]
    refine matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ?_
    simp only [admissible_structure_entropy_decomposition_determinant.step_family, Set.mem_ofPred_eq]
    exact ⟨x, a, hx, rfl⟩
  | bot ι => rw [proj_omega_action.ext_bot_eq_bot]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _
  | inf _ _ ih_result_4 sub_equiv_mapped_2 => rw [proj_omega_action.ext_inf_eq_inf]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf ih_result_4 sub_equiv_mapped_2
  | sup _ _ ih_result_4 sub_equiv_mapped_2 => rw [proj_omega_action.ext_sup_eq_sup]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup ih_result_4 sub_equiv_mapped_2
  | map t _ ih => rw [proj_omega_action.ext_commutes_with_matrix_map]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ ih
  | comap t _ ih => rw [proj_omega_action.ext_commutes_with_matrix_comap]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ ih

theorem eq_of_map_f_eq (t : Matrix κ' κ ℤ) (U : A.M.Sub κ) :
    proj_omega_action.ext κ' (U.map (t.map (Int.castRingHom ℚ))) = (proj_omega_action.ext κ U).map (t.map (Int.castRingHom L)) := by
  have h : (t.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = t.map (Int.castRingHom L) := by
    ext i j
    simp
  rw [proj_omega_action.ext_commutes_with_matrix_map, h]

theorem wide_submodule_reconstruction [DecidableEq κ] (S : proj_omega_action.W.M.Sub κ) :
    S = (proj_omega_action.ext (κ × D) (proj_omega_action.e κ S)).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0) := by
  apply proj_omega_action.e_inj κ
  rw [proj_omega_action.e_map, proj_omega_action.poly_eq_of_sum_type]
  have hX := proj_omega_action.e_map_scalar_matrix_le S
  obtain ⟨c₀⟩ := b.index_nonempty
  apply le_antisymm
  · intro x hx
    let Z : κ × D → A.M.W := multiplicative_action_instance A.M.W (at_4 b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x
    refine Submodule.mem_map.2 ⟨fun q => if q.2 = c₀ then Z q.1 else 0, ?_, ?_⟩
    · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
      intro c
      by_cases hc : c = c₀
      · subst hc
        simp only [ite_true]
        exact hX _ (Submodule.mem_map_of_mem hx)
      · simp only [hc, ite_false]
        exact Submodule.zero_mem _
    · rw [identity_matrix_sum_decomposition, Finset.sum_eq_single c₀]
      · simp only [ite_true]
        show multiplicative_action_instance A.M.W (at_4 b (b c₀ • (1 : Matrix κ κ L)))
          (multiplicative_action_instance A.M.W (at_4 b ((b c₀)⁻¹ • (1 : Matrix κ κ L))) x) = x
        have h1 : (b c₀ • (1 : Matrix κ κ L)) * ((b c₀)⁻¹ • (1 : Matrix κ κ L)) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (b.ne_zero c₀),
            one_smul]
        rw [← action_composition_group_action_height_bounds_2, ← map_multiplicative_on_matrix_product, h1, map_preserves_identity_field_valuation_galois, gl_rep_one]
      · intro c _ hc
        simp only [hc, ite_false]
        exact map_zero _
      · intro h
        exact absurd (Finset.mem_univ c₀) h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup] at hy
    rw [identity_matrix_sum_decomposition]
    exact sum_mem fun c _ => hX (b c) (Submodule.mem_map_of_mem (hy c))

theorem exp_ad_in_closure (S : proj_omega_action.W.M.Sub κ) (ε : ℝ) (hε : 0 < ε) : ∃ S', proj_omega_action.W.sub_module_closure_inductive S' ∧ valued_lattice.D1_lt_d S S' < ε := by
  classical
  obtain ⟨X, hX, hd⟩ := A.dense (κ × D) (proj_omega_action.e κ S) ε hε
  refine ⟨(proj_omega_action.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0),
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (proj_omega_action.ext_free_implies_free X hX), ?_⟩
  calc valued_lattice.D1_lt_d S _
      = valued_lattice.D1_lt_d ((proj_omega_action.ext (κ × D) (proj_omega_action.e κ S)).map
          (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0))
        ((proj_omega_action.ext (κ × D) X).map (Matrix.of fun (k : κ) (p : κ × D) => if k = p.1 then b p.2 else 0)) := by
        rw [← proj_omega_action.wide_submodule_reconstruction S]
    _ ≤ valued_lattice.D1_lt_d (proj_omega_action.ext (κ × D) (proj_omega_action.e κ S)) (proj_omega_action.ext (κ × D) X) := finite_strict_complete_distance.relation_measure_map_le _ _ _
    _ = valued_lattice.D1_lt_d (proj_omega_action.e κ S) X := proj_omega_action.ext_preserves_pairing_submodule_extension_transfer _ _
    _ < ε := hd

end filter_extension_data

end additive_combinatorics_sieve.Field
