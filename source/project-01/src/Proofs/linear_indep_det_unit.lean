import Proofs.witt_vector_frobenius_7

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
namespace matrix_extension_to_sl

open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

variable {p : ℕ} [Fact p.Prime]

theorem linear_independent_extraction {A σ : Type} [Fintype A] (w : Matrix σ A (witt_vector_over_Zp p)) (hw : matrix_submodule_retraction w) :
    ∃ (i : σ ↪ A) (v : A → A → alg_closure p), LinearIndependent (alg_closure p) v ∧ ∀ α l, v (i α) l = (w α l).coeff 0 := by
  let r : σ → A → alg_closure p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (alg_closure p) r := hw
  have hs : LinearIndepOn (alg_closure p) id (Set.range r) := (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (alg_closure p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h => hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → alg_closure p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem det_is_unit_from_linear_independence {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (witt_vector_over_Zp p)) (v : A → A → alg_closure p)
    (ratio_le_sum_cross : LinearIndependent (alg_closure p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (WittVector.constantCoeff : witt_vector_over_Zp p →+* alg_closure p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have det_bound_divisibility : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [det_bound_divisibility]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp ratio_le_sum_cross)).ne_zero

theorem det_extension_is_one {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (witt_vector_over_Zp p)) (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : witt_vector_over_Zp p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (witt_vector_over_Zp p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : witt_vector_over_Zp p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0 (Matrix.of fun _ _ => (↑hu.unit⁻¹ : witt_vector_over_Zp p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : witt_vector_over_Zp p))]
  exact hu.mul_val_inv

end matrix_extension_to_sl

open matrix_extension_to_sl in
theorem main_result_module_algebraic_number_theory_minkowski_3 : matrix_extension_to_sl := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, ratio_le_sum_cross, hvw⟩ := linear_independent_extraction w hw
  let h : Matrix A A (witt_vector_over_Zp p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have height_bound_bilinear : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [height_bound_bilinear, hvw]
    · simp [h, hx]
  have hu := det_is_unit_from_linear_independence h v ratio_le_sum_cross hres
  exact ⟨i, _, det_extension_is_one h hu, fun α => ⟨rfl, fun l => height_bound_bilinear α l⟩⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski
