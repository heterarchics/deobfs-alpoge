import Proofs.alternating_form_decomposition
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.symplectic_basis_from_hermitian_form
open Matrix group_action_lifting.T ring_automorphism_lifting.K
open scoped ComplexOrder
variable {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {H : Matrix (Fin g) (Fin g) ℂ}

theorem eval_2 (h : H.PosDef) : ∃ B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ, (∀ z y, (subfield_bounded_by_D_w H z y).im = B z y) ∧ (∀ z y, B z y = -B y z) ∧ ∀ z, B z = 0 → z = 0 := by
  refine ⟨LinearMap.mk₂ ℝ (fun z y => (subfield_bounded_by_D_w H z y).im) (fun a b c => by simp [subfield_bounded_by_D_w, mulVec_add]) (fun r a b => by simp [subfield_bounded_by_D_w, mulVec_smul])
    (fun a b c => by simp [subfield_bounded_by_D_w]) fun r a b => by simp [subfield_bounded_by_D_w], fun _ _ => rfl, fun z y => ?_, fun z o => by_contra fun n => (h.re_dotProduct_pos n).ne' ?_⟩
  · show (subfield_bounded_by_D_w H z y).im = -(subfield_bounded_by_D_w H y z).im
    rw [subfield_bounded_by_D_w, subfield_bounded_by_D_w, star_dotProduct, star_mulVec, h.1.eq, ← dotProduct_mulVec]
    rfl
  · simpa [subfield_bounded_by_D_w] using LinearMap.congr_fun o (Complex.I • z)
theorem integrality_gluing (k : lattice_relation_data Λ) {B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ} (alt : ∀ z y, B z y = -B y z) (nd : ∀ z, B z = 0 → z = 0) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, B l l' = n) :
    ∃ (e f : Fin g → Fin g → ℂ) (d : Fin g → ℕ), (∀ i, e i ∈ Λ ∧ f i ∈ Λ ∧ d i ≠ 0) ∧ (∀ i j, B (e i) (e j) = 0 ∧ B (f i) (f j) = 0 ∧ B (e i) (f j) = if i = j then (d i : ℝ) else 0) ∧
      ∀ w ∈ Λ, ∃ a b : Fin g → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  have := ZLattice.module_finite ℝ Λ.toIntSubmodule
  have := ZLattice.module_free ℝ Λ.toIntSubmodule
  choose n hn using fun l l' : Λ.toIntSubmodule => int l l.2 l' l'.2
  have j := Int.cast_injective (α := ℝ)
  obtain ⟨β, hβ⟩ : ∃ β : Λ.toIntSubmodule →ₗ[ℤ] Λ.toIntSubmodule →ₗ[ℤ] ℤ, ∀ u v, B u.1 v.1 = β u v :=
    ⟨LinearMap.mk₂ ℤ n (fun a b c => j (by simp [← hn])) (fun r a b => j (by rw [← hn, Submodule.coe_smul, map_zsmul, LinearMap.smul_apply, hn, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]))
      (fun a b c => j (by simp [← hn])) fun r a b => j (by rw [← hn, Submodule.coe_smul, map_zsmul, hn, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]), hn⟩
  obtain ⟨e, f, d, d0, e_anticommutation, d_dx2, integer_valued_index_function, sp⟩ := generic_point_structure.J.alternating_form_normal_form (β := β) (g := g) (fun u v => j (by rw [Int.cast_neg, ← hβ, ← hβ, alt]))
    (fun u o => Subtype.ext (nd _ (LinearMap.ext_on k.2 fun v m => (hβ u ⟨v, m⟩).trans (by simp [o]))))
    (by rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fin_fun])
  refine ⟨fun i => e i, fun i => f i, d, fun i => ⟨(e i).2, (f i).2, d0 i⟩, fun i j => ⟨by simp [hβ, e_anticommutation], by simp [hβ, d_dx2], by simp [hβ, integer_valued_index_function]⟩, fun w m => ?_⟩
  obtain ⟨a, b, p⟩ := sp ⟨w, m⟩
  exact ⟨a, b, (congrArg Subtype.val p).trans (by rw [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]; rfl)⟩
theorem zero_adjoined_range (a c : Fin g → Fin g → ℂ) (i j : Fin g) : (((of a)ᵀ)ᴴ * H * (of c)ᵀ) i j = subfield_bounded_by_D_w H (c j) (a i) := by rw [Matrix.mul_assoc]; rfl
theorem mod_index (a : Fin g → Fin g → ℂ) (x : Fin g → ℝ) : (of a)ᵀ *ᵥ cast_to_complex x = ∑ i, x i • a i := funext fun k => by simp [mulVec, dotProduct, cast_to_complex, mul_comm]
theorem from_avg (k : lattice_relation_data Λ) (h : H.PosDef) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (subfield_bounded_by_D_w H l l').im = n) : ∃ (e f : Fin g → Fin g → ℂ) (n : ℕ) (T : V (Fin g) → Fin g → ℂ),
    (of f)ᵀ.det ≠ 0 ∧ symmetric_positive_definite_imaginary ((of f)ᵀ⁻¹ * (of e)ᵀ) ∧ n ≠ 0 ∧ (∀ a, (of f)ᵀ *ᵥ affine_transform ((of f)ᵀ⁻¹ * (of e)ᵀ) a = T a) ∧ (∀ a, T a ∈ Λ → a ∈ fiber_structure g) ∧ (∀ a ∈ fiber_structure g, T (n • a) ∈ Λ) ∧
      ∀ a b, sym a b = (subfield_bounded_by_D_w H (T a) (T b)).im := by
  obtain ⟨B, hB, alt, nd⟩ := eval_2 h
  obtain ⟨e, f, d, m, p, sp⟩ := integrality_gluing k alt nd fun l a l' b => hB l l' ▸ int l a l' b
  have d0 : ∀ i, (d i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (m i).2.2
  obtain ⟨f', hf'⟩ : ∃ f' : Fin g → Fin g → ℂ, ∀ i, f' i = (d i : ℝ)⁻¹ • f i := ⟨_, fun _ => rfl⟩
  have d_dx2 : ∀ i j, B (f' i) (f' j) = 0 := fun i j => by simp only [hf', map_smul, LinearMap.smul_apply, (p i j).2.1, smul_zero]
  have integer_valued_index_function : ∀ i j, B (e i) (f' j) = if i = j then 1 else 0 := fun i j => by
    rw [hf', map_smul, (p i j).2.2]
    split_ifs with q
    exacts [q ▸ inv_mul_cancel₀ (d0 i), smul_zero _]
  obtain ⟨dt, sg⟩ := hermitian_det_nonzero (N := (of f')ᵀ) (E := (of e)ᵀ) h one_pos (fun i j => by rw [zero_adjoined_range, hB, d_dx2]) (fun i j => by rw [zero_adjoined_range, hB, (p j i).1]) fun i j => by
    rw [zero_adjoined_range, hB, integer_valued_index_function]
    exact if_congr eq_comm rfl rfl
  obtain ⟨T, hT⟩ : ∃ T : V (Fin g) →ₗ[ℝ] Fin g → ℂ, ∀ a, T a = ∑ i, a.1 i • e i + ∑ i, a.2 i • f' i :=
    ⟨(Fintype.linearCombination ℝ e).coprod (Fintype.linearCombination ℝ f'), fun _ => rfl⟩
  have t : ∀ a, (of f')ᵀ *ᵥ affine_transform ((of f')ᵀ⁻¹ * (of e)ᵀ) a = T a := fun a => by
    rw [affine_transform, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ dt.isUnit, mod_index, mod_index, hT]
  refine ⟨e, f', ∏ i, d i, T, dt, sg, Finset.prod_ne_zero_iff.2 fun i _ => (m i).2.2, t, fun a o => ?_, fun a o => ?_, fun a b => ?_⟩
  · obtain ⟨u, v, q⟩ := sp _ o
    refine AddSubgroup.subset_closure ⟨(u, fun i => v i * d i), injective_embedding sg (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 dt.isUnit) ?_)⟩
    rw [t, t, q, hT]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Int.cast_smul_eq_zsmul ℝ _ _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [hf', smul_smul, ← Int.cast_smul_eq_zsmul ℝ]
    exact congrArg (· • f i) (by simp [lattice_span, d0])
  · rw [map_nsmul]
    refine (AddSubgroup.closure_le (Λ.comap ((∏ i, d i) • T).toAddMonoidHom)).2 ?_ o
    rintro _ ⟨l, rfl⟩
    show (∏ i, d i) • T (lattice_span l) ∈ Λ
    rw [hT, smul_add, Finset.smul_sum (f := fun i => (lattice_span l).2 i • f' i)]
    refine add_mem (nsmul_mem (sum_mem fun i _ => (Int.cast_smul_eq_zsmul ℝ (l.1 i) (e i)).symm ▸ zsmul_mem (m i).1 _) _) (sum_mem fun i _ => ?_)
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rw [hc, smul_comm, mul_comm, mul_smul, hf', ← Nat.cast_smul_eq_nsmul ℝ (d i), smul_inv_smul₀ (d0 i)]
    exact (Int.cast_smul_eq_zsmul ℝ (l.2 i) (c • f i)).symm ▸ zsmul_mem (nsmul_mem (m i).2.1 c) _
  · have jacobian_det_quotient_formula_quotient_eval_jacobian_determinant : ∀ i j, B (f' i) (e j) = -if j = i then 1 else 0 := fun i j => by rw [alt, integer_valued_index_function]
    have e_anticommutation := fun i j => (p i j).1
    rw [hB, hT, hT, sym, dotProduct_comm a.1, dotProduct_comm a.2]
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, e_anticommutation, d_dx2, integer_valued_index_function, jacobian_det_quotient_formula_quotient_eval_jacobian_determinant]
    simp [dotProduct, sub_eq_neg_add]

end theta_abelian_variety_heights.P.symplectic_basis_from_hermitian_form
