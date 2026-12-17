module
public import Proofs.aeval_factorization_divisor

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace subtraction_law_exists
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ)

def torus_ideal (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b b' : Fin (r + 1)) :
    Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Ideal.span ({X (Sum.inl b) - 1, X (Sum.inr b') - 1} ∪ Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun i => rename Sum.inr (ρ i)))

theorem aeval_quotient_eq_mk_torus_quotients_and_separation (I : Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)) (q) :
    aeval (fun v => Ideal.Quotient.mk I (X v)) q = Ideal.Quotient.mk I q :=
  (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k I)) q).symm

theorem left_torus_point_exists {b b' : Fin (r + 1)} (hb : T.good_parametrization_structure b) :
    ∃ P : T.tree_truncation_data (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ torus_ideal ρ b b'),
      T.solution_point_data P b fun l => Ideal.Quotient.mk _ (X (Sum.inl l)) := by
  refine T.existence_of_specialization_graded_lifts_homogeneous hb ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (torus_ideal ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (torus_ideal ρ b b') (X (Sum.inl l))) =
      (fun v => Ideal.Quotient.mk (torus_ideal ρ b b') (X v)) ∘ Sum.inl from rfl, ← aeval_rename, aeval_quotient_eq_mk_torus_quotients_and_separation,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem right_torus_point_exists {b b' : Fin (r + 1)} (hb' : T.good_parametrization_structure b') :
    ∃ Q : T.tree_truncation_data (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ torus_ideal ρ b b'),
      T.solution_point_data Q b' fun l => Ideal.Quotient.mk _ (X (Sum.inr l)) := by
  refine T.existence_of_specialization_graded_lifts_homogeneous hb' ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (torus_ideal ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (torus_ideal ρ b b') (X (Sum.inr l))) =
      (fun v => Ideal.Quotient.mk (torus_ideal ρ b b') (X v)) ∘ Sum.inr from rfl, ← aeval_rename, aeval_quotient_eq_mk_torus_quotients_and_separation,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

def torus_quotient_lift (b b' : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) (hx : x b = 1)
    (hy : y b' = 1) (h_aeval_zero_26 : ∀ i, aeval x (ρ i) = 0) (h_cont_diff : ∀ i, aeval y (ρ i) = 0) :
    (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ torus_ideal ρ b b') →ₐ[k] L :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim x y)) fun a ha => by
    have hle : torus_ideal ρ b b' ≤ RingHom.ker (aeval (Sum.elim x y) : _ →ₐ[k] L) := by
      refine Ideal.span_le.mpr ?_
      rintro t (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · simp [hx]
      · simp [hy]
      · simp [aeval_rename, h_aeval_zero_26]
      · simp [aeval_rename, h_cont_diff]
    exact hle ha

theorem normalize_nonzero_coordinate_torus_quotients_and_separation {L : Type} [Field L] [Algebra k L] {P : T.tree_truncation_data L} {x : Fin (r + 1) → L} (h : T.compatibility_condition_extension_data_boundedness P x)
    {b : Fin (r + 1)} (hb : T.good_parametrization_structure b) (hxb : x b ≠ 0) : T.solution_point_data P b ((x b)⁻¹ • x) := by
  obtain ⟨j, hj, hP⟩ := h
  have h' := T.smul (u := x j / x b) hb hP (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
  convert h' using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem scale_weighted_homogeneous_point {L : Type} [Field L] [Algebra k L] {P : T.tree_truncation_data L} {j : Fin (r + 1)} {v : Fin (r + 1) → L}
    (h : T.solution_point_data P j v) {u : L} (hu : u ≠ 0) : T.compatibility_condition_extension_data_boundedness P (u • v) := by
  have frame_derivative_formula : v j = 1 := (T.valuation_condition_equiv_invariance h).1
  refine ⟨j, by simp [frame_derivative_formula, hu], ?_⟩
  convert h using 1
  ext l
  simp [frame_derivative_formula, hu]

end subtraction_law_exists
end valuation_height_bounds_3.derivation_height_main
