import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open NumberField IsDedekindDomain special_subvariety_dynamical_conjectures

namespace standard_extension_alias

def abs_val_from_ring_hom_to_complex (σ : dual_algebraic_closure_Q →+* ℂ) : AbsoluteValue dual_algebraic_closure_Q ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

lemma infinite_place_extends_to_complex {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] (w : InfinitePlace E) :
    ∃ σ : dual_algebraic_closure_Q →+* ℂ, ∀ a : E, σ (up a) = w.embedding a := by
  let _ : Algebra E ℂ := w.embedding.toAlgebra
  have : Algebra.IsAlgebraic E dual_algebraic_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := dual_algebraic_closure_Q)
  refine ⟨(IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[E] ℂ).toRingHom, fun a => ?_⟩
  exact (IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[E] ℂ).commutes a

lemma finite_place_extends_to_abs_val {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] (w : FinitePlace E) :
    ∃ f : AbsoluteValue dual_algebraic_closure_Q ℝ, (∀ a : E, f (up a) = w a) ∧ IsNonarchimedean f := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  let _ : NontriviallyNormedField (w.maximalIdeal.adicCompletion E) :=
    NontriviallyNormedField.ofNormNeOne ⟨FinitePlace.embedding w.maximalIdeal (algebraMap _ E x), by
      simpa using hx0, ((FinitePlace.norm_lt_one_iff_mem E (v := w.maximalIdeal) x).2 hx).ne⟩
  let L := AlgebraicClosure (w.maximalIdeal.adicCompletion E)
  let _ : Algebra E L := ((algebraMap (w.maximalIdeal.adicCompletion E) L).comp
    (FinitePlace.embedding w.maximalIdeal)).toAlgebra
  have : Algebra.IsAlgebraic E dual_algebraic_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := dual_algebraic_closure_Q)
  let ψ : dual_algebraic_closure_Q →ₐ[E] L := IsAlgClosed.lift
  let N := spectralMulAlgNorm (w.maximalIdeal.adicCompletion E) L
  let f : AbsoluteValue dual_algebraic_closure_Q ℝ :=
    { toFun := fun y => N (ψ y)
      map_mul' := fun y z => by simp [map_mul]
      nonneg' := fun y => apply_nonneg N _
      eq_zero' := fun y => by simp
      add_le' := fun y z => by simpa [map_add] using map_add_le_add N (ψ y) (ψ z) }
  refine ⟨f, fun a => ?_, fun y z => ?_⟩
  · change N (ψ (algebraMap E dual_algebraic_closure_Q a)) = w a
    rw [ψ.commutes a, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, spectralMulAlgNorm_def,
      spectralNorm_extends, FinitePlace.norm_embedding_eq]
  · change N (ψ (y + z)) ≤ max (N (ψ y)) (N (ψ z))
    rw [map_add]
    exact isNonarchimedean_spectralNorm (ψ y) (ψ z)

end standard_extension_alias

open standard_extension_alias in
theorem standard_extensions_exist_main_approximation_theorem : standard_extension_alias := by
  intro E _ _ _
  choose σ hσ using fun w : InfinitePlace E => infinite_place_extends_to_complex w
  choose f hf hn using fun w : FinitePlace E => finite_place_extends_to_abs_val w
  refine ⟨⟨fun w => abs_val_from_ring_hom_to_complex (σ w), f, fun w a => ?_, hf⟩, ⟨fun w => ⟨σ w, fun a => rfl⟩, hn⟩⟩
  change ‖σ w (up a)‖ = w a
  rw [hσ, InfinitePlace.norm_embedding_eq]

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
