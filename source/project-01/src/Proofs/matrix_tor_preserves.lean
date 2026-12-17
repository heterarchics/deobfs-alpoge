import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_linear_map_lift
set_option autoImplicit false

namespace matrix_quadratic_form_bounds
open Matrix

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma toR_preserves_matrix_mul (A B : real_matrix g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul_ratCast A B

private lemma toR_preserves_matrix_sub (A B : real_matrix g ℚ) : toR (A - B) = toR A - toR B :=
  Matrix.map_sub _ (fun a b => Rat.cast_sub a b) A B

private lemma toR_add (A B : real_matrix g ℚ) : toR (A + B) = toR A + toR B :=
  Matrix.map_add _ (fun a b => Rat.cast_add a b) A B

private lemma toR_preserves_transpose (A : real_matrix g ℚ) : toR Aᵀ = (toR A)ᵀ :=
  Matrix.transpose_map

private lemma toR_map_jordan_block : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toR, Matrix.J, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma toR_preserves_single_entry (i j : Fin g ⊕ Fin g) :
    toR (single i j (1 : ℚ)) = single i j (1 : ℝ) := by
  ext a b
  simp [toR, Matrix.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]

private lemma real_matrix_zero_if_trace_orthogonal (M : real_matrix g ℝ) (h : ∀ C : real_matrix g ℚ, (toR C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [toR_preserves_single_entry, trace_single_mul, one_smul] at hij
  simpa using hij

private lemma rational_matrix_zero_if_trace_orthogonal (M : real_matrix g ℚ) (h : ∀ C : real_matrix g ℚ, (C * M).trace = 0) :
    M = 0 := by
  ext i j
  have hij := h (single j i 1)
  rw [trace_single_mul, one_smul] at hij
  simpa using hij

private lemma trace_commutator_identity_matrix_quadratic_form_bounds_2 {R : Type} [CommRing R] (A B X : real_matrix g R) :
    ((A * B - B * A) * X).trace = (B * (X * A - A * X)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc B A X]
  congr 1
  rw [← Matrix.mul_assoc, trace_mul_comm (B * X) A, Matrix.mul_assoc]

private lemma trace_identity_symplectic_transpose {R : Type} [CommRing R] (A B : real_matrix g R) :
    ((Bᵀ * (J (Fin g) R)ᵀ + B * J (Fin g) R) * A).trace =
      (B * (Aᵀ * J (Fin g) R + J (Fin g) R * A)).trace := by
  rw [Matrix.add_mul, Matrix.mul_add, trace_add, trace_add, Matrix.mul_assoc B (J (Fin g) R) A]
  congr 1
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    trace_mul_comm, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

private lemma mem_carrier_iff_trace_q_form (𝔩 : Lie g) (T : Set (real_matrix g ℚ))
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : real_matrix g ℝ) :
    Y ∈ real_span_lie 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have h_set_eq_singleton : (𝔩 : Set (real_matrix g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := Set.ext hT
  show Y ∈ real_span_of_rational_set (𝔩 : Set (real_matrix g ℚ)) ↔ _
  rw [h_set_eq_singleton]
  exact (real_lie_algebra_axiom_main g).2.1 T Y

private lemma lie_algebra_exists_defining_set (𝔩 : Lie g) :
    ∃ T : Set (real_matrix g ℚ), ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  obtain ⟨T, hT⟩ := ((real_lie_algebra_axiom_main g).1 𝔩.toSubmodule).2
  exact ⟨T, fun A => by simpa using hT A⟩

private lemma dual_of_sinter_eq_infi (𝒮 : Set (Lie g)) : real_span_lie (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, real_span_lie 𝔥 := by
  choose T hT using fun 𝔥 : Lie g => lie_algebra_exists_defining_set 𝔥
  have h : ∀ A, A ∈ sInf 𝒮 ↔ ∀ B ∈ ⋃ 𝔥 ∈ 𝒮, T 𝔥, (B * A).trace = 0 := by
    intro A
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf]
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_iUnion, hT]
    exact ⟨fun h B ⟨𝔥, h_intro_114, hB⟩ => h 𝔥 h_intro_114 B hB, fun h 𝔥 h_intro_114 B hB => h B ⟨𝔥, h_intro_114, hB⟩⟩
  ext Y
  simp only [Submodule.mem_iInf, mem_carrier_iff_trace_q_form _ _ h, mem_carrier_iff_trace_q_form _ _ (hT _), Set.mem_iUnion]
  exact ⟨fun h 𝔥 h_intro_114 B hB => h B ⟨𝔥, h_intro_114, hB⟩, fun h B ⟨𝔥, h_intro_114, hB⟩ => h 𝔥 h_intro_114 B hB⟩

private def symplectic_lie_algebra (g : ℕ) : Lie g where
  carrier := {A | subring_second_projection_condition A}
  zero_mem' := by simp [subring_second_projection_condition]
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, subring_second_projection_condition] at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hA, hB, add_zero]
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq, subring_second_projection_condition] at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]
  lie_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, subring_second_projection_condition, Ring.lie_def] at *
    have hA' : Aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * A) := eq_neg_of_add_eq_zero_left hA
    have hB' : Bᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * B) := eq_neg_of_add_eq_zero_left hB
    have h1 : Bᵀ * (Aᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * B * A := by
      rw [hA', Matrix.mul_neg, ← Matrix.mul_assoc, hB', Matrix.neg_mul, neg_neg]
    have h2 : Aᵀ * (Bᵀ * J (Fin g) ℚ) = J (Fin g) ℚ * A * B := by
      rw [hB', Matrix.mul_neg, ← Matrix.mul_assoc, hA', Matrix.neg_mul, neg_neg]
    rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, h1, h2, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    abel

private lemma symplectic_lie_algebra_mem_iff (A : real_matrix g ℚ) : A ∈ symplectic_lie_algebra g ↔ subring_second_projection_condition A := Iff.rfl

private lemma symplectic_lie_algebra_trace_characterization (A : real_matrix g ℚ) : A ∈ symplectic_lie_algebra g ↔
    ∀ C ∈ Set.range fun B : real_matrix g ℚ => Bᵀ * (J (Fin g) ℚ)ᵀ + B * J (Fin g) ℚ, (C * A).trace = 0 := by
  rw [symplectic_lie_algebra_mem_iff, subring_second_projection_condition, Set.forall_mem_range]
  simp only [trace_identity_symplectic_transpose]
  exact ⟨fun h B => by rw [h, Matrix.mul_zero, trace_zero], rational_matrix_zero_if_trace_orthogonal _⟩

private lemma dual_symplectic_lie_algebra_eq_predicate (Y : real_matrix g ℝ) : Y ∈ real_span_lie (symplectic_lie_algebra g) ↔ subring_second_projection_condition Y := by
  rw [mem_carrier_iff_trace_q_form _ _ symplectic_lie_algebra_trace_characterization, Set.forall_mem_range, subring_second_projection_condition]
  simp only [toR_add, toR_preserves_matrix_mul, toR_preserves_transpose, toR_map_jordan_block, trace_identity_symplectic_transpose]
  exact ⟨real_matrix_zero_if_trace_orthogonal _, fun h B => by rw [h, Matrix.mul_zero, trace_zero]⟩

private lemma dual_normalizer_characterization (𝔩 : Lie g) (Y : real_matrix g ℝ) :
    Y ∈ real_span_lie 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ real_span_lie 𝔩 := by
  obtain ⟨T, hT⟩ := lie_algebra_exists_defining_set 𝔩
  have hN : ∀ X, X ∈ 𝔩.normalizer ↔
      ∀ C ∈ {C | ∃ A ∈ 𝔩, ∃ B ∈ T, C = A * B - B * A}, (C * X).trace = 0 := by
    intro X
    rw [LieSubalgebra.mem_normalizer_iff]
    simp only [Ring.lie_def, hT, Set.mem_ofPred_eq]
    constructor
    · rintro h C ⟨A, hA, B, hB, rfl⟩
      rw [trace_commutator_identity_matrix_quadratic_form_bounds_2]
      exact h A hA B hB
    · intro h A hA B hB
      rw [← trace_commutator_identity_matrix_quadratic_form_bounds_2]
      exact h _ ⟨A, hA, B, hB, rfl⟩
  rw [mem_carrier_iff_trace_q_form _ _ hN]
  simp only [mem_carrier_iff_trace_q_form _ _ hT, Set.mem_ofPred_eq]
  constructor
  · intro h A hA B hB
    rw [← trace_commutator_identity_matrix_quadratic_form_bounds_2, ← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul, ← toR_preserves_matrix_sub]
    exact h _ ⟨A, hA, B, hB, rfl⟩
  · rintro h C ⟨A, hA, B, hB, rfl⟩
    rw [toR_preserves_matrix_sub, toR_preserves_matrix_mul, toR_preserves_matrix_mul, trace_commutator_identity_matrix_quadratic_form_bounds_2]
    exact h A hA B hB

private lemma centralizer_lie_algebra_exists (T : Set (real_matrix g ℚ)) : ∃ 𝔷 : Lie g,
    (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
      ∀ Y, Y ∈ real_span_lie 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y := by
  let 𝔷 : Lie g :=
    { carrier := {A | ∀ B ∈ T, A * B = B * A}
      zero_mem' := by simp
      add_mem' := by
        intro A A' hA hA' B hB
        rw [Matrix.add_mul, Matrix.mul_add, hA B hB, hA' B hB]
      smul_mem' := by
        intro c A hA B hB
        rw [Matrix.smul_mul, Matrix.mul_smul, hA B hB]
      lie_mem' := by
        intro A A' hA hA' B hB
        simp only [Ring.lie_def]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hA' B hB, ← Matrix.mul_assoc, hA B hB,
          Matrix.mul_assoc A' A B, hA B hB, ← Matrix.mul_assoc, hA' B hB, Matrix.mul_assoc,
          Matrix.mul_assoc] }
  have hmem : ∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A := fun A => Iff.rfl
  have pred_trace : ∀ A, A ∈ 𝔷 ↔
      ∀ D ∈ {D | ∃ B ∈ T, ∃ C : real_matrix g ℚ, D = B * C - C * B}, (D * A).trace = 0 := by
    intro A
    rw [hmem]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro h D ⟨B, hB, C, rfl⟩
      rw [trace_commutator_identity_matrix_quadratic_form_bounds_2, h B hB, sub_self, Matrix.mul_zero, trace_zero]
    · intro h B hB
      rw [← sub_eq_zero]
      exact rational_matrix_zero_if_trace_orthogonal _ fun C => by
        rw [← trace_commutator_identity_matrix_quadratic_form_bounds_2]
        exact h _ ⟨B, hB, C, rfl⟩
  refine ⟨𝔷, hmem, fun Y => ?_⟩
  rw [mem_carrier_iff_trace_q_form _ _ pred_trace]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h B hB
    rw [← sub_eq_zero]
    exact real_matrix_zero_if_trace_orthogonal _ fun C => by
      rw [← trace_commutator_identity_matrix_quadratic_form_bounds_2, ← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul, ← toR_preserves_matrix_sub]
      exact h _ ⟨B, hB, C, rfl⟩
  · rintro h D ⟨B, hB, C, rfl⟩
    rw [toR_preserves_matrix_sub, toR_preserves_matrix_mul, toR_preserves_matrix_mul, trace_commutator_identity_matrix_quadratic_form_bounds_2, h B hB, sub_self, Matrix.mul_zero, trace_zero]

theorem gl_secondary_theorem : analytic_coordinate_subalgebra := by
  intro g
  refine ⟨dual_of_sinter_eq_infi, ⟨symplectic_lie_algebra g, symplectic_lie_algebra_mem_iff, dual_symplectic_lie_algebra_eq_predicate⟩,
    dual_normalizer_characterization, centralizer_lie_algebra_exists, fun τ hτ => ?_⟩
  have hcx : ∀ 𝔥 ∈ {𝔥 : Lie g | cast_to_complex τ ∈ real_span_lie 𝔥}, cast_to_complex τ ∈ real_span_lie 𝔥 := fun 𝔥 h => h
  have hmt : cast_to_complex τ ∈ real_span_lie (minimal_sub_object τ) := by
    show cast_to_complex τ ∈ real_span_lie (sInf {𝔥 : Lie g | cast_to_complex τ ∈ real_span_lie 𝔥})
    rw [dual_of_sinter_eq_infi]
    simpa only [Submodule.mem_iInf] using hcx
  have homogeneous_submodule_as_span : cast_to_complex τ ∈ real_span_lie (symplectic_lie_algebra g) :=
    (dual_symplectic_lie_algebra_eq_predicate _).2 ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ).2.1
  refine ⟨⟨hτ, fun A hA => (symplectic_lie_algebra_mem_iff A).1
    ((sInf_le (show symplectic_lie_algebra g ∈ {𝔥 : Lie g | cast_to_complex τ ∈ real_span_lie 𝔥} from homogeneous_submodule_as_span) : minimal_sub_object τ ≤ _) hA), hmt⟩, fun 𝔥 h => sInf_le h⟩

end matrix_quadratic_form_bounds
