import Proofs.countable_compactness_encoding
import Mathlib.RingTheory.Nullstellensatz
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace transcendental_element_existence
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel

def interleave_sequences_transcendental_element_existence {R : Type} (x y : ℕ → R) (i : ℕ) : R := if i % 2 = 0 then x (i / 2) else y (i / 2)

theorem interleave_eq_complex_interleave (x y : ℕ → ℂ) : matrix_patch x y = interleave_sequences_transcendental_element_existence x y := rfl

theorem ring_hom_preserves_interleave_val {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : signed_nat_list) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold signed_nat_list.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem interleave_map_distributes {R S : Type} (f : R → S) (x y : ℕ → R) :
    (fun i => f (interleave_sequences_transcendental_element_existence x y i)) = interleave_sequences_transcendental_element_existence (fun i => f (x i)) (fun i => f (y i)) := by
  funext i; unfold interleave_sequences_transcendental_element_existence; split_ifs <;> rfl

theorem val_congr_on_support {R : Type} [CommRing R] (c : signed_nat_list) (u v : ℕ → R) (h : ∀ m ∈ c, ∀ i ∈ m.2, u i = v i) :
    c.val u = c.val v := by
  unfold signed_nat_list.val
  congr 1
  apply List.map_congr_left
  intro m hm
  congr 2
  exact List.map_congr_left (h m hm)

def bound_from_constraints (E : List signed_nat_list) : ℕ := (E.flatMap fun c => c.flatMap fun m => m.2).sum + 1

theorem index_lt_bound_transcendental_element_existence (E : List signed_nat_list) {c : signed_nat_list} (hc : c ∈ E) {m : Bool × List ℕ} (hm : m ∈ c) {i : ℕ}
    (hi : i ∈ m.2) : i < bound_from_constraints E := by
  have : i ∈ E.flatMap fun c => c.flatMap fun m => m.2 :=
    List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨m, hm, hi⟩⟩
  exact Nat.lt_succ_of_le (List.le_sum_of_mem this)

theorem val_congr_below_bound {R : Type} [CommRing R] (E : List signed_nat_list) {c : signed_nat_list} (hc : c ∈ E) (x y y' : ℕ → R)
    (h : ∀ j < bound_from_constraints E, y j = y' j) : c.val (interleave_sequences_transcendental_element_existence x y) = c.val (interleave_sequences_transcendental_element_existence x y') := by
  refine val_congr_on_support c _ _ fun m hm i hi => ?_
  unfold interleave_sequences_transcendental_element_existence
  split_ifs
  · rfl
  · exact h _ (lt_of_le_of_lt (Nat.div_le_self _ _) (index_lt_bound_transcendental_element_existence E hc hm hi))

theorem transfer {F Ω₁ Ω₂ : Type} [Field F] [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₂] (f₁ : F →+* Ω₁)
    (f₂ : F →+* Ω₂) (a : ℕ → F) (E : List signed_nat_list) (y : ℕ → Ω₁)
    (hy : ∀ c ∈ E, c.val (interleave_sequences_transcendental_element_existence (fun j => f₁ (a j)) y) = 0) :
    ∃ y' : ℕ → Ω₂, (∀ c ∈ E, c.val (interleave_sequences_transcendental_element_existence (fun j => f₂ (a j)) y') = 0) ∧
      ∀ i, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ f₂ (y' i) = 0 := by
  classical
  let m := bound_from_constraints E
  let Y : ℕ → MvPolynomial (Fin m) F := fun j => if h : j < m then X ⟨j, h⟩ else 0
  let g : signed_nat_list → MvPolynomial (Fin m) F := fun c => c.val (interleave_sequences_transcendental_element_existence (fun j => C (a j)) Y)
  let I : Ideal (MvPolynomial (Fin m) F) := Ideal.span {p | ∃ c ∈ E, p = g c}
  have hI : I ≠ ⊤ := by
    intro htop
    let ev : MvPolynomial (Fin m) F →+* Ω₁ := eval₂Hom f₁ fun i => y i
    have hle : I ≤ RingHom.ker ev := by
      rw [Ideal.span_le]
      rintro p ⟨c, hc, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, g]
      rw [← ring_hom_preserves_interleave_val ev, interleave_map_distributes]
      have e := val_congr_below_bound (R := Ω₁) E hc (fun j => f₁ (a j)) (fun i => ev (Y i)) y fun j hj => by simp [ev, Y, show j < m from hj]
      rw [show (fun i => ev (C (a i))) = fun j => f₁ (a j) from funext fun i => by simp [ev], e]
      exact hy c hc
    have h1 := hle (htop ▸ Submodule.mem_top : (1 : MvPolynomial (Fin m) F) ∈ I)
    simp at h1
  obtain ⟨z, hz⟩ : (zeroLocus (AlgebraicClosure F) I).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    have := vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F) I
    rw [h0, vanishingIdeal_empty, eq_comm, Ideal.radical_eq_top] at this
    exact hI this
  let _ := f₂.toAlgebra
  let σ : AlgebraicClosure F →ₐ[F] Ω₂ := IsAlgClosed.lift
  refine ⟨fun j => if h : j < m then σ (z ⟨j, h⟩) else 0, fun c hc => ?_, fun i => ?_⟩
  · have h0 : aeval z (g c) = 0 := (mem_zeroLocus_iff.mp hz) _ (Ideal.subset_span ⟨c, hc, rfl⟩)
    have h1 := congrArg σ h0
    rw [map_zero] at h1
    simp only [g] at h1
    rw [← ring_hom_preserves_interleave_val (aeval (R := F) z), interleave_map_distributes, ← ring_hom_preserves_interleave_val σ, interleave_map_distributes] at h1
    refine Eq.trans ?_ h1
    congr 1
    funext j
    unfold interleave_sequences_transcendental_element_existence
    split_ifs with h2
    · simp [AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    · simp only [Y]
      split_ifs with h3 <;> simp
  · by_cases h : i < m
    · obtain ⟨p, hp, hp0⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) (z ⟨i, h⟩)).algHom σ
      refine ⟨p, hp, ?_⟩
      simpa [h, Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp0
    · exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩

end transcendental_element_existence
end bounded_height_framework.algebraic_independence_bounding
