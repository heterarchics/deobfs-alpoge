import Proofs.algebraic_element_ratios
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial IntermediateField E291425
open reduction_valuation_roth (ratio_in_field)
variable {κ : Type} [Field κ]

theorem transcendental_algebraic_criterion (Ω : Type) [Field Ω] [Algebra κ Ω] [IsAlgClosed Ω] [Algebra (dual_basis_structure_galois_valuation_descent κ) Ω] [IsScalarTower κ (dual_basis_structure_galois_valuation_descent κ) Ω]
    [Algebra.IsAlgebraic (dual_basis_structure_galois_valuation_descent κ) Ω] [IsAlgClosed κ] [CharZero κ] (frobenius_composition : main_conjecture_approximation_germ_main) (scaled_pair_construction_from_families : power_lift_implies_trivial) {f : homogeneous_injective_system κ 2} (d2 : 2 ≤ f.d)
    {A B : hermitian_complex_structure κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (unit_type_decidable : Transcendental κ (adjugate_matrix_from_b A B))
    (al : IsAlgebraic κ⟮algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω (adjugate_matrix_from_b A B)⟯ (algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω (adjugate_matrix_from_b (f.pull A) (f.pull B)))) : valuation_span_bounds f := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 + 1) → Ω, ∀ P : hermitian_complex_structure κ 2, aeval x P = algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω (algebraMap (hermitian_complex_structure κ 2) (dual_basis_structure_galois_valuation_descent κ) P) :=
    ⟨_, fun P => (AlgHom.congr_fun (aeval_unique ((IsScalarTower.toAlgHom κ (dual_basis_structure_galois_valuation_descent κ) Ω).comp
      (IsScalarTower.toAlgHom κ (hermitian_complex_structure κ 2) (dual_basis_structure_galois_valuation_descent κ)))) P).symm⟩
  have ind : AlgebraicIndependent κ x := algebraicIndependent_iff_injective_aeval.2 fun a b h =>
    IsFractionRing.injective (hermitian_complex_structure κ 2) (dual_basis_structure_galois_valuation_descent κ) ((algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω).injective ((hx a).symm.trans (h.trans (hx b))))
  have max_valuation : ∀ P : hermitian_complex_structure κ 2, aeval x P ∈ adjoin κ (Set.range x) := fun P => algebra_adjoin_le_adjoin κ _ (by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have lower_half_digit : ∀ b : dual_basis_structure_galois_valuation_descent κ, algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω b ∈ adjoin κ (Set.range x) := fun b => by
    obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := hermitian_complex_structure κ 2) b
    rw [map_div₀, ← hx, ← hx]; exact div_mem (max_valuation P) (max_valuation Q)
  have alg : ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := fun a =>
    (Algebra.IsAlgebraic.isAlgebraic (R := dual_basis_structure_galois_valuation_descent κ) a).ringHom_of_comp_eq
      ((algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω).codRestrict (adjoin κ (Set.range x)) lower_half_digit) (RingHom.id Ω) (RingHom.injective _) (RingHom.ext fun _ => rfl)
  obtain ⟨φ, -, hφ⟩ := frobenius_composition.2 κ Ω f d2 x ind alg
  have eg : ∀ A B : hermitian_complex_structure κ 2, algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω (adjugate_matrix_from_b A B) = aeval x A / aeval x B := fun A B => by
    rw [hx, hx]; exact map_div₀ _ _ _
  have mu : algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω (adjugate_matrix_from_b A B) ∈ adjoin κ (ratio_in_field x) := by rw [eg]; exact aeval_ratio_in_adjoin hA hB (ind.ne_zero 0)
  have h1 := (hφ 1).app
  rw [f.pow_one_2] at h1
  have hp : ∀ A : hermitian_complex_structure κ 2, (φ ^ 1) (aeval x A) = aeval x (f.pull A) := fun A => by
    rw [comp_aeval_apply, homogeneous_injective_system.pull_aeval_commute]; exact congrArg (aeval · A) (funext h1)
  refine scaled_pair_construction_from_families κ Ω f d2 1 x (φ ^ 1) (algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω (adjugate_matrix_from_b A B)) one_pos ⟨hφ 1, isAlgebraic_algebraMap (⟨_, mu⟩ : adjoin κ (ratio_in_field x)),
    (transcendental_algebraMap_iff (algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω).injective).2 unit_type_decidable, ?_⟩ mu
  have e : (φ ^ 1) (algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω (adjugate_matrix_from_b A B)) = algebraMap (dual_basis_structure_galois_valuation_descent κ) Ω (adjugate_matrix_from_b (f.pull A) (f.pull B)) := by
    rw [eg, eg, map_div₀, hp, hp]
  rw [e]; exact al

end height_chain_conjectures.approximation_germ_main
