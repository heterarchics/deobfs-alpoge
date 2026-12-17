import Proofs.dual_number_product_coeff

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace maps_condition

def bound_sq (g : ℕ) : ℕ := (4 * g + 1) ^ 2

theorem bound_sq_monotone : Monotone bound_sq := fun _ _ h => Nat.pow_le_pow_left (by omega) 2

theorem bound_sq_dominates_id (g : ℕ) : g ≤ bound_sq g := by
  unfold bound_sq
  nlinarith

theorem bound_sq_le_graceful {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : bound_sq b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold bound_sq
  rcases Nat.lt_or_ge b 2 with h | h
  · interval_cases b <;> norm_num
  · calc (4 * b + 1) ^ 2 ≤ ((b + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      _ = (b + 2) ^ 4 := by ring
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_bound_sq_le_iterate_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {k g : ℕ} (hk : k ≤ g) :
    bound_sq^[k] g ≤ diag_is_fast_growing G g := by
  have fiber_product_construction : id ≤ G := fun b => le_trans (bound_sq_dominates_id b) (bound_sq_le_graceful hG b)
  have h_iterate_bound_9 : k ≤ G^[99] g := le_trans hk (Function.id_le_iterate_of_id_le fiber_product_construction 99 g)
  calc bound_sq^[k] g ≤ G^[k] g := Monotone.iterate_le_of_le bound_sq_monotone (bound_sq_le_graceful hG) k g
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le fiber_product_construction h_iterate_bound_9 g
    _ = diag_is_fast_growing G g := rfl

theorem fin_cons_prod_decompose {M : Type} [CommMonoid M] {d k : ℕ} (f : (Fin (k + 1) → Fin d) → M) :
    ∏ s, f s = ∏ s : Fin k → Fin d, ∏ a, f (Fin.cons a s) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Fin d) (fun p => f (Fin.cons p.1 p.2)) f
      (fun _ => rfl),
    Fintype.prod_prod_type, Finset.prod_comm]

theorem hilbert_irreducibility_main_hilbert_irreducibility_growth (f_is_additive : polynomial_l1_norm_height) (roots : vandermonde_main_results.multivariate_product_lift) (k : ℕ) :
    ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ),
        d + k ≤ g → main_estimates_and_descent g H →
      ∃ R : MvPolynomial τ ℤ, main_estimates_and_descent (bound_sq^[k] g) R ∧ ∀ (A : Type) [CommRing A]
          (z : Fin d → A) (y : τ → A),
        y ∘ u = vandermonde_main_results.fst_divisor_height z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H := by
  induction k with
  | zero =>
    intro g d τ u H _ hH
    refine ⟨rename (Sum.elim Fin.elim0 id) H,
        (f_is_additive (Fin 0 ⊕ τ) τ g g H H).2.2.2.2.2.2.2.2.2.1 hH _, ?_⟩
    intro A _ z y _
    rw [Fintype.prod_unique, aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · exact i.elim0
    · rfl
  | succ k ih =>
    intro g d τ u H hdk hH
    let ρ : Fin (k + 1) ⊕ τ → Option (Fin k ⊕ τ) :=
      Sum.elim (Fin.cases none fun i => some (Sum.inl i)) fun t => some (Sum.inr t)
    obtain ⟨R₁, hR₁, hv₁⟩ := roots g d (Fin k ⊕ τ) (Sum.inr ∘ u) (rename ρ H)
      ((f_is_additive (Fin (k + 1) ⊕ τ) (Option (Fin k ⊕ τ)) g g H H).2.2.2.2.2.2.2.2.2.1 hH ρ)
    have hR₁' : main_estimates_and_descent (bound_sq g) R₁ :=
      (f_is_additive (Fin k ⊕ τ) (Fin k ⊕ τ) _ _ R₁ R₁).1 (Nat.pow_le_pow_left (by omega) 2) hR₁
    obtain ⟨R, hR, boolean_component_weight⟩ := ih (bound_sq g) d τ u R₁ (by have := bound_sq_dominates_id g; omega) hR₁'
    refine ⟨R, hR, ?_⟩
    intro A _ z y hy
    rw [boolean_component_weight A z y hy, fin_cons_prod_decompose]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hv₁ A z (Sum.elim (z ∘ s) y) (by rw [← hy]; rfl)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · cases i using Fin.cases <;> rfl
    · rfl

end maps_condition

theorem hilbert_irreducibility_package : vandermonde_main_results.maps_condition := by
  intro f_is_additive roots G G' left_kernel_of_one_minus_eps g d k τ u H hdk hH
  obtain ⟨R, hR, boolean_component_weight⟩ := maps_condition.hilbert_irreducibility_main_hilbert_irreducibility_growth f_is_additive roots k g d τ u H hdk hH
  refine ⟨R, (f_is_additive τ τ _ _ R R).1 ?_ hR, boolean_component_weight⟩
  calc maps_condition.bound_sq^[k] g ≤ diag_is_fast_growing G g :=
        maps_condition.iterate_bound_sq_le_iterate_G left_kernel_of_one_minus_eps.1 (by omega)
    _ ≤ G' g := left_kernel_of_one_minus_eps.2 g

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results
