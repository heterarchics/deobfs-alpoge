module
public import Proofs.height_bound_degree_split

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open MvPolynomial

theorem aeval_option_elimination {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (eval_poly_ring_hom θ q) := by
  unfold eval_poly_ring_hom
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

theorem aeval_option_map {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval x (eval_poly_ring_hom θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  have h : ((fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) ∘ some) = x := rfl
  rw [aeval_option_elimination θ q (fun o => o.elim (algebraMap k L θ) x) rfl, h]

end valuation_height_bounds_3.derivations_and_power_series_independence
