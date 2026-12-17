module
public import Proofs.weierstrass_division_poly

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial

def coprime_eval_identity_conjecture : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (A B e s : F) (N M : F[X]),
    s ^ 2 = e ^ 3 + A * e + B → s ≠ 0 → IsCoprime N M → N.degree < M.degree →
    (∀ (L : Type) [Field L] [Algebra F L] (x y : L),
        y ^ 2 = x ^ 3 + algebraMap F L A * x + algebraMap F L B →
        (∀ q : F[X], q ≠ 0 → aeval x q ≠ 0) →
        (∀ q : F[X], q ≠ 0 →
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) q ≠
            0) →
        aeval x N * aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x -
            algebraMap F L e) M =
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) N *
            aeval x M) →
    M.eval e ≠ 0


end valuation_height_bounds_4
