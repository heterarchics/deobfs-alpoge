module
public import Proofs.weierstrass_point_map

@[expose] public section

namespace valuation_height_bounds_3

variable {F : Type} [Field F] [CharZero F]

theorem fixed_element_is_rational {x : AlgebraicClosure F}
    (hx : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, g x = x) :
    x ∈ (algebraMap F (AlgebraicClosure F)).range :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx

theorem galois_invariant_polynomial_descends {p : Polynomial (AlgebraicClosure F)}
    (hp : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      p.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = p) :
    ∃ q : Polynomial F, q.map (algebraMap F (AlgebraicClosure F)) = p := by
  refine (Polynomial.lifts_iff_set_range p).mp ((Polynomial.lifts_iff_coeff_lifts p).mpr fun n ↦ ?_)
  refine fixed_element_is_rational fun g ↦ ?_
  simpa using congrArg (Polynomial.coeff · n) (hp g)

end valuation_height_bounds_3
