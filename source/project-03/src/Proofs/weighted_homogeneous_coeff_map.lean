import Proofs.additive_spec_hom

set_option linter.unusedSectionVars false
namespace vanishing_ideal_cone_geometry

open MvPolynomial galois_stabilizer_arithmetic
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]
namespace polynomial_coefficient_mapping

variable {A B Ω σ M : Type}

noncomputable def map_coeff_ring_hom [CommRing A] [CommRing B] (l : A → B) (p : MvPolynomial σ A) :
    MvPolynomial σ B := ∑ m ∈ p.support, monomial m (l (p.coeff m))

theorem map_coeff_preserves_weighted_homogeneity [CommRing A] [CommRing B] [AddCommMonoid M] (l : A → B) {p : MvPolynomial σ A}
    {w : σ → M} {d : M} (h : IsWeightedHomogeneous w p d) : IsWeightedHomogeneous w (map_coeff_ring_hom l p) d :=
  IsWeightedHomogeneous.sum _ _ _ fun _ hm =>
    isWeightedHomogeneous_monomial _ _ _ (h (mem_support_iff.1 hm))

theorem eval2_map_mv_polynomial [CommRing A] [CommRing B] [CommRing Ω] (l : A → B) (e : B →+* Ω) (x : σ → Ω)
    (p : MvPolynomial σ A) : eval₂ e x (map_coeff_ring_hom l p) =
      ∑ m ∈ p.support, e (l (p.coeff m)) * ∏ s ∈ m.support, x s ^ m s := by
  simp only [map_coeff_ring_hom, eval₂_sum, eval₂_monomial, Finsupp.prod]

theorem loc_scale [CommRing A] [Field Ω] (e : A →+* Ω) {J : Type} {ι : J → Type}
    {p : MvPolynomial (Σ j, ι j) A} {d : J →₀ ℕ}
    (h : IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) p d)
    {x x' : ∀ j, ι j → Ω} {c : J → Ω} (hc : ∀ j, x' j = c j • x j) :
    eval₂ e (fun s => x' s.1 s.2) p =
      (d.prod fun j n => c j ^ n) * eval₂ e (fun s => x s.1 s.2) p := by
  have key : ∀ m : (Σ j, ι j) →₀ ℕ, ((Finsupp.weight (fun s : Σ j, ι j => Finsupp.single s.1 1)
      m).prod fun j n => c j ^ n) = m.prod fun s n => c s.1 ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← h (mem_support_iff.1 hm), key, mul_left_comm, Finsupp.prod, ← Finset.prod_mul_distrib]
  simp only [hc, Pi.smul_apply, smul_eq_mul, mul_pow]

theorem prod_pow_ne_zero [Field Ω] {J : Type} (d : J →₀ ℕ) {c : J → Ω} (h : ∀ j, c j ≠ 0) :
    (d.prod fun j n => c j ^ n) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h j)

end polynomial_coefficient_mapping

open polynomial_coefficient_mapping
end vanishing_ideal_cone_geometry
