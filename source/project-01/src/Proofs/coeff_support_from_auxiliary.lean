import Proofs.irreducibility_framework
import Proofs.flat_localization_prime

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial
theorem stalk_valuation_subring_correspondence : auxiliary_data_spectral_sl2_analytic → coeff_in_support_range := by
  intro o N c A E J _ _ _ _ ι G f inj sum_is_type_fn hs k _ φ x on
  obtain ⟨l, xl⟩ := Function.ne_iff.1 on.1
  obtain ⟨e, he⟩ := hs l
  obtain ⟨μ, κ, h, hG, n⟩ := sum_is_type_fn k φ x on
  rw [eval₂_mul] at n
  have := RingHom.ker_isPrime (eval₂Hom φ x)
  obtain ⟨Q, project_to_tail, le, int_vec_to_rat, c0⟩ := iterated_tower_bounds.alg_indep_elim (G ∘ μ) κ (RingHom.ker (eval₂Hom φ x)) (fun i => on.2 _ (Ideal.subset_span ⟨μ i, rfl⟩)) (right_ne_zero_of_mul n)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : exponential_map_posdef N A →+* Q.ResidueField, ∀ g, ψ g = 0 ↔ g ∈ Q := ⟨algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : FractionRing A →+* Q.ResidueField, ∀ a, χ (algebraMap A _ a) = (ψ.comp C) a :=
    ⟨_, IsFractionRing.lift_algebraMap ((injective_iff_map_eq_zero _).2 fun a z => c0 a ((hψ _).1 z))⟩
  obtain ⟨ι', hι⟩ : ∃ ι' : FractionRing A →+* E, ∀ a, ι' (algebraMap A _ a) = ι a := ⟨_, IsFractionRing.lift_algebraMap inj⟩
  let _ := ι'.toAlgebra
  have mm : ∀ g : exponential_map_posdef N A, map (algebraMap (FractionRing A) E) (map (algebraMap A (FractionRing A)) g) = map ι g := fun g =>
    (map_map _ _ g).trans (congrArg (map · g) (RingHom.ext hι))
  have ev : ∀ g : exponential_map_posdef N A, eval₂Hom χ (fun i => ψ (X i)) (map (algebraMap A (FractionRing A)) g) = ψ g := fun g => by
    rw [eval₂Hom_map_hom, show χ.comp (algebraMap A (FractionRing A)) = ψ.comp C from RingHom.ext hχ]
    exact (map_mvPolynomial_eq_eval₂ ψ g).symm
  have m : map (algebraMap A (FractionRing A)) (X l ^ e * f) ∈ gen (span_2 (algebraMap A (FractionRing A)) G) := (o.field N _ E _).1.le (by
    rw [Ideal.mem_comap, mm, map_mul, map_pow, map_X]
    exact Ideal.span_le.2 (Set.range_subset_iff.2 fun j => by
      rw [span_2, ← mm]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)) he)
  have z : eval₂Hom φ x (X l ^ e * f) = 0 := le ((hψ _).1 ((ev _).symm.trans ((Ideal.span_le (I := RingHom.ker (eval₂Hom χ fun i => ψ (X i)))).2
    (Set.range_subset_iff.2 fun j => (ev _).trans ((hψ _).2 ((project_to_tail.mem_or_mem (int_vec_to_rat (hG j))).resolve_left fun q => left_ne_zero_of_mul n (le q)))) m)))
  rw [map_mul, map_pow, eval₂Hom_X'] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero e xl)
end ideal_saturation_main_theorems
