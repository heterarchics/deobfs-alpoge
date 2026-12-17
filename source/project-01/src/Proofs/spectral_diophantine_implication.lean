import Proofs.irreducibility_framework
import Proofs.transcendence_basis_transfer_9

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial transcendence_basis_transfer
theorem opaque_implication_3 : auxiliary_data_spectral_sl2_analytic → irreducibility_data → diophantine_approximation_transfer_ideal_saturation_main_theorems := by
  intro _ u N n d E R J _ _ _ _ _ G l S x D hd p Ω R' _ _ _ φ j holds_commutation_under_algebra_map ⟨h1, h2, h3⟩
  let _ := φ.toAlgebra
  let _ := ((algebraMap Ω R').comp φ).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_ringHom φ.injective
  let j' : R →ₐ[E] R' := ⟨j, h1⟩
  have ld := (u.to_function.1 E Ω R' R j' p.frame.fg holds_commutation_under_algebra_map ⟨h2, h3⟩).2.1
  have t := top j' p.top h2
  have x1 : (j ∘ x) l = 1 := (congrArg j p.one).trans (map_one j)
  obtain ⟨D', G_composition, -⟩ := (u.main_result_6_2 Ω R' (t ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _) :) (Fin n) _ (integrality_gluing j' ld p.frame.tb h3)).1
  refine ⟨D', ⟨Function.ne_iff.2 ⟨l, x1.trans_ne one_ne_zero⟩, fun f k hf => ⟨fun s => ?_, fun z => alg_indep_elim j' ld x f z (saturation_2 (gen (span_2 φ G))) fun g sub q l' => ?_⟩⟩, x1, t, G_composition⟩
  · obtain ⟨e, he⟩ := s l
    have z : aeval (j ∘ x) (X l ^ e * f) = 0 := (Ideal.span_le (I := RingHom.ker (aeval (j ∘ x) : exponential_map_posdef N Ω →ₐ[Ω] R'))).2 (Set.range_subset_iff.2 fun i =>
      (ev j' x (G i)).trans ((congrArg j' ((p.build_monic_poly.2 _ d (hd i)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩)).trans (map_zero _))) he
    rwa [map_mul, map_pow, aeval_X, x1, one_pow, one_mul] at z
  · obtain ⟨e, he⟩ := (p.build_monic_poly.2 g k fun α m => hf (mem_support_iff.1 (sub (mem_support_iff.2 m)))).2 q l'
    have m : map φ (X l' ^ e * g) ∈ gen (span_2 φ G) := (Ideal.span_le (I := (gen (span_2 φ G)).comap (map φ))).2
      (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨i, rfl⟩) he
    rw [map_mul, map_pow, map_X] at m
    exact ⟨e, m⟩
end ideal_saturation_main_theorems
