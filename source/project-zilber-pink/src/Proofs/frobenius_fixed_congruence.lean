import Proofs.root_of_unity_uniqueness
import Proofs.idempotent_lift_etale

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.R
open pade_approximation_main.E

theorem frobenius_fixed_point_congruence : root_of_unity_uniqueness := fun p V n R _ t hp _ v g S _ ι c => by
  obtain ⟨-, _, -⟩ := (exists_compl_x p n R t hp g).2 S ι c
  obtain ⟨c, i⟩ := equiv_iff_matrix_eq.1 c
  have := g.2.2
  have := domain_quotient_transfer i
  obtain ⟨k, _, _, y, -, z⟩ := exists_field_hom_nonvanishing hp (comp_ev_commutes ι t ▸ (etale_of_quotient_map g.1).comp i.etale_and_subring) (r := 1) (mt mk_eq_zero_iff_dvd.2 one_ne_zero)
  cases nonempty_fintype k
  have := (CharP.charP_iff_prime_eq_zero hp).2 z
  have d : p ∣ Fintype.card k := (CharP.cast_eq_zero_iff _ p _).1 (FiniteField.cast_card_eq_zero _)
  obtain ⟨M, e⟩ := Nat.exists_eq_add_of_lt (Fintype.one_lt_card (α := k))
  obtain ⟨ω, h⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity (1 + M) S)
  refine ⟨1 + M, ω.1, .of_dvd_right (e ▸ d) (by simp), (mem_rootsOfUnity' _ _).1 ω.2, fun x x' a r l =>
    (ring_hom_extension_lemma hp g c i).1 V (x'.comp (Subring.subtype _)) (x.comp (Subring.subtype _)) v.toIsHausdorff (fun q τ b u => ?_) ⟨r, l⟩⟩
  replace u : τ.1 ^ q = τ := congrArg Subtype.val u
  have := idempotent_injectivity_mod_p b (by rw [pow_right_comm, u]) u y z ((map_pow y _ _).trans (FiniteField.pow_card _))
  rw [e, pow_succ, mul_left_eq_self₀] at this
  show x' τ.1 = x τ.1
  rcases this with w | w
  · obtain ⟨m, w⟩ := h (rootsOfUnity.mkOfPowEq _ w)
    rw [← show ω.1.1 ^ m = τ.1 from congrArg (·.1.1) w, map_pow, map_pow, a]
  · rw [w, map_zero, map_zero]

end almost_complex_lattice_automorphic.integral_extension_automorphism.R
