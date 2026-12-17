import Proofs.derivation_compatible_ring_homomorphism
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
import Proofs.adic_completeness
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound renaming_disjoint_prop structure_main_conditions local_data_structure_local_embedding_approximation_2)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L N k : ℕ} {a a' : partition_data e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (sq_matrix D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : sq_matrix e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : sq_matrix e.s.N S)
variable {ι ι' c x x' Γ}
open MvPowerSeries in
theorem trivial_implication_from_global_hypotheses_valuation_transfer_conjugation (leaf_2 : loc_global_hypotheses) : step2_polynomial_vanishing_property := fun D 𝒞 g _ => (adic_completeness_from_prime_bound g.hH.1).compose_bounded_search_witness fun c h => ⟨h.1, by
  rintro p _ e rfl l M countable_mv_polynomial a m a' m' N κ
  have := (e.full_system_cond.phi _ a m).1
  have := a.exists_compl_x
  have := affine_set a.list_to_fin_function
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.full_system_cond.tg M countable_mv_polynomial a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := poly_eval_comp ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.list_to_fin_function.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := exists_factor_gamma (k := k) t
  obtain ⟨z, -, integer_matrix_one, total_scale, rfl⟩ := (T.special_mu_set _ _ c').2 ⟨α, (zmod_char_group_homomorphism (height_module_rank_nonneg countable_mv_polynomial) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : triple_nesting_nilpotent (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp integer_matrix_one.symm, congrArg e.w.V.subtype.comp total_scale.symm, c2.symm, (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact is_unit_mod_p_adic o' t1 t⟩
  have v := @adic_complete_add_hom_zero e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, triple_nesting_nilpotent (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := approximate_function T ((h.2 p _ hasDerivAt_product_scaled l (modulus_exponent_shifted.power_bounds e.toapprox_condition_A)).2 _ _ a.exists_compl_x (Ideal.mem_span_singleton_self _)) m m'
      (p_adic_quotient_completion.pad_prefix (leaf_2.2 p e.toLoc).2.1) f fl (derivation_to_semi_linear_map (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((derivation_ext_snd s _ (derivation_to_semi_linear_map (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩
end almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
