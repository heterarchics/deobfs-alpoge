import Proofs.valuation_ring_homomorphism
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.cell_lifting_data.T
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

theorem conclusion_3 (cn : jacobian_criterion_2) (block_extract_lower_right : rank_preserving_integrality) (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (eg : finite_set_extension_valuation_frobenius_approximation) : auxiliary_conditions_statement := by
  classical
  intro T m V p G
  obtain ⟨hp, K₀, π, s, relation_monotone_zero_level, h_mu_property⟩ := id G
  obtain ⟨w, u⟩ := h_mu_property.exists_valuation
  have h1 : ∀ f ∈ m.B V ⊥, nilpotent_triple_condition m V f → ∀ y, m.triplet_structure V y → V.valuation (T.ev y f) < 1 := fun f a n y h => by
    obtain ⟨P, -, l, e⟩ := exists_commute h
    exact transpose_2 G a (T.ev y : T.R →+* ℂ) V (ev_maps_into_valuation h a) (fun b k => (e b).1 (l k)) fun b k => (u b).2.1 (k _ T.ι w fun g o =>
      ext_iota_commutes (T.ρ g).toRingEquiv f ▸ (valuation_lt_one_iff_comap_valuation_lt_one w _ _).1 (n _ (u.preimage_2 o)))
  refine ⟨h1, fun Δ x K le h d => ?_⟩
  have h2 : ∀ f ∈ m.B V ⊥, divisibility_at_point V Δ x f → nilpotent_triple_condition m V f := fun f a v w u =>
    transpose_2 G a T.ι w (u.int (m.mem_B_iff_mem_Galois_and_integral.1 a).2) (fun b => (u b).2.2) fun b k => d b fun η o t r =>
      k _ (T.ev (t • η • x) : T.R →+* ℂ) V fun g o' => rho_action_preserves_property v (le o') η o t r
  refine ⟨h2, fun cp r Δ' fintype_index f a f' a' pair_relation_preserves_integrality v => ?_⟩
  obtain ⟨I, τ, k⟩ := (nat_log_eval T m V p G x).1 h
  have h3 : ∀ f ∈ m.B V ⊥, (∀ y I τ, bounded_spectrum_degree m V y I τ → m.rational_point_def algebraic_closure_Q_in_C y → lifting_data_pade_approximation_main V (τ f)) → ∀ η ∈ Δ, w.valuation (T.ι (T.ρ η f)) < 1 →
      nilpotent_triple_condition m V f := fun f a pair_relation_preserves_integrality η o s => by
    have b := ((K η o).1.1 f).2 a
    obtain ⟨A, l, e, fx⟩ := eg T m V p G x I τ k r {T.ρ η f} (fun _ z γ q => by
      rw [Finset.mem_singleton.1 z]
      have o' := mul_mem (le q) o
      obtain ⟨I', τ', k'⟩ := (nat_log_eval T m V p G _).1 (((K _ (inv_mem o')).1.2 x).2 h)
      rw [← rho_mul_graded_algebra_evaluation_complex]
      exact (map_submodule_by_linear block_extract_lower_right G k' (τ.comp (T.ρ (γ * η) : T.R →ₐ[algebraic_closure_Q_in_C] T.R)) (fun f => (k.2.2.1 _).trans (rho_ev_commute ..))
        (fun b => (K _ o').2 x I τ k _) f).1 (pair_relation_preserves_integrality _ _ _ k' fun i => rho_ev_commute (γ * η) x _ ▸ proportional_entries_from r _))
    refine h2 f a fun g o' t r => ?_
    rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action η]
    exact h1 _ b (fun w' u' => cn T m V K₀ π _ p hp relation_monotone_zero_level h_mu_property cp A l.1 l.2.1 e w w' u u' _
      (m.mem_B_iff_mem_Galois_and_integral.2 ⟨fx _ (Finset.mem_singleton_self _), (m.mem_B_iff_mem_Galois_and_integral.1 b).2⟩) s) _ (((K η o).1.2 _).2 (jet_universe_contains_special_set K h o' r))
  have := Subgroup.fintypeOfIndexNeZero fintype_index
  have b := fun q : Δ ⧸ Δ'.subgroupOf Δ => ((K _ q.out.2).1.1 _).2 (mul_mem a a')
  have := h2 _ (prod_mem fun q (_ : q ∈ Finset.univ) => b q) (fun η o t r => by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (QuotientGroup.mk ⟨η, o⟩))]
    refine valuation_mul_lt_one_polynomial_eval_valuation_reduction V ?_ (prod_mem fun q _ => ev_maps_into_valuation (jet_universe_contains_special_set K h o r) (b q))
    rw [rho_ev_commute, T.mapped_G_satisfies_condition, ← mul_smul _ η]
    exact v _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Δ'.subgroupOf Δ) ⟨η, o⟩))))
      t r) w u
  rw [map_prod] at this
  obtain ⟨q, e⟩ := integral_prod_2 w this
  rw [map_mul, map_mul T.ι] at e
  exact (valuation_mul_lt_one_or_galois_descent_valuation w e).imp (h3 f a (fun y I τ k r => (pair_relation_preserves_integrality y I τ k r).1) _ q.out.2) (h3 f' a' (fun y I τ k r => (pair_relation_preserves_integrality y I τ k r).2) _ q.out.2)

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation
