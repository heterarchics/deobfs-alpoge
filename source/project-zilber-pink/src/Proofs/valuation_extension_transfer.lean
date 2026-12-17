import Proofs.frobenius_valuation_filtration
import Proofs.valuation_galois
import Proofs.graded_algebra_evaluation
import Proofs.special_element_closure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.is_vanishing_on_set
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius

theorem to_witness (h : almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) : valuation_frobenius_approximation.measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation := fun T m V p g A l => h T m V p g A ⟨l.1, l.2.1, l.2.2⟩
theorem transfer_prop_a (h : almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.equivalence_under_conjugation_subgroup_valuation_equivalence) : valuation_frobenius_approximation.measurable_bounded_measurable_bounded_integrability.equivalence_under_conjugation_subgroup_valuation_equivalence := h
theorem transfer_prop_b (h : almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.universal_equivalence_and_implication_subgroup_valuation_equivalence) : valuation_frobenius_approximation.measurable_bounded_measurable_bounded_integrability.universal_equivalence_and_implication_subgroup_valuation_equivalence := h
theorem transfer_prop_c (h : almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.prime_valuation_condition_subgroup_valuation_equivalence) : valuation_frobenius_approximation.measurable_bounded_measurable_bounded_integrability.prime_valuation_condition_subgroup_valuation_equivalence := h
theorem implies_prop_c_from (h : uniform_good_prime_statement) : almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.prime_valuation_condition_subgroup_valuation_equivalence := fun T m c => by
  obtain ⟨K, π, s, d, H⟩ : ∃ K₀ π s, m.filtration_submodule_set K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
    m.filtration_submodule_set K ∧ holds_for_all_large_primes_def fun p V => m.good_function_structure_probabilistic_independence_bounds V K π s p := by first | exact h T m c | exact h T m
  obtain ⟨-, N, triangular_action_conditions, a⟩ := H K le_rfl d.1
  exact ⟨N, triangular_action_conditions, fun p hp nd V lt => ⟨hp, K, π, s, d, a p hp nd V lt⟩⟩
theorem trivial_consequence_F (c : F.main_rank_bound) : almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.trivial_stabilizer_condition := fun _ _ h _ hy e => almost_complex_lattice_automorphic.galois_descent_framework.special_element_closure_congruence.of_card_le_r c h hy e
variable {T T' : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {m' : T'.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ}
theorem count_decomposition_bound {n : ℕ} (h : n = T.n) (I : Fin (n + 1) → m.κ) (τ : T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries (Fin (n + 1)) ℂ) {x : T.X} (pt : m.triplet_structure V x)
    (c : ∃ c ∈ m.χ, V.valuation (T.ev x (m.monomial_two_var c * (m.z (I 0) * m.J fun b => I (b.cast (congrArg (· + 1) h.symm))))) = 1)
    (t : ∀ f, constantCoeff (τ f) = T.ev x f) (t' : ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b) {f : T.R}
    (H : ∀ y I τ, bounded_spectrum_degree m V y I τ → lifting_data_pade_approximation_main V (τ f)) : lifting_data_pade_approximation_main V (τ f) := by
  subst h; exact H x I τ ⟨pt, c, t, t'⟩
variable (e : Ext m m')
theorem monomial_two_var (c : m'.κ →₀ ℕ) : m'.monomial_two_var c = e.r (m.monomial_two_var (c.mapDomain e.κ)) := by
  rw [main_structure_graded_algebra_evaluation_complex.monomial_two_var, main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod_mapDomain_index_inj e.κ.injective, map_finsuppProd]
  simp only [map_pow, e.product_height.1]
theorem conjugate_sandwich_eq_id (c : m.κ →₀ ℕ) : (c.mapDomain e.κ.symm).mapDomain e.κ = c := by
  rw [← Finsupp.mapDomain_comp, e.κ.self_comp_symm, Finsupp.mapDomain_id]
theorem scaled_y0 (y : T'.X) : m'.triplet_structure V y ↔ m.triplet_structure V (e.x y) := by
  simp only [main_structure_graded_algebra_evaluation_complex.triplet_structure, monomial_two_var e, e.product_height.1, (e.act y).2.2, e.product_height.2.2.1]
  exact and_congr (e.κ.forall_congr_right (q := fun i => T.ev (e.x y) (m.z i) ∈ V))
    ⟨fun ⟨c, h⟩ => ⟨_, h⟩, fun ⟨c, h⟩ => ⟨c.mapDomain e.κ.symm, by rwa [conjugate_sandwich_eq_id]⟩⟩
theorem up {f : T.R} (h : f ∈ m.A V ⊤) : e.r f ∈ m'.A V ⊤ :=
  m.infl_bound_via_A (S := (m'.A V ⊤).comap e.r.toRingHom) (fun c h => by
    show e.r _ ∈ m'.A V ⊤; rw [AlgHom.commutes]; exact m'.coeq_mem_span h) (fun i => by
    show e.r _ ∈ m'.A V ⊤; rw [← e.κ.apply_symm_apply i, ← e.product_height.1]; exact m'.z_in_A_V_K V _) h
theorem teichmuller_downward {f : T'.R} (h : f ∈ m'.A V ⊤) : ∃ a ∈ m.A V ⊤, e.r a = f :=
  m'.infl_bound_via_A (S := (m.A V ⊤).map e.r.toRingHom) (fun c h => ⟨_, m.coeq_mem_span h, e.r.commutes c⟩)
    (fun i => ⟨_, m.z_in_A_V_K V _, (e.product_height.1 i).symm⟩) h
def integral_closure_ring_hom (V : ValuationSubring ℂ) : m.A V ⊤ →+* m'.A V ⊤ := (e.r.toRingHom.comp (Subring.subtype _)).codRestrict _ fun a => up e a.2
theorem t_pow_r_eq (η : T'.G) (f : T.R) : T'.ρ η (e.r f) = e.r (T.ρ (e.g η) f) := ev_eq_implies_f_eq_f fun y => by
  rw [rho_ev_commute, (e.act _).2.2, (e.act _).2.2, rho_ev_commute, (e.act y).2.1, map_inv]
theorem bot_2 {T : structure_equiv_lift} (f : T.R) : f ∈ T.span_implies ⊥ := fun g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
theorem valuation_comap_le {η : T'.G} (h : m.matroid_isomorphism V m (e.g η)) {f : T'.R} (i : f ∈ m'.B V ⊥) : T'.ρ η f ∈ m'.B V ⊥ :=
  m'.mem_B_iff_mem_Galois_and_integral.2 ⟨bot_2 _, m'.integral_maps_forward (T'.ρ η : T'.R →+* T'.R) (fun a ha => by
    obtain ⟨a, b, rfl⟩ := teichmuller_downward e ha
    show IsIntegral _ (T'.ρ η _)
    rw [t_pow_r_eq]
    exact (m.mem_B_iff_mem_Galois_and_integral.1 ((h.1 a).2 (m.integral_closure_top_le_B bot_le b))).2.map_of_comp_eq (integral_closure_ring_hom e V) e.r.toRingHom rfl) (m'.mem_B_iff_mem_Galois_and_integral.1 i).2⟩
theorem extension_transfer_final_result : ext_transfer_statement := fun T T' m m' e V _ _ _ => by
  refine ⟨scaled_y0 e, fun h i => ?_, fun Δ => ⟨fun k η hη => ⟨⟨fun f => ⟨fun i => ?_, valuation_comap_le e (k _ hη).1⟩, fun y => ?_⟩,
    fun y I τ c i => ?_⟩, fun y d a v => ?_⟩⟩
  · obtain ⟨N, a, s⟩ := h (e.κ i)
    refine ⟨N, fun c => integral_closure_ring_hom e V (a (c.mapDomain e.κ)), ?_⟩
    rw [e.product_height.1, ← map_pow, s, map_sum]
    refine (Finset.sum_nbij' (·.mapDomain e.κ) (·.mapDomain e.κ.symm) (fun c h => (e.product_height.2.2.1 c).1 h)
      (fun c h => (e.product_height.2.2.1 _).2 (by rwa [conjugate_sandwich_eq_id])) (fun c _ => ?_) (fun c _ => conjugate_sandwich_eq_id e c) fun c _ => ?_).symm
    · rw [← Finsupp.mapDomain_comp, e.κ.symm_comp_self, Finsupp.mapDomain_id]
    · rw [map_mul, ← monomial_two_var]; rfl
  · have := valuation_comap_le e (k _ ((Δ.comap e.g.toMonoidHom).inv_mem hη)).1 i
    rwa [← rho_mul_graded_algebra_evaluation_complex, inv_mul_cancel, map_one] at this
  · rw [scaled_y0 e, scaled_y0 e, (e.act y).2.1]; exact (k _ hη).1.2 _
  · rw [e.product_height.1, t_pow_r_eq]
    obtain ⟨p, ⟨b, hb, v⟩, t, t'⟩ := c
    refine count_decomposition_bound e.n (fun b => e.κ (I b)) (τ.comp e.r) ((scaled_y0 e y).1 p) ⟨_, (e.product_height.2.2.1 b).1 hb, ?_⟩
      (fun f => (t _).trans ((e.act y).2.2 f)) (fun b => ?_) fun y I τ c => (k _ hη).2 y I τ c _
    · rwa [h_lift_zmod, monomial_two_var e, e.product_height.1, e.product_height.2.2.2, ← map_mul, ← map_mul, (e.act y).2.2] at v
    · rw [← (e.act y).2.2, AlgHom.comp_apply, ← e.product_height.1, t']
  · obtain ⟨_, ha⟩ := a
    obtain ⟨a, b, rfl⟩ := teichmuller_downward e ha
    have le : m.closure_transfer_across_spans V ⊤ ≤ (m'.closure_transfer_across_spans V ⊤).comap (integral_closure_ring_hom e V) := Ideal.span_le.2 (by
      rintro c ⟨q, h, h'⟩; exact Ideal.subset_span ⟨q, h, (congrArg e.r h').trans (e.r.commutes q)⟩)
    refine le (d ⟨a, b⟩ fun η hη t ht => ?_)
    have := v (e.g.symm η) (show e.g _ ∈ Δ by rwa [MulEquiv.apply_symm_apply]) t ht
    rwa [(e.act _).2.2, (e.act _).1, (e.act _).2.1, MulEquiv.apply_symm_apply] at this

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.is_vanishing_on_set
