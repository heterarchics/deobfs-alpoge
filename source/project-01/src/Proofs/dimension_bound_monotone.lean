import Proofs.equiv_polynomial_axioms
import Proofs.bounded_height_existence_3
import Proofs.homogeneous_coeff_bound
import Proofs.valuation_integral_lift

set_option autoImplicit false
namespace ideal_saturation_main_theorems.E
open MvPolynomial NumberField derivation_frame_existence derivation_frame_existence.primcodable_structure

theorem dim_bound_3.dim {N n d a b : ℕ} {K : Type} [Field K] {I : Ideal (MvPolynomial (Fin N) K)} (h : entropy_axioms_full n d a b I) : n + 1 ≤ N := by
  obtain ⟨P, pp, hP, lin⟩ := h.integral K (RingHom.id K)
  obtain ⟨e, γ, -, c⟩ := h.canonical
  let ψ : MvPolynomial (Fin N) K →+* P.ResidueField := algebraMap _ _
  have ker : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => Ideal.algebraMap_residueField_eq_zero
  obtain ⟨w, -, li, -⟩ := c P.ResidueField (ψ.comp C) (fun i => ψ (X i))
    (fun z => pp.ne_top ((Ideal.eq_top_iff_one _).2 ((hP 1).2 fun l => (X_ne_zero l (lin _ ((ker _).1 (congrFun z l)) (isHomogeneous_X K l))).elim))) fun f m => by
      have := Ideal.mem_map_of_mem (map (RingHom.id K)) m
      rw [map_id] at this
      rw [← map_mvPolynomial_eq_eval₂]
      exact (ker f).2 ((hP f).2 fun l => ⟨0, by rwa [pow_zero, one_mul]⟩)
  simpa using li.fintype_card_le_finrank

theorem monotone_ok_implies : auxiliary_data_spectral_sl2_analytic → environment_bundle → e_finite_set_lattice_reduction → ∀ ok, (∀ b r, Monotone (ok b r)) → e_parameterized_lattice_reduction ok → e_ideal_height_bound ok := by
  intro o option_elim_commutes_with_ring_hom ⟨cg, prime_ideal_axiom_properties_hold, h₁⟩ ok equiv_fin_to_finsupp ⟨cm, km, h₂⟩
  have B := o.todiophantine_full_statement_extends_hypotheses
  have gl_integral_lift := o.h_invariance_props
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((option_elim_commutes_with_ring_hom.closure_under_arithmetic_2 f g).2 h h').1
  obtain ⟨τ, computable_tau, hτ⟩ : ∃ τ : ℕ → ℕ, Computable τ ∧ ∀ σ, τ σ = (σ + 1) ^ σ + (σ + σ) :=
    ⟨_, ad ((option_elim_commutes_with_ring_hom.closure_under_arithmetic_2 _ _).2 Computable.succ Computable.id).2.2.1 (ad Computable.id Computable.id), fun _ => rfl⟩
  refine ⟨fun σ => cm (τ σ) + cm (τ σ) + (cg (τ σ) + cg (τ σ)) + 4, ad (ad (ad (km.comp computable_tau) (km.comp computable_tau)) (ad (prime_ideal_axiom_properties_hold.comp computable_tau) (prime_ideal_axiom_properties_hold.comp computable_tau))) (.const 4),
    fun σ N n d a b K _ _ S I hσ a0 k h ln subring_of_pairs => ?_⟩
  obtain ⟨P0, D1, r_log_bound⟩ := galois_stability_and_bound_framework.hermitian_norm S
  have h_zero_smul := add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.2 P0))) (Real.log_nonneg D1)
  rw [derivation_frame_existence.computable_ideal_enumeration.computable_cond, ← r_log_bound]
  rcases o.ideal_saturation N n d a b K I a0 h ln with z | ⟨s, hs, F, g_at_base, rfl⟩
  · refine ⟨1, {g | g ∈ I ∧ g.IsHomogeneous d}, by rw [(B.move N K I 1).1]; exact h.cut, fun f hf => ⟨hf.2, fun α => ?_⟩⟩
    obtain rfl : f = 0 := z.le hf.1
    exact Height.logHeight₁_zero.trans_le (mul_nonneg (by positivity) h_zero_smul)
  have s1 : _ ≤ (σ + 1) ^ σ := (unified_hypotheses_bundle.nat_exp_growth_bound N d).trans ((Nat.pow_le_pow_left (show d + 1 ≤ σ + 1 by omega) N).trans (Nat.pow_le_pow_right σ.succ_pos (show N ≤ σ by omega)))
  have s2 := dim_bound_3.dim h
  have main_theorem_chain_2_main_implication_chains := hτ σ
  have le : s + N + n + d + a + b ≤ τ σ := by omega
  obtain ⟨u, g, t, t0, ht, fl⟩ := h₁ _ s N n d a b K F le a0 g_at_base S h subring_of_pairs
  obtain ⟨g1, e1⟩ := ((gl_integral_lift s N n d a b K F).1 g_at_base).1 g
  obtain ⟨g2, e2⟩ := ((gl_integral_lift s N n d a b K _).1 g1).2.1 u
  obtain ⟨g', hg⟩ := h₂ _ s N n d a b K _ le a0 g2 (equiv_fin_to_finsupp _ _ (show σ ≤ τ σ by omega) k) _ (mul_pos t0 P0) fl
  obtain ⟨eta2_over_eta3_cubed, phi_preserves_sum_condition⟩ := ((gl_integral_lift s N n d a b K _).1 g2).1 g'
  rw [e2, e1, (B.move N K _ g).2.2.1] at phi_preserves_sum_condition
  obtain ⟨e, -, he⟩ := (B.logHeight_sum_bound s N d).1
  refine ⟨g * g', Set.range (logHeight_sum_bound d (matrix_substitution_polynomial g'.val (C (u : K) * matrix_substitution_polynomial g.val F))), fun f => by rw [← phi_preserves_sum_condition]; exact Iff.rfl, ?_⟩
  rintro _ ⟨β, rfl⟩
  refine ⟨eta2_over_eta3_cubed.nice.1.1 β, fun α => ?_⟩
  have r1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨H, H1, nb, H2⟩ := computable_height_bound_2.le_of_le_default option_elim_commutes_with_ring_hom.computable_height_bound_3 (cm (τ σ)) r1 D1 t0 one_pos P0 ht (Nat.cast_one.trans_le (D1.trans (option_elim_commutes_with_ring_hom.computable_height_bound_3 _ 0 _ 0 0 _ 0 r1 D1).1))
  rw [mul_one] at nb
  have := ((o.height_bound_14 K _).2.1 _ H1 ⟨(hg (e β α)).1, fun ι => ((hg (e β α)).2 ι).trans nb⟩).trans H2
  rwa [← he] at this
end ideal_saturation_main_theorems.E
