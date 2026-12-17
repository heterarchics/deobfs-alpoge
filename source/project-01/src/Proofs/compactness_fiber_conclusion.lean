import Proofs.diophantine_implication_chains
import Proofs.lifted_eval_transfer
import Proofs.finite_ideal_witness

set_option autoImplicit false
open MvPolynomial ideal_saturation_main_theorems.D.least_value_vanishing

namespace ideal_saturation_main_theorems.D

theorem theorem_implies_conclusion : base_hypotheses_bundle → approximation_with_finite_fiber → compactness_like_property_main_implication_chain_4 := by
  classical
  intro _ valuation_scalar_bound_2 μ ι K _ _ _ s a ψ Γ T ac fg Y homogeneous_prime_annihilator R h
  obtain ⟨U, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := derivation_frame_existence.finite_witness_polynomial_ideals.exp_linear_map (Φ := fun P u => ∃ c : Finset Y, ∀ S, invariant_set_with_valuation_point a ψ Γ T S → (∀ y ∈ S, homogeneous_prime_annihilator y) → (∀ y ∈ S, ∀ Q ∈ P, aeval y Q = 0) →
    ∀ y ∈ S, aeval y u ≠ 0 → ∃ z ∈ c, R y z) fun E _ _ x t => by
      rcases h E x t with ⟨u, u0, k⟩ | ⟨p, τ, torus_section, k⟩
      · exact ⟨u, u0, ∅, fun S _ pr sl y m n => (k y (sl y m) n (pr y m)).elim⟩
      obtain ⟨u₁, u₀, w, a0, a1, proper_subgroup_existence⟩ := valuation_scalar_bound_2 μ ι K s a ψ Γ T ac fg E p x τ t torus_section
      obtain ⟨u, u0, k⟩ := k u₀ w a1
      choose c hc using k
      refine ⟨u * (u₁ * u₀), by rw [map_mul]; exact mul_ne_zero u0 a0, proper_subgroup_existence.toFinset.biUnion c, fun S o pr sl y m n => ?_⟩
      rw [map_mul, mul_ne_zero_iff] at n
      obtain ⟨z, b, r⟩ := hc (fun i => aeval y (w i) / aeval y u₀) y (sl y m)
        (by rw [map_mul] at n ⊢; exact mul_ne_zero n.1 (right_ne_zero_of_mul n.2)) (pr y m) fun _ => rfl
      exact ⟨z, Finset.mem_biUnion.2 ⟨_, proper_subgroup_existence.mem_toFinset.2 ⟨S, o, sl, y, m, n.2, fun _ => rfl⟩, b⟩, r⟩
  choose! c hc using s2
  refine ⟨s1.toFinset.biUnion c, fun S o pr => ?_⟩
  obtain ⟨y, m, -⟩ := o.2 ⊤ fun t _ => ValuationSubring.mem_top t
  obtain ⟨L, _, k, integrable_fderiv_smul⟩ : ∃ (L : Type) (_ : Field L) (k : MvPolynomial μ K →+* L), Function.Injective k :=
    ⟨FractionRing (MvPolynomial μ K), inferInstance, algebraMap _ _, IsFractionRing.injective _ _⟩
  have := ((k.comp C).charZero_iff (k.comp C).injective).1 inferInstance
  have e : ∀ Q : MvPolynomial ι ℚ, aeval (fun i => k (G a y (X i))) Q = k (G a y Q) := fun Q => DFunLike.congr_fun
    (ringHom_ext' (f := (aeval fun i => k (G a y (X i)) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom) (g := k.comp (G a y)) (RingHom.ext_rat _ _)
      fun i => aeval_X (R := ℚ) (fun i => k (G a y (X i))) i) Q
  obtain ⟨q, split_matrix_action, field_extension_valuation_closure, existence_of_t_and_pi⟩ := main_theorem_chain_2_main_implication_chains L fun i => k (G a y (X i))
  simp only [e, ne_eq, map_eq_zero_iff k integrable_fderiv_smul] at field_extension_valuation_closure existence_of_t_and_pi
  obtain ⟨γ, g, n⟩ := not_forall₂.1 (mt (generic_fiber ac.dense) existence_of_t_and_pi)
  obtain ⟨z, b, r⟩ := hc q split_matrix_action S o pr (fun y' m' Q u => ((o.1 y m).2 y' m').elim fun δ d =>
    (congrArg (aeval · Q) d).trans ((ev a y δ Q).symm.trans ((congrArg _ (field_extension_valuation_closure Q u)).trans (map_zero _)))) _ ((o.1 y m).1 γ g) ((ev a y _ _).symm.trans_ne n)
  exact ⟨_, (o.1 y m).1 γ g, z, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 split_matrix_action, b⟩, r⟩

end ideal_saturation_main_theorems.D
