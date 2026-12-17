import Proofs.frobenius_valuation_filtration
import Proofs.valuation_integral_membership
import Proofs.valuation_radical_ideal
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.cell_lifting_data.T
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {A Δ : Subgroup T.G} {x y : T.X} {I : separating_model_data m} {τ : root_system_parameters T} {f : T.R}
  {η : T.G} {t : ℂˣ}
theorem ev_maps_into_valuation (h : m.triplet_structure V x) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev x : T.R →+* ℂ) V (m.ev_preserves_valuation_on_integral_closure h.1) (m.mem_B_iff_mem_Galois_and_integral.1 a).2
theorem exists_commute (h : m.triplet_structure V x) : ∃ P : Ideal (m.A V ⊤), P.IsPrime ∧ m.closure_transfer_across_spans V ⊤ ≤ P ∧ ∀ a, a ∈ P ↔ V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨P, a, b⟩ := sequence_term ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.ev_preserves_valuation_on_integral_closure h.1 a a.2
  refine ⟨P, a, Ideal.span_le.2 fun a ⟨c, u, e⟩ => (b a).2 ?_, b⟩
  change V.valuation (T.ev x a.1) < 1
  rw [e, AlgHom.commutes]
  exact u
theorem homogeneous_in_weights (h : m.triplet_structure V x) (v : V.valuation t.1 = 1) : m.triplet_structure V (t • x) := ⟨fun i => by
  rw [show T.ev (t • x) (m.z i) = _ from m.integer_matrix_one i t x]
  exact mul_mem (pow_mem ((V.valuation_le_one_iff _).1 v.le) _) (h.1 i), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.degree_valuation_property c t x)).trans (by
    rw [map_mul, map_pow, v, one_pow, one_mul]; exact k.2)⟩⟩
theorem jet_universe_contains_special_set (K : peirce_condition m V Δ) (h : m.triplet_structure V x) (u : η ∈ Δ) (v : V.valuation t.1 = 1) : m.triplet_structure V (t • η • x) := homogeneous_in_weights (((K η u).1.2 x).2 h) v
theorem rho_action_preserves_property (h : divisibility_at_point V Δ x f) (u : η ∈ Δ) : divisibility_at_point V Δ x (T.ρ η f) := fun g k t v => by
  rw [rho_ev_commute, T.mapped_G_satisfies_condition, ← mul_smul η⁻¹]; exact h _ (mul_mem (inv_mem u) k) t v
theorem in_A_V_top (G : hypothesis_structure_nonzero_weights m V p) (c : m.κ →₀ ℕ) (I : separating_model_data m) : h_lift_zmod m c I ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, h⟩ =>
  mul_mem (m.aeval_monomial_in_V V c) (mul_mem (m.z_in_A_V_K V _) (m.integral_closure_K_le_top (h.2.gen.1 I)))
theorem algebra_map_preserves {σ : Type} (τ : T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries σ ℂ) (h : ∀ i, lifting_data_pade_approximation_main V (τ (m.z i))) (a : f ∈ m.A V ⊤) : lifting_data_pade_approximation_main V (τ f) :=
  (mem_coeffs_in_subring_iff (S := V.toSubring)).1 (m.infl_bound_via_A (S := (recurrence_seq σ V.toSubring).comap (τ : T.R →+* MvPowerSeries σ ℂ))
    (fun c k => show τ _ ∈ recurrence_seq σ _ from τ.commutes c ▸ constant_in_coeffs_in_subring k) (fun i => show τ _ ∈ recurrence_seq σ _ from mem_coeffs_in_subring_iff.2 (h i)) a)
theorem proportional_entries_from (h : m.rational_point_def algebraic_closure_Q_in_C x) (f : T.R) : T.ev x f ∈ algebraic_closure_Q_in_C := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ algebraic_closure_Q_in_C := m.infl_bound_via_A (S := algebraic_closure_Q_in_C.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show T.ev x _ ∈ algebraic_closure_Q_in_C from (T.ev x).commutes c ▸ c.2) h
  have : IsIntegral algebraic_closure_Q_in_C (T.ev x f) := (m.all_elements_integral f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict algebraic_closure_Q_in_C fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ this)

theorem map_submodule_by_linear (block_extract_lower_right : rank_preserving_integrality) (G : hypothesis_structure_nonzero_weights m V p) (k : bounded_spectrum_degree m V x I τ) (σ : root_system_parameters T) (c0 : ∀ f, constantCoeff (σ f) = T.ev x f)
    (i : ∀ b, lifting_data_pade_approximation_main V (σ (m.z (I b)))) (f : T.R) : (lifting_data_pade_approximation_main V (τ f) → lifting_data_pade_approximation_main V (σ f)) ∧
      ((∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → ∀ b, V.valuation (coeff (.single b 1) (σ f)) < 1) := by
  obtain ⟨c, hc, u⟩ := k.2.1
  have z : ∀ b, constantCoeff (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) = 0 := fun b => by rw [map_sub, c0, constantCoeff_C, sub_self]
  have i' : ∀ b, lifting_data_pade_approximation_main V (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) := fun b =>
    (mem_coeffs_in_subring_iff (S := V.toSubring)).1 (sub_mem (mem_coeffs_in_subring_iff.2 (i b)) (constant_in_coeffs_in_subring (k.1.1 _)))
  rw [block_extract_lower_right T m V p G c hc x I τ (fun e => by simp [e] at u) k.2.2 _ σ c0 f]
  refine ⟨subst_coeff_in_subring V.toSubring z i', fun h b => ?_⟩
  rw [single_variable_coefficient_subst z]
  exact V.valuation.map_sum_lt one_ne_zero fun a _ => valuation_mul_lt_one_polynomial_eval_valuation_reduction V (h a) (i' a _)
theorem eval2_U_j_scaling (c0 : ∀ f, constantCoeff (τ f) = T.ev (t • x) f) : ∃ σ : root_system_parameters T, (∀ f, constantCoeff (σ f) = T.ev x f) ∧
    ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → σ f = τ f * C (t⁻¹.1 ^ j) := by
  refine ⟨(Polynomial.eval₂AlgHom τ (C t⁻¹.1) fun _ => .all _ _).comp T.indicator_nnreal_module_map_teichmuller, fun f => ?_, fun j f h => ?_⟩
  · refine (Polynomial.hom_eval₂ (T.indicator_nnreal_module_map_teichmuller f) (τ : T.R →+* analytic_path_structure T ℂ) constantCoeff _).trans ?_
    rw [show constantCoeff.comp (τ : T.R →+* analytic_path_structure T ℂ) = (T.ev (t • x) : T.R →+* ℂ) from RingHom.ext c0, constantCoeff_C, graded_map_eval_spec, inv_smul_smul]
  · change (T.indicator_nnreal_module_map_teichmuller f).eval₂ (τ : T.R →+* analytic_path_structure T ℂ) _ = _
    rw [graded_map_of_graded_component h, Polynomial.eval₂_monomial, map_pow]; rfl
theorem transpose_2 (G : hypothesis_structure_nonzero_weights m V p) (a : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (hA : ψ f ∈ O)
    (hs : ∀ a ∈ m.closure_transfer_across_spans V ⊤, O.valuation (ψ a.1) < 1) (h : ∀ b : m.A V ⊤, (∀ (L : Type) [Field L] (ψ : T.R →+* L) (O : ValuationSubring L),
      (∀ g ∈ m.Γ, O.valuation (ψ (T.ρ g f)) < 1) → O.valuation (ψ b.1) < 1) → b ∈ m.closure_transfer_across_spans V ⊤) : O.valuation (ψ f) < 1 := by
  obtain ⟨_, _, _, _, -, G⟩ := G
  obtain ⟨w, u⟩ := G.exists_valuation
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (Polynomial.X - Polynomial.C f)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at e k
  refine integral_element_valuation_lt_one ψ O (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C ((T.ρ (g i) : T.R →+* T.R) f)) ?_ hA
    fun n l => hs ⟨_, G.lift_zero_mem u (k n) (prod_X_sub_C_coeff_in_subring (w.toSubring.comap T.ι) (fun i => u.int (m.galois_action_preserves_integrality (g i).2 (m.mem_B_iff_mem_Galois_and_integral.1 a).2)) n)⟩
      (h _ fun L _ ψ O s => valuation_prod_X_sub_C_coeff_lt_one ψ O (fun i => s _ (g i).2) (by simpa using l))
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e]; simp)]

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.galois_descent_valuation
