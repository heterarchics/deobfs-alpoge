import Proofs.integral_power_series
import Proofs.valuation_coefficient_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data IsLocalRing Matrix
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N N' : ℕ} (e : Ω ≃+* Ω)
theorem valuation_ring_monotone_in_bound (h : filtered_ring_structure_witt_verschiebung_filtration K L N) (l : N ≤ N') : filtered_ring_structure_witt_verschiebung_filtration K L N' := ⟨h.1, h.2.elim fun b hb => ⟨fun i => if h : i.1 < N then b ⟨i, h⟩ else 0,
  fun y a => Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castLE l, by simp⟩) (hb y a)⟩⟩
theorem map_domain_degree_preserved (h : filtered_ring_structure_witt_verschiebung_filtration K L N) : filtered_ring_structure_witt_verschiebung_filtration (K.map e.toRingHom) (L.map e.toRingHom) N := by
  obtain ⟨l, b, hb⟩ := h
  refine ⟨Set.image_mono l, e ∘ b, ?_⟩
  rintro _ ⟨y, a, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hb y a)
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨e (c i), c i, (c i).2, rfl⟩,
    (Finset.sum_congr rfl fun i _ => (map_mul e _ _).symm).trans (map_sum e _ _).symm⟩
theorem span_p_comap_le (a b : Ω) : (w.comap e.toRingHom).valuation a ≤ (w.comap e.toRingHom).valuation b ↔ w.valuation (e a) ≤ w.valuation (e b) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨c, h⟩ => ⟨⟨e c, c.2⟩, by rw [← h, map_mul]⟩, fun ⟨c, h⟩ => ⟨⟨e.symm c, by simp⟩, e.injective (by simpa using h)⟩⟩
theorem approximation_preserved_under_ring_equiv {p : ℕ} {π : Ω} {ι : Type} {t : ι → Ω} (h : p_condition K L (w.comap e.toRingHom) p π t) :
    p_condition (K.map e.toRingHom) (L.map e.toRingHom) w p (e π) (e ∘ t) := by
  obtain ⟨a, b, i, c⟩ := h
  refine ⟨?_, ?_, i, ?_⟩ <;> rintro _ ⟨y, k, rfl⟩
  · exact fun l => (span_p_comap_le e _ _).1 (a y k ((cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one w _ y).2 l))
  · exact fun l => (b y k l).elim fun x q => ⟨_, ⟨x, q.1, rfl⟩, by simpa using (cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one w _ _).1 q.2⟩
  · exact not_lt.1 fun l => (c y k).not_gt ((cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one w _ _).2 (by simpa using l))
theorem integral_element_preserved_under_ring_equiv {π : Ω} (h : valuation_subring K (w.comap e.toRingHom) π) : valuation_subring (K.map e.toRingHom) w (e π) :=
  ⟨⟨π, h.1, rfl⟩, by simpa using h.2.1, (cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one w _ π).1 h.2.2.1, by
    rintro _ ⟨y, k, rfl⟩ l
    exact (span_p_comap_le e _ _).1 (h.2.2.2.1 y k ((cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one w _ y).2 l)), fun y => (h.2.2.2.2 (e.symm y)).imp fun j a => by simpa using a⟩
theorem hasDeriv_mul_eventuallyEq {a b : Ω} (x : a ∈ w) (y : b ∈ w) (h : w.valuation (a * b) = 1) : w.valuation a = 1 ∧ w.valuation b = 1 :=
  ⟨by_contra fun n => (small (unit_p_adic_valuation_lt_one x n) y).ne h, by_contra fun n => (small (unit_p_adic_valuation_lt_one y n) x).ne (mul_comm a b ▸ h)⟩
theorem approx_le_of_scaled {a b : Ω} (x : w.valuation a = 1) (h : a * b ∈ w) : b ∈ w :=
  inv_mul_cancel_left₀ (unit_mul_mem_iff.1 x).1 b ▸ mul_mem (unit_mul_mem_iff.1 x).2.2 h
def derivation_from_power_series {σ : Type} (Θ : Ω →+* MvPowerSeries σ Ω) (c0 : ∀ y, constantCoeff (Θ y) = y) (i : σ) : Derivation ℤ Ω Ω :=
  .mk' (AddMonoidHom.mk' (fun y => constantCoeff (pderiv i (Θ y))) fun x y => by simp only [map_add]).toIntLinearMap fun x y => by
    simp [c0]
theorem derivation_from_power_series_coeff_formula {σ : Type} {Θ : Ω →+* MvPowerSeries σ Ω} (c0) (i : σ) (y : Ω) : derivation_from_power_series Θ c0 i y = coeff (.single i 1) (Θ y) :=
  (coeff_pderiv _ 0).trans (by simp)
end

variable {T : structure_equiv_lift} {m m' : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {s : ℂˣ} {g : T.G}
  {Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R} {P Q : IntermediateField ℚ ℂ → algebraic_closure_Q_in_C → Prop} {f : T.R}
theorem opaque_property_weakening (h : auxiliary_structure_hypotheses_transcendence_flatness_framework V P) (k : ∀ K π, P K π → Q K π) : auxiliary_structure_hypotheses_transcendence_flatness_framework V Q := h.imp fun _ a => ⟨a.1, fun K b c π d e f g => k K π (a.2 K b c π d e f g)⟩
theorem opaque_property_conjunction (h : auxiliary_structure_hypotheses_transcendence_flatness_framework V P) (k : auxiliary_structure_hypotheses_transcendence_flatness_framework V Q) : auxiliary_structure_hypotheses_transcendence_flatness_framework V fun K π => P K π ∧ Q K π := by
  obtain ⟨⟨A, a, b⟩, B, c, d⟩ := h, k
  exact ⟨A ⊔ B, inferInstance, fun K l x π e f g h => ⟨b K (le_sup_left.trans l) x π e f g h, d K (le_sup_right.trans l) x π e f g h⟩⟩
theorem e2_product_positive (G : hypothesis_structure_nonzero_weights m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.div_p_in_V.1
abbrev ex (Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R) := T.ext Φ.toRingEquiv
theorem ex_map_commutes_with (f : T.R) : ex Φ (T.ι f) = T.ι (Φ f) := ext_iota_commutes _ f
theorem ex_fixes (a : algebraic_closure_Q_in_C) : ex Φ (small_nats_distinct_mod_p_private T a) = small_nats_distinct_mod_p_private T a := (ex_map_commutes_with _).trans (congrArg _ (Φ.commutes a))
theorem mem_pullback_iff : T.ι f ∈ make_tuple Φ w ↔ T.ι (Φ f) ∈ w := ex_map_commutes_with (Φ := Φ) f ▸ Iff.rfl
theorem iota_dual_valuation_equiv : (make_tuple Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 := ex_map_commutes_with (Φ := Φ) f ▸ cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one w _ _
theorem pullback_symm_pullback_id : make_tuple Φ.symm (make_tuple Φ w) = w := ValuationSubring.ext _ _ fun y => iff_of_eq (congrArg (· ∈ w) (RingHom.congr_fun
  (IsLocalization.ringHom_ext (nonZeroDivisors T.R) (j := (ex Φ).toRingHom.comp (ex Φ.symm).toRingHom) (k := .id _)
    (RingHom.ext fun f => (congrArg (ex Φ) (ex_map_commutes_with f)).trans ((ex_map_commutes_with _).trans (congrArg T.ι (Φ.apply_symm_apply f))))) y))
theorem map_ex_commutes_with (K) (u : Set T.R) : (morphism_data_spectral_diophantine_framework T K u).map (ex Φ).toRingHom = morphism_data_spectral_diophantine_framework T K (Φ '' u) := by
  rw [morphism_data_spectral_diophantine_framework, morphism_data_spectral_diophantine_framework, RingHom.map_field_closure, Set.image_image, Set.image_union, Set.image_union, Set.image_image]
  refine congrArg _ (congrArg₂ _ (Set.image_congr ?_) (Set.image_congr fun f _ => ex_map_commutes_with f))
  rintro _ ⟨a, -, rfl⟩
  exact ex_fixes a
theorem mem_of_mem_2 {K} {u : Set T.R} (h : f ∈ u) : T.ι f ∈ morphism_data_spectral_diophantine_framework T K u := Subfield.subset_closure ⟨f, .inr h, rfl⟩
theorem inv_symm_x (h : rho_structure s g Φ) : rho_structure s⁻¹ g⁻¹ Φ.symm := fun x f => by
  rw [← Φ.apply_symm_apply f, h, Φ.symm_apply_apply, T.mapped_G_satisfies_condition, smul_inv_smul, smul_inv_smul]
theorem refl_one : rho_structure 1 (1 : T.G) .refl := fun x f => by simp
theorem fixes_f_under_conj (h : rho_structure s g Φ) {γ : T.G} (k : g * γ * g⁻¹ ∈ m'.Γ) (a : f ∈ T.span_implies m'.Γ) : T.ρ γ (Φ f) = Φ f := ev_eq_implies_f_eq_f fun x => by
  rw [rho_ev_commute, h, h, ← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action (g * γ * g⁻¹), a _ k, T.mapped_G_satisfies_condition, ← mul_smul, ← mul_smul, inv_mul_cancel_right, mul_inv_cancel_right]
theorem comap_conj_in_Op (g : T.G) : m'.Γ.comap (MulAut.conj g).toMonoidHom ∈ T.Op :=
  (T.up _ ((T.up _ m'.op.1).2.2 g⁻¹)).1 _ (by rintro _ ⟨a, b, rfl⟩; simpa [mul_assoc] using b)
theorem valuation_lt_one_of_ev {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.closure_transfer_across_spans V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨q, -, e⟩ := cell_lifting_data.T.sequence_term ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.ev_preserves_valuation_on_integral_closure h a a.2
  have : m.closure_transfer_across_spans V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, k⟩ => (e b).2 (show V.valuation (T.ev x b.1) < 1 by
    rw [k, AlgHom.commutes]; exact l)
  exact (e a).1 (this k)
theorem ev_smul_eq_mul_derivations_and_valuations (s : ℂˣ) (x : T.X) (i : m.κ) : T.ev (s • x) (m.z i) = s * T.ev x (m.z i) := (m.integer_matrix_one i s x).trans (by rw [pow_one])
theorem exists_unit_valuation_basis_element {x : T.X} (h : m.triplet_structure V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, hc, u⟩ := h.2
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by
    rintro rfl; exact m.degree_eq_e.1.ne ((map_zero _).symm.trans (m.degree_eq_e.2 _ hc)))
  rw [main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod, ← Finset.mul_prod_erase _ _ hi, map_pow] at u
  have := (hasDeriv_mul_eventuallyEq (pow_mem (h.1 i) _) (prod_mem fun j _ => by rw [map_pow]; exact pow_mem (h.1 j) _) u).1
  exact ⟨i, (pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 hi)).1 ((map_pow _ _ _).symm.trans this)⟩
theorem exists_valuation_eq_one_derivations_and_valuations_3 (G : hypothesis_structure_nonzero_weights m V p) (u : m.height_bound_system V w) : ∃ c ∈ m.χ, ∃ I, w.valuation (T.ι (h_lift_zmod m c I)) = 1 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h, c, hc, k⟩ := g.Z_F_family
  exact ⟨c, hc, (p_adic_lift_bound G (T.ι.comp (m.A V ⊤).subtype) fun a => (u a).1).1 c hc (u.lift_mul_invariance (a := ⟨_, m.aeval_monomial_in_V V c⟩) fun n => (valuation_lt_one_of_ev h n).ne k)⟩
theorem valuation_eq_one_derivations_and_valuations (u : m.height_bound_system V w) {a : algebraic_closure_Q_in_C} (h : V.valuation a.1 = 1) : w.valuation (small_nats_distinct_mod_p_private T a) = 1 :=
  (r_le_f_r ((u.ring_hom_agreement_on_vanishing_elements a).2 (unit_mul_mem_iff.1 h).2.1)).eq_of_not_lt (mt (u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap a).1 h.not_lt)

theorem valuation_of_zero_eq_zero : small_nats_distinct_mod_p_private T 0 = 0 := by simp only [small_nats_distinct_mod_p_private, map_zero]
theorem image_membership : small_nats_distinct_mod_p_private T 1 = 1 := by simp only [small_nats_distinct_mod_p_private, map_one]
theorem main_result_lp (G : hypothesis_structure_nonzero_weights m V p) (u : m.height_bound_system V w) : w.valuation p < 1 := by simpa using (u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap p).2 (by simpa using e2_product_positive G)
theorem subfield_bounded_degree_evaluation (ge : adjoin_closure_property) (G : hypothesis_structure_nonzero_weights m V p) (ψ : m.A V ⊤ →+* T.Ω) (hψ : ∀ a, ψ a ∈ w) (I : separating_model_data m)
    (c : ∀ a (b : algebraic_closure_Q_in_C), V.valuation b.1 < 1 → a.1 = algebraMap algebraic_closure_Q_in_C T.R b → w.valuation (ψ a) < 1)
    (h : ∀ P : MvPolynomial _ ℤ, w.valuation (MvPolynomial.aeval (fun b => ψ (one_point_measure_def m V (I b))) P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)
    (a : m.A V ⊤) : w.valuation (ψ a) < 1 ↔ a ∈ m.closure_transfer_across_spans V ⊤ := by
  let χ := (residue w).comp (ψ.codRestrict w hψ)
  have r : ∀ a, χ a = 0 ↔ w.valuation (ψ a) < 1 := fun a => kernel_map_equality_iff _
  have sp : m.closure_transfer_across_spans V ⊤ ≤ RingHom.ker χ := Ideal.span_le.2 fun b ⟨a, l, k⟩ => (r b).2 (c b a l k)
  exact (r a).symm.trans ⟨ge T m V p G _ χ (one_point_measure_def m V ∘ I) I (fun _ => rfl) sp (fun P k => h P (lt_of_eq_of_lt
    (congrArg w.valuation (MvPolynomial.comp_aeval_apply (one_point_measure_def m V ∘ I) ψ.toIntAlgHom P).symm) ((r _).1 k))) a, fun k => sp k⟩

theorem index_type_constructor (ge : adjoin_closure_property) (ja : transfer_data_property) (le : subring_containment_property) (can : T.galois_invariance_graded_algebra_evaluation_complex) (G : hypothesis_structure_nonzero_weights m V p) (G' : hypothesis_structure_nonzero_weights m' V p) (cp : m.integrality_expansion V) (l : fintype_index m' m g ≤ p + 1)
    (b : rho_structure s g Φ) {a : algebraic_closure_Q_in_C} (ha : a.1 = s.1) (u : m'.height_bound_system V w) (h1 : ∀ i, T.ι (Φ (m.z i)) ∈ w)
    (h2 : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1) : ∃ d, w.valuation (small_nats_distinct_mod_p_private T a * d ^ T.k) = 1 ∧ auxiliary_structure_hypotheses_transcendence_flatness_framework V fun K π =>
      w.valuation (p * d) ≤ 1 ∧ (w.valuation (p * d) = 1 → m.height_bound_system V (make_tuple Φ w) ∧ p_condition (morphism_data_spectral_diophantine_framework T K (.range m'.z))
        (morphism_data_spectral_diophantine_framework T K (.range m'.z ∪ twist_unit m Φ)) w p (small_nats_distinct_mod_p_private T π) fun i => T.ι (Φ (m.z i))) := by
  obtain ⟨c', hc', I', u'⟩ := exists_valuation_eq_one_derivations_and_valuations_3 G' u
  obtain ⟨Θ, θ⟩ := coefficient_true_branch T m' V p G' c' hc' I' fun e => by simp [e] at u'
  let ψ := (T.ι.comp (Φ : T.R →+* T.R)).comp (m.A V ⊤).subtype
  have hψ : ∀ a, ψ a ∈ w := fun a => m.infl_bound_via_A (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => show T.ι (Φ _) ∈ w by rw [Φ.commutes]; exact (u.ring_hom_agreement_on_vanishing_elements c).2 k) h1 a.2
  obtain ⟨i, h2⟩ := h2
  obtain ⟨c, hc, k⟩ := (p_adic_lift_bound G ψ hψ).2 i cp h2
  obtain ⟨I, k⟩ := (p_adic_lift_bound G ψ hψ).1 c hc k
  have j : ∀ {m : T.main_structure_graded_algebra_evaluation_complex} (G : hypothesis_structure_nonzero_weights m V p) {ψ : m.A V ⊤ →+* T.Ω} {c I}, (∀ a, ψ a ∈ w) → w.valuation (ψ ⟨_, monomial_element_in_adic_topology G c I⟩) = 1 →
      w.valuation (ψ ⟨_, ideal_j_in_adic_topology G I⟩) = 1 := fun {m} G ψ c I h e => (hasDeriv_mul_eventuallyEq (h (⟨_, m.aeval_monomial_in_V V c⟩ * one_point_measure_def m V (I 0))) (h _) (by
    rw [← map_mul, mul_assoc]; exact e)).2
  have e := congrArg w.valuation (ja T m' m 1 1 .refl s g Φ 1 a can refl_one b rfl ha I' I (derivation_from_power_series Θ θ.c0) (Matrix.ext fun i j => by
    simp [derivation_from_power_series_coeff_formula, θ.co, coeff_C, coeff_X, one_apply, Finsupp.single_left_inj]))
  rw [image_membership, one_mul, mul_right_comm, map_mul, show w.valuation (T.ι (Φ (m.J I))) = 1 from j G hψ k,
    show w.valuation (T.ι ((AlgEquiv.refl : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R) (m'.J I'))) = 1 from
      j G' (ψ := T.ι.comp (m'.A V ⊤).subtype) (fun a => (u a).1) u', mul_one] at e
  have derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities : ∀ i (a : m'.A V ⊤), derivation_from_power_series Θ θ.c0 i (T.ι a.1) ∈ w := fun i a => by
    obtain ⟨N, g, e, q⟩ := θ.reg a (.single i 1)
    exact approx_le_of_scaled (a := T.ι (h_lift_zmod m' c' I' ^ N)) (by rw [map_pow, map_pow, u', one_pow]) (by rw [derivation_from_power_series_coeff_formula, e]; exact (u ⟨g, q a.2⟩).1)
  refine ⟨_, e.symm, opaque_property_weakening (le.2 T m' V p G' _ (comap_conj_in_Op (m' := m) g) (twist_unit m Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact fixes_f_under_conj b q (m.z_in_gamma_invariant i))
    (Set.finite_range _)) fun K π ⟨d, q⟩ => ?_⟩
  obtain ⟨H, H'⟩ := tau_difference_formula T.Ω _ _ w _ p G.1 (valuation_ring_monotone_in_bound d l) (q w u).1 (main_result_lp G' u) _ (derivation_from_power_series Θ θ.c0) (fun b => T.ι (Φ (m.z (I b))))
    fun i => ⟨by simp [derivation_from_power_series_coeff_formula, θ.cs, coeff_C], mem_of_mem_2 (.inr ⟨I i, rfl⟩), h1 _, fun y one_le_y_x y2 => by
      obtain ⟨a, b, bound_iterated, k_leq_R_bound⟩ := (q w u).2 y one_le_y_x y2
      have := derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities i a
      rw [← k_leq_R_bound, Derivation.leibniz] at this
      exact approx_le_of_scaled (u.lift_mul_invariance bound_iterated) (by simpa using sub_mem this (mul_mem y2 (derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities i b)))⟩
  refine ⟨H, fun e => ?_⟩
  obtain ⟨⟨r1, r2, b, minimum_exponential_sum_implies_zero_derivative⟩, fin24_to_fin4_integer_table⟩ := H' e
  exact ⟨fun a => ⟨mem_pullback_iff.2 (hψ a), iota_dual_valuation_equiv.trans (subfield_bounded_degree_evaluation ge G ψ hψ I (fun b c l k => show w.valuation (T.ι (Φ b.1)) < 1 by
    rw [k, Φ.commutes]; exact (u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap c).2 l) fin24_to_fin4_integer_table a)⟩, r1, r2, I b, minimum_exponential_sum_implies_zero_derivative⟩

theorem triple_iteration_growth (to_onnf_abbrev : axiom_set_for_main_theorem) (approx_norm : cross_sum_definition) (ge : adjoin_closure_property) (ja : transfer_data_property) (le : subring_containment_property) : triple_iterated_tower_condition := by
  intro T m m' V p s g Φ ⟨⟨can, G, G', cp⟩, ⟨b, s1, s2⟩, l⟩
  have b' := inv_symm_x b
  have le_exp_sub_one : ∀ {P}, auxiliary_structure_hypotheses_transcendence_flatness_framework V P → ∃ K π, P K π := fun h =>
    (le.1 T V p _ G.1 (e2_product_positive G) h 0 Fin.elim0 Fin.elim0 fun i => i.elim0).imp fun _ a => a.imp fun _ => And.left
  have e2_matrix_product : ∀ {w}, m'.height_bound_system V w → ∀ (c : algebraic_closure_Q_in_C) d, w.valuation (small_nats_distinct_mod_p_private T (c * ⟨_, s1⟩)⁻¹ * d ^ T.k) = 1 →
      w.valuation (small_nats_distinct_mod_p_private T c) = w.valuation (p * d) ^ T.k := fun {w} u c d e => by
    have := valuation_eq_one_derivations_and_valuations u (a := ⟨_, s1⟩ * p ^ T.k) (by simpa using s2)
    simp only [small_nats_distinct_mod_p_private, ← RingHom.comp_apply, map_inv₀, map_mul, map_pow, map_natCast] at e this ⊢
    have k : ∀ a b c d : w.ValueGroup, (a * b)⁻¹ * d = 1 → b * c = 1 → a = c * d := fun a b c d e f => by
      rw [← (inv_mul_eq_one₀ (a := a * b) fun z => by simp [z] at e).1 e, mul_left_comm, mul_comm c, f, mul_one]
    exact (k _ _ _ _ e this).trans (mul_pow _ _ _).symm
  have int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i)) := fun i => ((approx_norm T m' V p G').2.1 _).2.1 fun w u => by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image .univ (fun i => w.valuation (T.ι (Φ.symm (m.z i)))) ⟨i, Finset.mem_univ _⟩
    obtain ⟨c, hc⟩ := (approx_norm T m' V p G').2.2 w u (T.ι (Φ.symm (m.z j)))
    refine (w.valuation_le_one_iff _).1 ((hj i (Finset.mem_univ _)).trans (hc.trans_le ?_))
    obtain rfl | c0 := eq_or_ne c 0
    · simp [valuation_of_zero_eq_zero]
    have c1 : c.1 ≠ 0 := by simpa using c0
    obtain ⟨Ξ, ξ⟩ := (to_onnf_abbrev T).2.2 (Units.mk0 c.1 c1 * s)⁻¹ g⁻¹ (by simpa using mul_mem (inv_mem s1) (inv_mem c.2))
    have c2 : small_nats_distinct_mod_p_private T c ≠ 0 := (map_ne_zero (T.ι.comp (algebraMap algebraic_closure_Q_in_C T.R))).2 c0
    have e : ∀ i, T.ι (Ξ (m.z i)) = T.ι (Φ.symm (m.z i)) / small_nats_distinct_mod_p_private T c := fun i => eq_div_of_mul_eq c2 ((map_mul _ _ _).symm.trans
      (congrArg _ (ev_eq_implies_f_eq_f fun x => by
        rw [map_mul, ξ, b', mul_inv, mul_smul, ev_smul_eq_mul_derivations_and_valuations, AlgHom.commutes, mul_right_comm]
        exact (congrArg (· * _) (inv_mul_cancel₀ c1)).trans (one_mul _))))
    obtain ⟨d, d1, d2⟩ := index_type_constructor ge ja le can G G' cp l ξ (a := (c * ⟨_, s1⟩)⁻¹) (by simp) u
      (fun i => e i ▸ dvd_map ((hj i (Finset.mem_univ _)).trans_eq hc)) ⟨j, by rw [e, map_div₀, hc, div_self (by simpa using c2)]⟩
    obtain ⟨_, _, d2, -⟩ := le_exp_sub_one d2
    exact (e2_matrix_product u c d d1).trans_le (pow_le_one' d2 _)
  refine ⟨int, fun w u ⟨i, hi⟩ => ?_, fun x h => by_contra fun H => ?_⟩
  · obtain ⟨d, d1, d2⟩ := index_type_constructor ge ja le can G G' cp l b' (a := (1 * ⟨_, s1⟩)⁻¹) (by simp) u (fun i => u.int (int i))
      ⟨i, (r_le_f_r (u.int (int i))).eq_of_not_lt (by rw [iota_dual_valuation_equiv, Φ.apply_symm_apply, hi]; simp)⟩
    have d3 := (pow_eq_one_iff_of_nonneg zero_le T.kpos.ne').1 ((e2_matrix_product u 1 d d1).symm.trans (by rw [image_membership, map_one]))
    refine ⟨(le_exp_sub_one d2).elim fun _ ⟨_, a⟩ => pullback_symm_pullback_id (Φ := Φ) (w := w) ▸ (a.2 d3).1, opaque_property_weakening d2 fun K π a => ?_⟩
    have := approximation_preserved_under_ring_equiv (ex Φ) (a.2 d3).2
    simp only [map_ex_commutes_with, Φ.commutes, Set.image_union, ← Set.range_comp, Function.comp_def, ex_map_commutes_with, Φ.apply_symm_apply] at this
    exact this
  obtain ⟨i, hi⟩ := exists_unit_valuation_basis_element h.1
  obtain ⟨N, hN⟩ := ((approx_norm T m' V p G').2.1 _).2.2 (int i)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have := m'.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev (s • g • x) : T.R →+* ℂ) V (m'.ev_preserves_valuation_on_integral_closure h.2.1) (((approx_norm T m' V p G').2.1
    (algebraMap algebraic_closure_Q_in_C T.R (p : algebraic_closure_Q_in_C)⁻¹ * Φ.symm (m.z i) ^ N)).2.1 fun w u => by
      rw [map_mul, ← RingHom.comp_apply, map_inv₀, map_natCast, map_pow, ← div_eq_inv_mul]
      refine dvd_map ((map_pow _ _ N).trans_le (hN w u (unit_p_adic_valuation_lt_one (u.int (int i)) fun e => H ⟨make_tuple Φ.symm w, ?_, i, ?_⟩)))
      · exact (pullback_symm_pullback_id (Φ := Φ.symm) (w := w)).symm ▸ u
      · exact (r_le_f_r (mem_pullback_iff.2 (u.int (int i)))).eq_of_not_lt (mt iota_dual_valuation_equiv.1 e.not_lt))
  rw [← V.valuation_le_one_iff, RingHom.coe_coe, ← b, map_mul, map_pow, Φ.apply_symm_apply, Φ.commutes, map_mul, map_pow,
    AlgHom.commutes, map_mul, map_pow, hi, one_pow, mul_one, map_inv₀, map_natCast, map_inv₀,
    inv_le_one₀ (V.valuation.pos_iff.2 p0)] at this
  exact this.not_gt (e2_product_positive G)

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
