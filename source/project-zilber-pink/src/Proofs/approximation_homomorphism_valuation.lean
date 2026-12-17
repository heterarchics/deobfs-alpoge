import Proofs.valuation_integral_closure
import Proofs.valuation_zariski_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open almost_complex_lattice_automorphic.cell_lifting_data.T Matrix
variable {T : structure_equiv_lift} {f : T.R} {g : T.G} {A : Subgroup T.G} {m m' : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {K K' : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {π' : Matrix (Fin (T.n + 1)) m'.κ ℤ} {s' : m'.κ → ℤ}
  {p : ℕ} {x : T.X} {z : T.R} {ε : T.R →+* T.F}

def def_approximation_property_graded_algebra_evaluation_complex (z : T.R) (ε : T.R →+* T.F) : Prop := z ≠ 0 ∧ ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.φ (ε f) = T.ι f / T.ι z ^ j
theorem unit_sum_mod_p (integer_matrix_one : T.cyclic_vector_property_cartan_subalgebra_spectral 1 z) (z0 : z ≠ 0) : ∃ ε, def_approximation_property_graded_algebra_evaluation_complex z ε := by
  let e := (Polynomial.eval₂RingHom T.ι (T.ι z)⁻¹).comp (T.indicator_nnreal_module_map_teichmuller : T.R →+* _)
  have k : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → e f = T.ι f / T.ι z ^ j := fun j f h => by simp [e, graded_map_of_graded_component h, div_eq_mul_inv]
  have r : ∀ f, e f ∈ T.φ.range := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.to_onnf_abbrev f
    rw [map_sum]
    exact sum_mem fun j _ => (T.range_characterization_of_embedding _).2 ⟨j, g j, z ^ j, a j, by have := trace_power_mul_index integer_matrix_one j; rwa [one_mul] at this, by rw [k j _ (a j), map_pow]⟩
  let q := RingEquiv.ofBijective T.φ.rangeRestrict ⟨fun _ _ h => T.φ.injective (congrArg Subtype.val h), T.φ.rangeRestrict_surjective⟩
  exact ⟨q.symm.toRingHom.comp (e.codRestrict _ r), z0, fun j f h => (congrArg Subtype.val (q.apply_symm_apply ⟨_, r f⟩)).trans (k j f h)⟩
theorem def_approximation_property_graded_algebra_evaluation_complex.mul (e : def_approximation_property_graded_algebra_evaluation_complex z ε) {a b : T.R} {t : T.F} (h : T.ι a = T.φ t * T.ι b) : ε a = t * ε b := by
  obtain ⟨j, f, g, u, v, q⟩ := (T.range_characterization_of_embedding _).1 ⟨t, rfl⟩
  by_cases c : g = 0
  · obtain rfl : t = 0 := by simpa [c] using q
    rw [local_inclusion_map_is_injective_graded_algebra_evaluation_complex (h.trans (by simp) : _ = T.ι 0), map_zero, zero_mul]
  have g_at_base := (map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 c
  have z0 := (map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 e.1
  have := congrArg (fun y => T.φ (ε y)) (local_inclusion_map_is_injective_graded_algebra_evaluation_complex (show T.ι (a * g) = T.ι (f * b) by rw [map_mul, map_mul, h, q]; field_simp))
  simp only [map_mul, e.2 j f u, e.2 j g v] at this
  refine T.φ.injective (mul_right_cancel₀ (div_ne_zero g_at_base (pow_ne_zero j z0)) ?_)
  rw [this, map_mul, q]; field_simp
theorem growth_factor_growth_sequence_moments {a b : T.R} {j : ℕ} (u : T.cyclic_vector_property_cartan_subalgebra_spectral j a) (v : T.cyclic_vector_property_cartan_subalgebra_spectral j b) : ∃ t, T.φ t = T.ι a / T.ι b := (T.range_characterization_of_embedding _).2 ⟨j, a, b, u, v, rfl⟩
theorem derivation_kills_integer_algebra_map_graded_algebra_evaluation_complex {F : Type} [Field F] (c : algebraic_closure_Q_in_C →+* F) (d : Derivation ℤ F F) (a : algebraic_closure_Q_in_C) : d (c a) = 0 := by
  haveI := c.charZero_iff c.injective |>.1 inferInstance
  have i := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map c.toRatAlgHom
  have := (Derivation.mk' d.toLinearMap.toAddMonoidHom.toRatLinearMap d.leibniz).map_aeval (minpoly ℚ (c.toRatAlgHom a)) (c.toRatAlgHom a)
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at this
  exact this.resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ _))
theorem derivation_valuation_membership_graded_algebra_evaluation_complex {F Ω S S' : Type} [Field F] [Field Ω] [CommRing S] [CommRing S'] (φ : F →+* Ω) (w : ValuationSubring Ω)
    (d : Derivation ℤ F F) (f : S →+* S') (e : S' →+* F) (r : S') (q : ∀ b, φ (e b) ∈ w)
    (etale_and_subring : ((algebraMap S' (Localization.Away r)).comp f).Etale) (v : w.valuation (φ (e r)) = 1) (k : ∀ a, φ (d (e (f a))) ∈ w)
    (b : S') : φ (d (e b)) ∈ w := by
  have i : IsUnit (e.codRestrict (w.toSubring.comap φ) q r) := .of_mul_eq_one ⟨(e r)⁻¹, show φ _ ∈ w by
    rw [map_inv₀]; exact inv_mem' w v.not_lt⟩ (Subtype.ext (mul_inv_cancel₀ fun z : e r = 0 => by simp [z] at v))
  have := derivation_preserves_subring_etale etale_and_subring _ (IsLocalization.Away.lift r i) d (fun a => by rw [RingHom.comp_apply, IsLocalization.Away.lift_eq]; exact k a)
    (algebraMap _ _ b)
  rwa [IsLocalization.Away.lift_eq] at this

namespace main_structure_graded_algebra_evaluation_complex
theorem valuation_of_monomial_product_valuation_integral_closure_galois {L : Type} [Field L] (ψ : T.R →+* L) (W : ValuationSubring L) (h : ∀ i, ψ (m.z i) ∈ W) (c : m.κ →₀ ℕ) :
    W.valuation (ψ (m.monomial_two_var c)) = 1 ↔ ∀ i ∈ c.support, W.valuation (ψ (m.z i)) = 1 := by
  simp only [monomial_two_var, Finsupp.prod, map_prod, map_pow]
  rw [Finset.prod_eq_one_iff_of_le_one fun i _ => pow_le_one₀ zero_le ((W.valuation_le_one_iff _).2 (h i))]
  exact forall₂_congr fun i a => pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 a)
theorem membership_char_equivalence : m.triplet_structure V x ↔ (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, ∀ i ∈ c.support, V.valuation (T.ev x (m.z i)) = 1 :=
  and_congr_right fun h => exists_congr fun c => and_congr_right fun _ => valuation_of_monomial_product_valuation_integral_closure_galois (T.ev x : T.R →+* ℂ) V h c
theorem support_function_set {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : c.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 fun z => m.degree_eq_e.1.ne' (by rw [← m.degree_eq_e.2 c k, z, map_zero])
theorem ev_smul_eq_mul_valuation_integral_closure_galois (t : ℂˣ) (x : T.X) (i : m.κ) : T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := (m.integer_matrix_one i t x).trans (by rw [pow_one])
theorem zeta_one_nonzero (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 :=
  let ⟨_, a, b⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1; (support_function_set a).imp b
theorem iff_max_valuation : (∃ t : ℂˣ, m.triplet_structure V (t • x)) ↔ ∃ c ∈ m.χ, ∀ i ∈ c.support, ∀ j,
    V.valuation (T.ev x (m.z j)) ≤ V.valuation (T.ev x (m.z i)) := by
  simp only [membership_char_equivalence, ev_smul_eq_mul_valuation_integral_closure_galois, ← V.valuation_le_one_iff, map_mul]
  refine ⟨fun ⟨t, a, c, k, b⟩ => ⟨c, k, fun i r j => le_of_mul_le_mul_left ((a j).trans_eq (b i r).symm) (by simp [zero_lt_iff])⟩,
    fun ⟨c, k, b⟩ => ?_⟩
  obtain ⟨i, r⟩ := support_function_set k
  obtain ⟨j, n⟩ := m.zeta_one_nonzero x
  have n' : T.ev x (m.z i) ≠ 0 := fun z => n (by simpa [z] using b i r j)
  exact ⟨(Units.mk0 _ n')⁻¹, fun j => by simpa using inv_mul_le_one_of_le₀ (b i r j) zero_le, c, k, fun j q => by
    simp [le_antisymm (b i r j) (b j q i), n']⟩
theorem triplet_structure.lift_mul_invariance (a : m.triplet_structure V x) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.triplet_structure V (t • x) := by
  simpa only [membership_char_equivalence, ev_smul_eq_mul_valuation_integral_closure_galois, ← V.valuation_le_one_iff, map_mul, u, one_mul] using a
theorem transfer_under_g (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) (c : m.triplet_structure V x)
    {t : ℂˣ} (d : m'.triplet_structure V (t • g • x)) : m'.triplet_structure V (g • x) := by
  obtain ⟨_, k, u⟩ := (membership_char_equivalence.1 c).2
  obtain ⟨i, r⟩ := support_function_set k
  obtain ⟨_, k', u'⟩ := (membership_char_equivalence.1 d).2
  obtain ⟨j, r'⟩ := support_function_set k'
  have e := (V.valuation_le_one_iff _).2 (m'.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev (t • g • x) : T.R →+* ℂ) V (m'.ev_preserves_valuation_on_integral_closure d.1) (b i))
  have e' := (V.valuation_le_one_iff _).2 (m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev x : T.R →+* ℂ) V (m.ev_preserves_valuation_on_integral_closure c.1) (a j))
  have v := u' j r'
  rw [RingHom.coe_coe, ← T.mapped_G_satisfies_condition, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action, ev_smul_eq_mul_valuation_integral_closure_galois, map_mul, u i r, mul_one] at e
  rw [RingHom.coe_coe, rho_ev_commute, inv_inv] at e'
  rw [ev_smul_eq_mul_valuation_integral_closure_galois] at v
  simpa using d.lift_mul_invariance (t := t⁻¹) (by simp [(matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_power_ratio_eq_one _ e e' v).1])
theorem equiv_bounded_iff (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i)))
    (c : ∀ x, m.triplet_structure V x → m'.triplet_structure V (g • x)) (d : ∀ x, m'.triplet_structure V x → m.triplet_structure V (g⁻¹ • x)) : m.matroid_isomorphism V m' g := by
  have k : ∀ (m m' : T.main_structure_graded_algebra_evaluation_complex) (g : T.G), (∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) → ∀ f ∈ m.B V ⊥, T.ρ g f ∈ m'.B V ⊥ :=
    fun m m' g b f h => m'.mem_B_iff_mem_Galois_and_integral.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], m.integral_maps_forward (T.ρ g : T.R →+* T.R) (m.infl_bound_via_A
      (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (T.ρ g : T.R →+* T.R)) (fun c v => show IsIntegral _ (T.ρ g _) by
        rw [AlgEquiv.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.coeq_mem_span v⟩ : m'.A V ⊤))) b) (m.mem_B_iff_mem_Galois_and_integral.1 h).2⟩
  exact ⟨fun f => ⟨fun h => by simpa using k m' m g⁻¹ a _ h, k m m' g b f⟩, fun x => ⟨fun h => by simpa using d _ h, c x⟩⟩
theorem phi_image_in_valuation_ring {i : m.κ} (e : def_approximation_property_graded_algebra_evaluation_complex (m.z i) ε) (hc : ∀ c : algebraic_closure_Q_in_C, (c : ℂ) ∈ V → T.ι (algebraMap algebraic_closure_Q_in_C T.R c) ∈ w)
    (max_bound_bounded_arithmetic_instances_3_2 : ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∀ a ∈ m.A V K, T.φ (ε a) ∈ w :=
  m.infl_bound_via_A (S := w.toSubring.comap (T.φ.comp ε)) (fun c v => show T.φ (ε _) ∈ w by simpa [e.2 0 _ (graded_component_zero_of_algebra_map c)] using hc c v) fun j =>
    show T.φ (ε _) ∈ w by rw [e.2 1 _ (m.integer_matrix_one j), pow_one, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 j) zero_le
theorem phi_J_formula (e : def_approximation_property_graded_algebra_evaluation_complex z ε) (I : Fin (T.n + 1) → m.κ) : T.φ (ε (m.J I)) = T.ι (m.J I) / T.ι z ^ (T.k * (T.n + 1) + 1) := by
  choose t ht using fun b : Fin T.n => growth_factor_growth_sequence_moments (m.integer_matrix_one (I b.succ)) (m.integer_matrix_one (I 0))
  have q := (m.jac I t ht).trans (by rw [atom_2, ← mul_assoc, mul_comm, ← map_pow, ← map_mul])
  have d := mul_reverses_order (trace_power_mul_index (m.integer_matrix_one (I 0)) (T.k * (T.n + 1))) T.nu_nonzero_parabolic.2
  rw [one_mul] at d
  rw [e.mul q, map_mul, e.2 _ _ d, q, mul_div_assoc]

namespace good_function_structure_probabilistic_independence_bounds
variable (h : m.good_function_structure_probabilistic_independence_bounds V K π s p)
include h
theorem exists_chi_unit_valuation (u : m.height_bound_system V w) : ∃ c ∈ m.χ, w.valuation (T.ι (m.monomial_two_var c)) = 1 :=
  let ⟨_, a, c, k, b⟩ := h.Z_F_family; ⟨c, k, u.lift_mul_invariance (a := ⟨_, m.aeval_monomial_in_V V c⟩) fun z => (mv_to_univariate_eval_pointwise a z).ne b⟩
theorem p_adic_lift_bound (hc : ∀ c : algebraic_closure_Q_in_C, (c : ℂ) ∈ V → T.ι (algebraMap algebraic_closure_Q_in_C T.R c) ∈ w) {c : m.κ →₀ ℕ} (k : c ∈ m.χ)
    (max_bound_bounded_arithmetic_instances_3_2 : ∀ i ∈ c.support, ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∃ (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F),
      (∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) ∧ m.z (I 0) ≠ 0 ∧
      (∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z (I 0)))) ∧ w.valuation (T.atom_2 t) = w.valuation (T.ι (m.z (I 0))) := by
  obtain ⟨i, r⟩ := support_function_set k
  obtain ⟨j, n⟩ := m.zeta_one_nonzero h.Z_F_family.choose
  have v0 : w.valuation (T.ι (m.z i)) ≠ 0 := fun z => n (by
    rw [show m.z j = 0 by simpa [z] using max_bound_bounded_arithmetic_instances_3_2 i r j, map_zero])
  obtain ⟨ε, e⟩ := unit_sum_mod_p (m.integer_matrix_one i) fun z => v0 (by simp [z])
  have a := phi_image_in_valuation_ring (K := K) e hc (max_bound_bounded_arithmetic_instances_3_2 i r)
  have le := fun b q => (w.valuation_le_one_iff _).2 (a b q)
  have int_weight_to_lie : ∀ j, w.valuation (T.φ (ε (m.z j))) = 1 ↔ w.valuation (T.ι (m.z j)) = w.valuation (T.ι (m.z i)) := fun j => by
    rw [e.2 1 _ (m.integer_matrix_one j), pow_one, map_div₀, div_eq_one_iff_eq v0]
  obtain ⟨N, b, prime_bound⟩ := h.gen.2 c k
  obtain ⟨I, hI⟩ : ∃ I, w.valuation (T.φ (ε (m.z (I 0))) * T.φ (ε (m.J I))) = 1 := by
    by_contra! q
    have := congrArg (fun y => w.valuation ((T.φ.comp ε) y)) prime_bound
    simp only [map_pow, (valuation_of_monomial_product_valuation_integral_closure_galois (T.φ.comp ε) w (fun j => a _ (m.z_in_A_V_K V j)) c).2 fun j t => (int_weight_to_lie j).2 (le_antisymm (max_bound_bounded_arithmetic_instances_3_2 i r j) (max_bound_bounded_arithmetic_instances_3_2 j t i)),
      one_pow, map_sum, map_mul (T.φ.comp ε)] at this
    exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (le _ (b I).2) zero_le
      (lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (mul_mem (a _ (m.z_in_A_V_K V _)) (a _ (h.gen.1 I)))) (q I)))).ne' this
  obtain ⟨u1, double_submodule_via_product⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_power_ratio_eq_one _ (le _ (m.z_in_A_V_K V _)) (le _ (h.gen.1 I)) hI
  choose t ht using fun b : Fin T.n => growth_factor_growth_sequence_moments (m.integer_matrix_one (I b.succ)) (m.integer_matrix_one (I 0))
  rw [int_weight_to_lie] at u1
  rw [phi_J_formula e, m.jac I t ht, map_div₀, map_mul, map_pow, map_pow, u1, pow_succ, mul_div_mul_left _ _ (pow_ne_zero _ v0),
    div_eq_one_iff_eq v0] at double_submodule_via_product
  exact ⟨I, t, ht, fun z => v0 (by simp [← u1, z]), fun j => u1 ▸ max_bound_bounded_arithmetic_instances_3_2 i r j, double_submodule_via_product.trans u1.symm⟩
theorem shift_deriv (le : A ≤ m.Γ) (etale_and_subring : m.frame_structure_pade_approximation_main V A) (u : m.height_bound_system V w) {I : Fin (T.n + 1) → m.κ} {t : Fin T.n → T.F}
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (integer_matrix_one : w.valuation (T.ι (m.z (I 0))) = 1)
    (v1 : w.valuation (T.atom_2 t) = 1) (d : Derivation ℤ T.F T.F) (dt : ∀ b, T.φ (d (t b)) ∈ w) {y : T.F} {a b : T.R}
    (ha : a ∈ T.span_implies A) (hb : b ∈ T.span_implies A) (index_three : b ≠ 0) {j : ℕ} (a1 : T.cyclic_vector_property_cartan_subalgebra_spectral j a) (bound_iterated : T.cyclic_vector_property_cartan_subalgebra_spectral j b) (e : T.φ y = T.ι a / T.ι b)
    (linearized_direction_value : T.φ y ∈ w) : T.φ (d y) ∈ w := by
  obtain ⟨c, k, c1⟩ := h.exists_chi_unit_valuation u
  obtain ⟨l, etale_and_subring⟩ := etale_and_subring
  have z0 : T.ι (m.z (I 0)) ≠ 0 := fun z => by simp [z] at integer_matrix_one
  obtain ⟨ε, term_soudpy⟩ := unit_sum_mod_p (m.integer_matrix_one (I 0)) fun z => z0 (by simp [z])
  have eA := phi_image_in_valuation_ring (K := ⊤) term_soudpy (fun c => (u.ring_hom_agreement_on_vanishing_elements c).2) fun j => integer_matrix_one ▸ (w.valuation_le_one_iff _).2 (u ⟨_, m.z_in_A_V_K V j⟩).1
  have ev : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → w.valuation (T.φ (ε f)) = w.valuation (T.ι f) := fun j f q => by
    rw [term_soudpy.2 j f q, map_div₀, map_pow, integer_matrix_one, one_pow, div_one]
  have key : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (j : S' →+* T.R) (r : S'), (∀ b, T.φ (ε (j b)) ∈ w) →
      ((algebraMap S' (Localization.Away r)).comp f).Etale → w.valuation (T.φ (ε (j r))) = 1 → (∀ a, T.φ (d (ε (j (f a)))) ∈ w) →
      ∀ b, T.φ (d (ε (j b))) ∈ w := fun f j => derivation_valuation_membership_graded_algebra_evaluation_complex T.φ w d f (ε.comp j)
  have threshold_k := key _ (m.A V ⊤).subtype _ (fun b => eA _ b.2) (h.etale_and_subring ⊤ le_top c k I ⟨_, mul_mem (m.aeval_monomial_in_V V c) (mul_mem (m.z_in_A_V_K V _)
    (m.integral_closure_K_le_top (h.gen.1 I)))⟩ (m.le_A_V_K V) (fun b => ⟨_, m.z_in_A_V_K V (I b)⟩) rfl fun _ => rfl) (by
      simp only [Subring.subtype_apply, map_mul, ev _ _ (m.degree_valuation_property c), ev _ _ (m.integer_matrix_one _), phi_J_formula term_soudpy, m.jac I t ht, map_div₀, map_pow, c1, integer_matrix_one, v1]
      simp) fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨_, a, -, rfl⟩ := a
      rw [MvPolynomial.eval₂Hom_C]
      exact (congrArg T.φ (derivation_kills_integer_algebra_map_graded_algebra_evaluation_complex (ε.comp (algebraMap algebraic_closure_Q_in_C T.R)) d a)).symm.subst (motive := (· ∈ w)) (by simp)
    | add a b i j => simpa only [map_add] using add_mem i j
    | mul_X a i j =>
      simp only [map_mul, d.leibniz, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X']
      refine add_mem (mul_mem (eA _ (Subtype.property _)) ?_) (mul_mem (eA _ (m.z_in_A_V_K V _)) j)
      refine i.cases ?_ fun b => ?_
      · rw [Subring.subtype_apply, T.φ.injective ((term_soudpy.2 1 _ (m.integer_matrix_one _)).trans (by simp [z0] : _ = T.φ 1))]; simp
      · rw [Subring.subtype_apply, T.φ.injective ((term_soudpy.2 1 _ (m.integer_matrix_one _)).trans (by rw [pow_one, ht]))]; exact dt b
  have finite_intersection_property := key _ (m.B V A).subtype _ (fun b => m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.φ.comp ε) w eA (m.mem_B_iff_mem_Galois_and_integral.1 b.2).2)
    (etale_composition_from_away_map (etale_and_subring c k ⟨_, m.aeval_monomial_in_V V c⟩ rfl).1) ((ev _ _ (m.degree_valuation_property c)).trans c1) fun a => by
      rw [increment_as_rel]; exact (show T.φ (d (ε a.1)) ∈ w from threshold_k a)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.unit_avoidance_subset le u ha hb index_three (e ▸ linearized_direction_value)
  obtain ⟨i, hi⟩ : ∃ i, w.valuation (T.ι ((T.indicator_nnreal_module_map_teichmuller s).coeff i)) = 1 := by
    by_contra! n
    rw [← graded_map_eval_one s, Polynomial.eval_eq_sum_range, map_sum] at v
    exact (Valuation.map_sum_lt _ one_ne_zero fun i _ => by
      simpa using lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (u.int (m.mem_B_iff_mem_Galois_and_integral.1 (coeff_in_bounded_ideal s1 i)).2)) (n i)).ne v
  have q' := congrArg (fun y => T.ι ((T.indicator_nnreal_module_map_teichmuller y).coeff (i + j))) q
  simp only [map_mul, graded_map_of_graded_component a1, graded_map_of_graded_component bound_iterated, Polynomial.coeff_mul_monomial] at q'
  have matrix_left_inverse : T.φ (d (ε ((T.indicator_nnreal_module_map_teichmuller s).coeff i))) ∈ w := finite_intersection_property ⟨_, coeff_in_bounded_ideal s1 i⟩
  have matrix_right_inverse := finite_intersection_property ⟨_, coeff_in_bounded_ideal r1 i⟩
  rw [Subring.subtype_apply, term_soudpy.mul (t := y) (b := (T.indicator_nnreal_module_map_teichmuller s).coeff i) (by
    rw [e, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 index_three), ← q', mul_comm]), d.leibniz, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, map_mul, add_mem_cancel_left (mul_mem linearized_direction_value matrix_left_inverse), ← w.valuation_le_one_iff, map_mul,
    ev _ _ (graded_map_coeff_is_graded s i), hi, one_mul] at matrix_right_inverse
  exact (w.valuation_le_one_iff _).1 matrix_right_inverse
theorem from_membership (can : T.galois_invariance_graded_algebra_evaluation_complex) (h' : m'.good_function_structure_probabilistic_independence_bounds V K' π' s' p) (le : A ≤ m.Γ) (etale_and_subring : m.frame_structure_pade_approximation_main V A) (matrix_conjugate : ∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ)
    (ce : ∀ w, m.height_bound_system V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))) (j : m'.κ) :
    IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j)) := h.approx_norm fun w u => by
  classical
  have z_in_valuation_subring := fun i => (u ⟨_, m.z_in_A_V_K V i⟩).1
  obtain ⟨c, k, c1⟩ := h.exists_chi_unit_valuation u
  rw [valuation_of_monomial_product_valuation_integral_closure_galois T.ι w z_in_valuation_subring] at c1
  obtain ⟨I, t, ht, -, max_bound_bounded_arithmetic_instances_3_2, v⟩ := h.p_adic_lift_bound (fun c => (u.ring_hom_agreement_on_vanishing_elements c).2) k fun i r j => c1 i r ▸ (w.valuation_le_one_iff _).2 (z_in_valuation_subring j)
  have integer_matrix_one := le_antisymm ((w.valuation_le_one_iff _).2 (z_in_valuation_subring (I 0))) (let ⟨i, r⟩ := support_function_set k; c1 i r ▸ max_bound_bounded_arithmetic_instances_3_2 i)
  let E := (T.ext (T.ρ g⁻¹).toRingEquiv).toRingHom
  have exponential_bound_k_bounded_field_degree_framework : ∀ f, E (T.ι f) = T.ι (T.ρ g⁻¹ f) := ext_iota_commutes _
  obtain ⟨c', k', h_d'_prop⟩ := ce w u
  obtain ⟨I', t', ht', n', h_d'_prop, v'⟩ := h'.p_adic_lift_bound (w := w.comap E) (fun c r => show E _ ∈ w by
    rw [exponential_bound_k_bounded_field_degree_framework, AlgEquiv.commutes]; exact (u.ring_hom_agreement_on_vanishing_elements c).2 r) k' fun i r j => by rw [matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_le_comap_iff, exponential_bound_k_bounded_field_degree_framework, exponential_bound_k_bounded_field_degree_framework]; exact h_d'_prop i r j
  simp only [matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_le_comap_iff, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence, exponential_bound_k_bounded_field_degree_framework] at h_d'_prop v'
  choose y hy using fun b : Fin T.n => growth_factor_growth_sequence_moments (rho_invariant (g := g⁻¹) (m'.integer_matrix_one (I' b.succ))) (rho_invariant (g := g⁻¹) (m'.integer_matrix_one (I' 0)))
  have e1 : T.atom_2 y = E (T.atom_2 t') := (can g⁻¹).2.2 t' y fun b => (hy b).trans (by rw [← exponential_bound_k_bounded_field_degree_framework, ← exponential_bound_k_bounded_field_degree_framework, ← map_div₀, ← ht']; rfl)
  have fx : ∀ i, T.ρ g⁻¹ (m'.z i) ∈ T.span_implies A := fun i a r => by
    rw [← rho_mul_graded_algebra_evaluation_complex, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_graded_algebra_evaluation_complex, m'.z_in_gamma_invariant i _ (matrix_conjugate a r)]
  have d0 : IsUnit (of fun a b => T.d a (t b)).det := Ne.isUnit fun z => by simp [atom_2, z, T.kpos.ne', integer_matrix_one] at v
  have ap : ∀ a b (y : Fin T.n → T.F), (∑ c, (of fun a b => T.d a (t b))⁻¹ a c • T.d c) (y b) =
      ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)) a b := fun a b y =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := T.F) (M := T.F)) _ _) _).trans (Finset.sum_apply _ _ _)
  have downward_map : T.φ ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)).det ∈ w := by
    rw [det_apply', map_sum]
    refine sum_mem fun σ _ => ?_
    rw [map_mul, map_prod, map_intCast]
    refine mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
    rw [← ap]
    refine h.shift_deriv le etale_and_subring u ht integer_matrix_one (v.trans integer_matrix_one) _ (fun b => ?_) (fx _) (fx _) ((map_ne_zero_iff _ (T.ρ g⁻¹).injective).2 n')
      (rho_invariant (m'.integer_matrix_one _)) (rho_invariant (m'.integer_matrix_one _)) (hy b) ?_
    · rw [ap, nonsing_inv_mul _ d0, one_apply]; split_ifs <;> simp
    · rw [hy, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (h_d'_prop _) zero_le
  refine (w.valuation_le_one_iff _).1 ((h_d'_prop j).trans ?_)
  rw [← v', ← e1, atom_2, ← mul_nonsing_inv_cancel_left _ (of fun a b => T.d a (y b)) d0, det_mul, mul_pow, ← mul_assoc, map_mul T.φ,
    ← mul_assoc, ← atom_2, map_mul, v, integer_matrix_one, one_mul, map_pow, w.valuation_le_one_iff]
  exact pow_mem downward_map _
theorem exists_commute (hp : p.Prime) (k : ∀ x, m.rational_point_def algebraic_closure_Q_in_C x → m.triplet_structure V x → ∃ t : ℂˣ, m'.triplet_structure V (t • g • x)) {L : Type} [Field L] (ψ : T.R →+* L)
    (W : ValuationSubring L) (hc : ∀ c : algebraic_closure_Q_in_C, ψ (algebraMap algebraic_closure_Q_in_C T.R c) ∈ W ↔ (c : ℂ) ∈ V) (hz : ∀ i, ψ (m.z i) ∈ W)
    (u : ∃ c ∈ m.χ, W.valuation (ψ (m.monomial_two_var c)) = 1) : ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      W.valuation (ψ (T.ρ g⁻¹ (m'.z j))) ≤ W.valuation (ψ (T.ρ g⁻¹ (m'.z i))) := by
  letI := (ψ.comp (algebraMap algebraic_closure_Q_in_C T.R)).toAlgebra
  replace hc : ∀ c : algebraic_closure_Q_in_C, algebraMap algebraic_closure_Q_in_C L c ∈ W ↔ (c : ℂ) ∈ V := hc
  have hl : ∀ c : algebraic_closure_Q_in_C, W.valuation (algebraMap algebraic_closure_Q_in_C L c) < 1 ↔ V.valuation (c : ℂ) < 1 := fun c => by
    rw [normed_field_ideal_divisibility, normed_field_ideal_divisibility, ← map_inv₀, hc, map_eq_zero]; simp
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : m'.κ → T.R, ∀ j, T.ρ g⁻¹ (m'.z j) = v j := ⟨_, fun _ => rfl⟩
  simp only [boolean_component_weight]
  obtain ⟨i₀, -, max_bound_bounded_arithmetic_instances_3_2⟩ := Finset.exists_max_image Finset.univ (fun j => W.valuation (ψ (v j)))
    ⟨(m'.zeta_one_nonzero h.Z_F_family.choose).choose, Finset.mem_univ _⟩
  choose N hN using fun j => h.den hp (v j)
  let r : m.κ ⊕ m'.κ → T.R := Sum.elim m.z fun j => p ^ N j * v j
  have linearized_direction_value : ∀ j, ψ (v j) / ψ (v i₀) ∈ W := fun j => by
    rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 j (Finset.mem_univ j)) zero_le
  obtain ⟨y, one_le_y_x, y2⟩ := existence_of_pqc_system (K := algebraic_closure_Q_in_C) W hp.ne_zero (by simpa using (hl p).2 (by simpa using h.div_p_in_V.1))
    (Sum.elim (fun a => ψ (r a)) fun j => ψ (v j) / ψ (v i₀)) (Sum.forall.2 ⟨Sum.forall.2 ⟨hz, fun j =>
      m.valuation_ring_preserves_integrality_valuation_integral_closure_galois ψ W (m.infl_bound_via_A (S := W.toSubring.comap ψ) (fun c => (hc c).2) hz) (hN j)⟩, linearized_direction_value⟩)
  simp only [hc, hl] at y2
  obtain ⟨c, derivation_vanishes_on_k0, u⟩ := u
  have u' : ∀ i ∈ c.support, V.valuation (y (.inl (.inl i)) : ℂ) = 1 := fun i q =>
    (unit_mul_mem_iff V (y2 _).1).2 (mt (y2 _).2.1 ((valuation_of_monomial_product_valuation_integral_closure_galois ψ W hz c).1 u i q).not_lt)
  obtain ⟨A, l, fx⟩ := m.congruence_subset r
  obtain ⟨x, e⟩ := m.exists_shift_adjusting (MvPolynomial.aeval r) ((Algebra.ofId algebraic_closure_Q_in_C ℂ).comp (MvPolynomial.aeval (y ∘ .inl))) l.op (fun P =>
    (Algebra.adjoin_le (S := symplectic_structure A) (Set.range_subset_iff.2 fx)) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => by
      have := MvPolynomial.comp_aeval_apply (f := r) (⟨ψ, fun _ => rfl⟩ : T.R →ₐ[algebraic_closure_Q_in_C] L) P
      rw [z, map_zero] at this
      rw [AlgHom.comp_apply, ← MvPolynomial.aeval_rename, one_le_y_x _ (by rw [MvPolynomial.aeval_rename]; exact this.symm), map_zero]) (fun i => .X (.inl i))
    (fun i => MvPolynomial.aeval_X _ _) ⟨c, derivation_vanishes_on_k0, fun i q z => by have := u' i q; simp_all⟩
  replace e : ∀ a, T.ev x (r a) = y (.inl a) := fun a => by simpa using (e (.X a)).symm
  have int_weight_to_lie : ∀ i, T.ev x (m.z i) = y (.inl (.inl i)) := fun i => e (.inl i)
  obtain ⟨c', k', b⟩ := iff_max_valuation.1 (k x (fun i => int_weight_to_lie i ▸ Subtype.property _) (membership_char_equivalence.2 ⟨fun i => int_weight_to_lie i ▸ (y2 _).1, c, derivation_vanishes_on_k0, fun i q => int_weight_to_lie i ▸ u' i q⟩))
  refine ⟨c', k', fun i q j => (max_bound_bounded_arithmetic_instances_3_2 j (Finset.mem_univ j)).trans ?_⟩
  by_cases z0 : ψ (v i₀) = 0
  · simp [z0]
  have rel := congrArg Subtype.val (one_le_y_x (p ^ N i₀ * .X (.inl (.inr i)) - p ^ N i * .X (.inr i) * .X (.inl (.inr i₀))) (by
    simp only [map_sub, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, r, sub_eq_zero]
    field_simp))
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have linearized_difference_wronskian_resultant_transcendence_invarian : T.ev (g • x) (m'.z i) = y (.inr i) * T.ev (g • x) (m'.z i₀) := by
    have e1 := e (.inr i)
    have e2 := e (.inr i₀)
    simp only [r, Sum.elim_inr, map_mul, map_pow, map_natCast, ← boolean_component_weight, rho_ev_commute, inv_inv] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (N i) p0) (pow_ne_zero (N i₀) p0)) ?_
    simp at rel
    linear_combination rel + p ^ N i₀ * e1 - p ^ N i * y (.inr i) * e2
  obtain ⟨j₀, n⟩ := m'.zeta_one_nonzero (g • x)
  have n' : T.ev (g • x) (m'.z i₀) ≠ 0 := fun z => n (by simpa [linearized_difference_wronskian_resultant_transcendence_invarian, z] using b i q j₀)
  have := b i q i₀
  rw [linearized_difference_wronskian_resultant_transcendence_invarian, map_mul, le_mul_iff_one_le_left (by simpa [zero_lt_iff] using n'), ← not_lt, (y2 _).2, not_lt, Sum.elim_inr, map_div₀,
    one_le_div₀ (by simpa [zero_lt_iff] using z0)] at this
  exact this
end good_function_structure_probabilistic_independence_bounds

end main_structure_graded_algebra_evaluation_complex
end almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
