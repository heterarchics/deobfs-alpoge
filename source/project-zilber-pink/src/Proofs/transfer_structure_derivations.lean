import Proofs.good_element_valuation_bound
import Proofs.finite_integral_closure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation MvPowerSeries IsLocalRing
open scoped Classical
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {y : T.X} {p : ℕ} {I : separating_model_data m} {τ : root_system_parameters T} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
  {φ : κ →+* κ} {Φ : fixed_weight_structure T} {t t' : m.A V ⊤ →+* analytic_path_structure T (real_inner_product_compatibility V)}

variable (m) in
def matrix_to_complex (w : height_pi_product V) : m.A V ⊤ := ⟨_, m.coeq_mem_span (c := w.1) w.2⟩
theorem height_range_card {Ω : Type} [CommRing Ω] [Algebra (real_inner_product_compatibility V) Ω] (β : m.A V ⊤ →+* Ω) (h : ∀ w, β (matrix_to_complex m w) = algebraMap _ Ω (residue _ w)) (c : Ω) :
    c ∈ Algebra.adjoin (real_inner_product_compatibility V) (.range fun i => β (one_point_measure_def m V i)) ↔ ∃ a, β a = c := by
  refine ⟨fun q => Algebra.adjoin_le (S := ⟨β.range.toSubsemiring, fun r => (residue_surjective r).elim fun w e =>
    ⟨_, (h w).trans (congrArg _ e)⟩⟩) (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩) q, ?_⟩
  rintro ⟨a, rfl⟩
  obtain ⟨b, q, e⟩ := m.infl_bound_via_A (S := ((Algebra.adjoin (real_inner_product_compatibility V) (.range fun i => β (one_point_measure_def m V i))).toSubring.comap β).map (m.A V ⊤).subtype)
    (fun c o => ⟨matrix_to_complex m ⟨c, o⟩, show β _ ∈ Algebra.adjoin _ _ from (h _).symm ▸ Subalgebra.algebraMap_mem _ _, rfl⟩)
    (fun i => ⟨one_point_measure_def m V i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ q
variable (τ r φ Φ t t') in
structure transfer_structure_transfer_structure_and_integral_closure : Prop where
  co : ∀ a μ, coeff μ (t a) = truncated_composition_in_kernel V (coeff μ (τ a.1)) ∧ coeff μ (t' a) = truncated_composition_in_kernel V (coeff μ (τ (Φ a.1)))
  tau_f_in_valuation_ring : ∀ a : m.A V ⊤, τ a.1 ∈ forall_D_c_t_R V _ ∧ τ (Φ a.1) ∈ forall_D_c_t_R V _
  ker : ∀ a, r a = 0 ↔ t a = 0
  rel : ∀ a b c d, φ (r a) * r b = φ (r c) * r d ↔ t' a * t b = t' c * t d
  int : ∀ a, IsIntegral (m.A V ⊤) (Φ.symm a.1) → (φ.comp r).IsIntegralElem (r a)
theorem gcd_in_span_bound (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (existence_of_torsion_free_subalgebra : coefficient_integrality_and_semilinear) (G : hypothesis_structure_nonzero_weights m V p) (R : divisibility_structure r) (c : bounded_spectrum_degree m V y I τ) (q : m.rational_point_def algebraic_closure_Q_in_C y) (k : ultraproduct_valuation_hierarchy Φ r r φ τ) :
    ∃ t t', transfer_structure_transfer_structure_and_integral_closure τ r φ Φ t t' := by
  have i := (nat_log_eval T m V p G y).2 I τ c
  let o := ((τ : T.R →+* analytic_path_structure T ℂ).comp (m.A V ⊤).subtype).codRestrict (forall_D_c_t_R V _) fun a => tau_f_in_valuation_ring existence_of_torsion_free_subalgebra G c q (i a).1
  let ψ : T.R →+* analytic_path_structure T ℂ := (τ : T.R →+* analytic_path_structure T ℂ).comp (Φ : T.R →+* T.R)
  let o' := (ψ.comp (m.A V ⊤).subtype).codRestrict (forall_D_c_t_R V _) fun a => tau_f_in_valuation_ring existence_of_torsion_free_subalgebra G c q (k a).1
  have z : ∀ a, r a = 0 ↔ real_span_lie (o a) = 0 := fun a => (R.1 a).trans ((i a).2.symm.trans (mapped_series_eq_zero_iff (o a)).symm)
  have j := IsFractionRing.injective (analytic_path_structure T (real_inner_product_compatibility V)) (FractionRing (analytic_path_structure T (real_inner_product_compatibility V)))
  generalize algebraMap (analytic_path_structure T (real_inner_product_compatibility V)) (FractionRing (analytic_path_structure T (real_inner_product_compatibility V))) = ι at j
  obtain ⟨θ, e⟩ := pair_shift r R.2 (ι.comp (real_span_lie.comp o)) fun a => (z a).trans (map_eq_zero_iff ι j).symm
  have e' : ∀ a, θ (φ (r a)) = ι.comp (real_span_lie.comp o') a := fun a => (uniform_ratio_holds R (φ (r a))).elim fun b ⟨d, n, u⟩ =>
    mul_right_cancel₀ ((map_ne_zero θ).2 n) (by
      have := (mapped_series_eq_zero_iff (o' a * o d - o b)).2 (show theta_function_properties_trace_identities_and_valuation_bounds V (τ (Φ a.1) * τ d.1 - τ b.1) by
        simpa only [map_sub, map_mul] using (k a).2 b d u)
      rw [map_sub, map_mul, sub_eq_zero] at this
      rw [← map_mul, u, e, e]
      exact (congrArg ι this.symm).trans (map_mul ι _ _))
  refine ⟨real_span_lie.comp o, real_span_lie.comp o', fun a μ => ⟨coeff_map_eq_valued_coeff _ μ, coeff_map_eq_valued_coeff _ μ⟩, fun a => ⟨(o a).2, (o' a).2⟩, z, fun a b c d => by
    rw [← θ.injective.eq_iff, ← j.eq_iff, map_mul, map_mul, map_mul, map_mul, e, e, e', e']; rfl,
    fun a ⟨P, u, v⟩ => ⟨P, u, θ.injective ?_⟩⟩
  rw [Polynomial.hom_eval₂, e, show θ.comp (φ.comp r) = (ι.comp real_span_lie).comp o' from RingHom.ext e', map_zero]
  refine (Polynomial.hom_eval₂ P o' (ι.comp real_span_lie) (o a)).symm.trans ((congrArg _ (Subtype.ext ((Polynomial.hom_eval₂ P o' (forall_D_c_t_R V _).subtype
    (o a)).trans ?_))).trans (map_zero _))
  have := (Polynomial.hom_eval₂ P _ ψ _).symm.trans ((congrArg ψ v).trans (map_zero ψ))
  rwa [show ψ (Φ.symm a.1) = τ a.1 from congrArg τ (Φ.apply_symm_apply _)] at this
theorem transfer_structure_transfer_structure_and_integral_closure.base_case_zero_index (h : transfer_structure_transfer_structure_and_integral_closure τ r φ Φ t t') {a : m.A V ⊤} {H} (e : τ a.1 = map (eval_nonvanishing V) H) : t a = map (residue _) H :=
  MvPowerSeries.ext fun μ => (h.co a μ).1.trans ((congrArg (truncated_composition_in_kernel V <| coeff μ ·) e).trans (residue_map_agrees_on_valuation_ring _))
theorem transfer_structure_transfer_structure_and_integral_closure.cons_bit (h : transfer_structure_transfer_structure_and_integral_closure τ r φ Φ t t') (w : height_pi_product V) : t (matrix_to_complex m w) = C (residue _ w) :=
  (h.base_case_zero_index (H := C w) ((τ.commutes w.1).trans (map_C (eval_nonvanishing V) w).symm)).trans (map_C _ _)
theorem transfer_structure_transfer_structure_and_integral_closure.prod_pow_units (h : transfer_structure_transfer_structure_and_integral_closure τ r φ Φ t t') (c : bounded_spectrum_degree m V y I τ) (q : m.rational_point_def algebraic_closure_Q_in_C y) (b) : ∃ a, t (one_point_measure_def m V (I b)) = C a + X b :=
  (ev_f_in_range q (c.1.1 (I b))).elim fun w e => ⟨_, (h.base_case_zero_index (H := C w + X b) ((c.2.2.2 b).trans (by rw [map_add, map_C, map_X, e]))).trans
    (by rw [map_add, map_C, map_X])⟩
theorem transfer_structure_transfer_structure_and_integral_closure.shift_deriv (h : transfer_structure_transfer_structure_and_integral_closure τ r φ Φ t t') (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V y I τ) (q : m.rational_point_def algebraic_closure_Q_in_C y) (δ : m.A V ⊤ →+ real_inner_product_compatibility V)
    (l : ∀ f g, δ (f * g) = constantCoeff (t f) * δ g + constantCoeff (t g) * δ f) (z : ∀ w, δ (matrix_to_complex m w) = 0) (f : m.A V ⊤) :
    δ f = ∑ b, δ (one_point_measure_def m V (I b)) * coeff (.single b 1) (t f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  let _ := Module.compHom (real_inner_product_compatibility V) (constantCoeff.comp t)
  obtain ⟨N, s⟩ := (mu_applied_to_base T m V p G d e I (real_inner_product_compatibility V)).2 (.mk' (fun f => δ f - ∑ b, δ (one_point_measure_def m V (I b)) * coeff (.single b 1) (t f)) fun f g => by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) (fun f g => by
      change _ = constantCoeff (t f) * _ + constantCoeff (t g) * _
      simp only [AddMonoidHom.mk'_apply, l, map_mul, main_result_step_two, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum]
      ring) (by
      rintro ⟨_, k⟩ (⟨w, ⟨o, -⟩, rfl⟩ | ⟨b, rfl⟩)
      · change δ (matrix_to_complex m ⟨w, o⟩) - ∑ b, _ * coeff _ (t (matrix_to_complex m ⟨w, o⟩)) = 0
        simp [z, h.cons_bit, coeff_C]
      · change δ (one_point_measure_def m V (I b)) - ∑ b', _ * coeff _ (t (one_point_measure_def m V (I b))) = 0
        obtain ⟨a, o⟩ := h.prod_pow_units c q b
        simp only [o, embed_inr_to_complex]
        simp) f ⟨_, monomial_element_in_adic_topology G d I⟩ rfl
  refine sub_eq_zero.1 ((mul_eq_zero.1 (show constantCoeff (t (_ ^ N)) * (_ - _) = 0 from s)).resolve_left ?_)
  rw [map_pow, map_pow]
  exact pow_ne_zero N fun o => u.not_lt (c.2.2.1 _ ▸ (reduction_eq_zero_iff (mem_power_series_valuation_subring_iff.1 (h.tau_f_in_valuation_ring _).1 0)).1 ((h.co _ 0).1.symm.trans o))
theorem transfer_structure_transfer_structure_and_integral_closure.at_4 (h : transfer_structure_transfer_structure_and_integral_closure τ r φ Φ t t') (G : hypothesis_structure_nonzero_weights m V p) (R : divisibility_structure r) (c : bounded_spectrum_degree m V y I τ) (q : m.rational_point_def algebraic_closure_Q_in_C y) (a : m.A V ⊤) :
    ∃ e d, constantCoeff (t e) ≠ 0 ∧ t' a * t e = t' 1 * t d := by
  have g := height_range_card t h.cons_bit
  have := Algebra.FiniteType.adjoin_of_finite (R := real_inner_product_compatibility V) (Set.finite_range fun i => t (one_point_measure_def m V i))
  have := Algebra.FiniteType.isNoetherianRing (real_inner_product_compatibility V) (Algebra.adjoin (real_inner_product_compatibility V) (.range fun i => t (one_point_measure_def m V i)))
  obtain ⟨b, d, n, u⟩ := uniform_ratio_holds R (φ (r a))
  obtain ⟨e, e1, e2, g_inverse_lipschitz⟩ := noetherian_subalgebra_unit_coefficient_existence (F := t' a) _ (fun b => (h.prod_pow_units c q b).elim fun s o => eq_sub_of_add_eq' o.symm ▸
    sub_mem ((g _).2 ⟨_, rfl⟩) (Subalgebra.algebraMap_mem _ s)) (fun μ l z f o => by
      obtain ⟨f, rfl⟩ := (g f).1 o
      have k : ∀ s, μ (C s) = 0 := fun s => by
        rw [← mul_one (C s), ← smul_eq_C_mul, map_smul, show μ 1 = 0 by simpa using l 1 (one_mem _) 1 (one_mem _), smul_zero]
      exact (h.shift_deriv G c q (μ.toAddMonoidHom.comp t) (fun f f' => (congrArg μ (map_mul t f f')).trans (l _ ((g _).2 ⟨_, rfl⟩) _ ((g _).2 ⟨_, rfl⟩)))
        (fun w => (congrArg μ (h.cons_bit w)).trans (k _)) f).trans (Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left ((h.prod_pow_units c q b).elim
          fun s o => (congrArg μ o).trans (by rw [map_add, k, z, add_zero])) _)) ((g _).2 ⟨d, rfl⟩) (mt (h.ker d).2 n)
    ((g _).2 ⟨b, by simpa [mul_comm] using ((h.rel a d 1 b).1 (by simpa using u)).symm⟩)
  obtain ⟨e, rfl⟩ := (g _).1 e1
  obtain ⟨d, o⟩ := (g _).1 g_inverse_lipschitz
  exact ⟨e, d, e2, by rw [map_one, one_mul, o, mul_comm]⟩

theorem main_transfer_conclusion (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (existence_of_torsion_free_subalgebra : coefficient_integrality_and_semilinear) (etale_and_subring : subgroup_homomorphism_uniqueness) (eg : finite_set_extension_valuation_frobenius_approximation) (combine_tori : main_implication_statement_valuation_frobenius_approximation) (nm : derivations_valuations_frobenius.m_def_14) : convergence_or_escape_condition_transfer_structure_and_integral_closure := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' x s δ Φ φ Δ theta_specialization scaling_factor_existence iterate_f_bound le galois_span
  refine or_iff_not_imp_left.2 fun nd => ?_
  have pt := theta_specialization.fix.1
  obtain ⟨I, τ, c⟩ := (nat_log_eval T m V p G x).1 pt
  obtain ⟨j, f, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ : ∃ j, ∃ f ∈ m.B V ⊥, T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧ (∀ y I τ, bounded_spectrum_degree m V y I τ → lifting_data_pade_approximation_main V (τ f)) ∧ divisibility_at_point V Δ x f ∧
      ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1 :=
    by_contra fun n => nd (combine_tori T m V p G Δ x I τ iterate_f_bound c fun j f a b d e => by_contra fun o => n ⟨j, f, a, b, d, e, o⟩)
  obtain ⟨i, ja⟩ := witt_jacobian_matrix G theta_specialization c f2 (l_fixes_vector_c _ _ _ c) (by simpa using bracket_mul_vec_commute_phi 1 (one_mem _) 1 (map_one _)) bracket_c_a_zero
  have pf := theta_specialization.pf i
  have fx := (theta_specialization.fix.2 i).1
  have galois_span := galois_span i
  refine ⟨i, ?_⟩
  generalize δ i = g, s i = s, Φ i = Φ, φ i = φ at pf fx galois_span ja ⊢
  have := Fact.mk G.1
  obtain ⟨_, _, _, -, h_mu_property⟩ := G.2
  obtain ⟨_, _⟩ := residue_field_char_p_transfer_structure_and_integral_closure h_mu_property.div_p_in_V.1
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) (real_inner_product_compatibility V)).injective p
  let un : (height_pi_product V)ˣ →* ℂˣ := Units.map (eval_nonvanishing V)
  have coprime_integer_valuation_unit : ∀ t, V.valuation (un t).1 = 1 := fun t => ((V.valuation_le_one_iff _).2 t.1.2).eq_of_not_lt
    (mt (residue_zero_iff_valuation_lt_one_etale_ring_hom t.1).2 (t.isUnit.map (residue _)).ne_zero)
  have int_weight_to_lie : ∀ t y i, T.ev (un t • y) (m.z i) = eval_nonvanishing V t.1 * T.ev y (m.z i) := fun t y i => (m.integer_matrix_one i _ y).trans (congrArg (· * _) (pow_one _))
  have P : ∀ t, ∀ η ∈ Δ, m.triplet_structure V (un t • η • x) ∧ m.rational_point_def algebraic_closure_Q_in_C (un t • η • x) := fun t η a =>
    ⟨homogeneous_in_weights (coprime_integer_valuation_unit t) (((iterate_f_bound η a).1.2 x).2 pt), fun i => (int_weight_to_lie t _ i).symm ▸ mul_mem t.1.1.2 (is_rat_int_smul scaling_factor_existence η i)⟩
  have gy : ∀ t η, s • g • un t • η • x = un t • (g * η * g⁻¹) • x := fun t η => by rw [T.mapped_G_satisfies_condition, smul_comm, conj_frame_map_up_to_sign fx]
  choose E hE using fun t η a => basis_matrices ((T.ev (un t • η • x) : T.R →+* ℂ).comp (integralClosure (m.A V ⊤) T.R).val.toRingHom)
    fun f => ev_f_in_range (P t η a).2 (m.valuation_ring_preserves_integrality_valuation_integral_closure_galois _ V (m.ev_preserves_valuation_on_integral_closure (P t η a).1.1) f.2)
  let 𝒢 := {a : (height_pi_product V)ˣ × T.G // a.2 ∈ Δ ∧ g * a.2 * g⁻¹ ∈ Δ}
  obtain ⟨α, hα⟩ : ∃ α : m.A V ⊤ →+* 𝒢 → real_inner_product_compatibility V, ∀ b a, α b a = truncated_composition_in_kernel V (T.ev (un a.1.1 • a.1.2 • x) b.1) :=
    ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.1).comp (algebraMap _ _), fun _ _ => hE _ _ _ _⟩
  obtain ⟨β, hβ, it⟩ : ∃ β : m.A V ⊤ →+* 𝒢 → real_inner_product_compatibility V, (∀ b a, β b a = truncated_composition_in_kernel V (T.ev (un a.1.1 • (g * a.1.2 * g⁻¹) • x) b.1)) ∧
      ∀ i, β.IsIntegralElem (α (one_point_measure_def m V i)) := ⟨(RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2).comp (algebraMap _ _), fun _ _ => hE _ _ _ _,
    fun i => by
      convert RingHom.IsIntegralElem.map (integralClosure.isIntegral ⟨_, pf.int i⟩) (RingHom.pi fun a : 𝒢 => E a.1.1 _ a.2.2) using 1
      exact funext fun a => (hα _ a).trans ((hE _ _ _ _).trans (congrArg (truncated_composition_in_kernel V) (show T.ev _ (Φ.symm _) = _ by
        rw [← gy, ← pf.pb, Φ.apply_symm_apply]; rfl))).symm⟩
  have action_preserves_C : ∀ w, α (matrix_to_complex m w) = algebraMap _ _ (residue _ w) := fun w => funext fun a =>
    (hα _ a).trans ((congrArg (truncated_composition_in_kernel V) (AlgHom.commutes _ _)).trans (residue_map_agrees_on_valuation_ring w))
  have submonoid_element_is_nonsingular := height_range_card α action_preserves_C
  have bool_flag_fin4 := height_range_card β fun w => funext fun a => (hβ _ a).trans ((congrArg (truncated_composition_in_kernel V) (AlgHom.commutes _ _)).trans (residue_map_agrees_on_valuation_ring w))
  have span_inclusion : ∀ t, ∀ η ∈ Δ, ∀ t' i, truncated_composition_in_kernel V (T.ev (un (t' * t) • η • x) (m.z i)) = residue _ t'.1 * truncated_composition_in_kernel V (T.ev (un t • η • x) (m.z i)) :=
    fun t η a t' i => (ev_f_in_range (P t η a).2 ((P t η a).1.1 i)).elim fun w e => by rw [map_mul, mul_smul, int_weight_to_lie, ← e, ← map_mul, residue_map_agrees_on_valuation_ring, residue_map_agrees_on_valuation_ring, map_mul]
  have choose_approximation_element_filtration_pair_tov_chain : ∀ t η, ∀ γ ∈ m.Γ, ∀ b : m.A V ⊤, T.ev (un t • (γ * η) • x) b.1 = T.ev (un t • η • x) b.1 := fun t η γ a b => by
    rw [mul_smul, ← T.mapped_G_satisfies_condition, ev_invariant_under_A a (m.integral_closure_K_mem_Galois b.2)]
  have D : ∀ a : 𝒢, ∃ I τ t t', bounded_spectrum_degree m V (un a.1.1 • a.1.2 • x) I τ ∧ transfer_structure_transfer_structure_and_integral_closure τ r φ Φ t t' ∧
      ∀ b, constantCoeff (t b) = α b a ∧ constantCoeff (t' b) = β b a := fun a => by
    obtain ⟨I, τ, c⟩ := (nat_log_eval T m V p G _).1 (P a.1.1 _ a.2.1).1
    obtain ⟨t, t', d⟩ := gcd_in_span_bound nat_log_eval existence_of_torsion_free_subalgebra G R c (P _ _ a.2.1).2 (ring_hom_compatibility_transfer_structure_and_integral_closure pf c ((gy _ _).symm ▸ (P _ _ a.2.2).1))
    exact ⟨I, τ, t, t', c, d, fun b => ⟨(d.co b 0).1.trans ((congrArg (truncated_composition_in_kernel V) (c.2.2.1 _)).trans (hα b a).symm),
      (d.co b 0).2.trans ((congrArg (truncated_composition_in_kernel V) ((c.2.2.1 _).trans ((pf.pb _ _).trans (by rw [gy])))).trans (hβ b a).symm)⟩⟩
  have tr : ∀ a b c d, φ (r a) * r b = φ (r c) * r d → β a * α b = β c * α d := fun a b c d e => funext fun y => by
    obtain ⟨_, _, t, t', -, h, k⟩ := D y
    simpa only [map_mul, k, Pi.mul_apply] using congrArg constantCoeff ((h.rel a b c d).1 e)
  obtain ⟨C, hC⟩ : ∃ C, C = Algebra.adjoin (real_inner_product_compatibility V) (.range fun i => β (one_point_measure_def m V i)) := ⟨_, rfl⟩
  rw [← hC] at bool_flag_fin4
  have bounded_integrality_implies_subring : ∀ i, IsIntegral C (α (one_point_measure_def m V i)) := fun i => (it i).elim fun Q q =>
    ⟨Q.map (β.codRestrict C fun a => (bool_flag_fin4 _).2 ⟨a, rfl⟩), q.1.map _, (Polynomial.eval₂_map _ _ _).trans q.2⟩
  have : Algebra.FiniteType (real_inner_product_compatibility V) C := hC ▸ Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have := Algebra.FiniteType.isNoetherianRing (real_inner_product_compatibility V) C
  have max_distance : ∀ (a : 𝒢) i, ∃ e ∈ C, e a ≠ 0 ∧ e * α (one_point_measure_def m V i) ^ p ∈ C := fun a i => by
    obtain ⟨_, _, t, t', -, h, -⟩ := D a
    obtain ⟨b, e⟩ := pf.ins.1 (r (one_point_measure_def m V i))
    obtain ⟨I', _, -, ⟨d, d1, d2⟩, -⟩ := (nat_log_eval T m V p G _).1 (P a.1.1 _ a.2.2).1
    obtain ⟨Q, q_bracket_bound, pm_identity⟩ : r.IsIntegralElem b := RingHom.IsIntegralElem.of_map φ.injective
      (e ▸ @IsIntegral.pow _ _ _ _ (φ.comp r).toAlgebra _ (h.int _ (pf.int i)) p)
    obtain ⟨N, u, o⟩ := nm T m m' V p κ κ' r r' G G' R R' d d1 I' ⟨_, monomial_element_in_adic_topology G d I'⟩ rfl b fun O o _ _ =>
      (IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O b from ⟨Q.map (r.codRestrict O o), q_bracket_bound.map _,
        (Polynomial.eval₂_map _ _ _).trans pm_identity⟩)).elim fun w e => e ▸ w.2
    refine ⟨β (⟨_, monomial_element_in_adic_topology G d I'⟩ ^ (N + 1)), (bool_flag_fin4 _).2 ⟨_, rfl⟩, ?_, (bool_flag_fin4 _).2 ⟨u, ?_⟩⟩
    · rw [map_pow]
      exact pow_ne_zero _ fun z => d2.not_lt ((reduction_eq_zero_iff (ev_f_in_range (P _ _ a.2.2).2 ((V.valuation_le_one_iff _).1 d2.le))).1 ((hβ _ a).symm.trans z))
    · rw [← map_pow α, tr _ _ u 1 (by rw [map_one, mul_one, ← o, map_mul, e, map_pow r, map_pow r]), map_one, mul_one]
  have inv_apply_2 : ∀ η (h : η ∈ Δ ∧ g * η * g⁻¹ ∈ Δ) i, ∃ e ∈ C, e (⟨(1, η), h⟩ : 𝒢) ≠ 0 ∧ e * α (one_point_measure_def m V i) ∈ C := fun η h =>
    valuation_integral_basis_existence p C _ (Pi.evalAlgHom (real_inner_product_compatibility V) (fun _ => real_inner_product_compatibility V) (⟨(1, η), h⟩ : 𝒢)) bounded_integrality_implies_subring (max_distance _) fun F μ l u lb z i => by
      obtain ⟨I', τ', t, t', c', d, k⟩ := D ⟨(1, η), h⟩
      have q := (P 1 η h.1).2
      have bound_A_by_F : ∀ b, α b ∈ F := fun b => Algebra.adjoin_le (Set.range_subset_iff.2 u) ((submonoid_element_is_nonsingular _).2 ⟨b, rfl⟩)
      have de : ∀ b, μ (α b) = ∑ n, μ (α (one_point_measure_def m V (I' n))) * coeff (.single n 1) (t b) := d.shift_deriv G c' q (μ.toAddMonoidHom.comp α)
        (fun a b => (congrArg μ (map_mul α a b)).trans ((lb _ (bound_A_by_F a) _ (bound_A_by_F b)).trans (by rw [(k a).1, (k b).1]; rfl)))
        fun w => (congrArg μ (action_preserves_C w)).trans (z _ (C.algebraMap_mem _))
      choose w hw using fun n => residue_surjective (μ (α (one_point_measure_def m V (I' n))))
      obtain ⟨v1, v2⟩ := interpolation_property_and_basis_evaluation c'.2.2 fun n => eval_nonvanishing V (w n)
      have submatrix_2 : ∀ f H, τ' f ∈ forall_D_c_t_R V _ → (∀ ν, coeff ν H = truncated_composition_in_kernel V (coeff ν (τ' f))) → (V.valuation (trace_sequence τ' (fun n => eval_nonvanishing V (w n)) f) < 1 ↔
          ∑ n, μ (α (one_point_measure_def m V (I' n))) * coeff (.single n 1) H = 0) := fun f H ⟨J, e⟩ o => by
        simp only [tau_linear_combination_via_coeff, o, ← e, coeff_map, residue_map_agrees_on_valuation_ring, ← hw, ← map_mul, ← map_sum, residue_zero_iff_valuation_lt_one_etale_ring_hom]
      rw [map_one, one_smul] at c' v1 q
      refine (de _).trans ((submatrix_2 _ _ (d.tau_f_in_valuation_ring (one_point_measure_def m V i)).1 fun ν => (d.co _ ν).1).1 (div_p_in_V nat_log_eval etale_and_subring eg G iterate_f_bound le scaling_factor_existence ⟨f1, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ c pf.pb fx ja h.1 h.2 c' v1
        (fun n => (v2 n).symm ▸ (w n).2) (fun b o n => (submatrix_2 _ _ (d.tau_f_in_valuation_ring ⟨b, o⟩).1 fun ν => (d.co _ ν).1).2 ((de _).symm.trans ?_))
        (fun n => (submatrix_2 _ _ (d.tau_f_in_valuation_ring (one_point_measure_def m V n)).2 fun ν => (d.co _ ν).2).2 ?_) i))
      · rw [show α ⟨b, o⟩ = 0 from funext fun a => (hα _ a).trans ((reduction_eq_zero_iff (ev_f_in_range (P _ _ a.2.1).2 (m.ev_preserves_valuation_on_integral_closure (P _ _ a.2.1).1.1 b o))).2
          (n _ a.2.1 _ (coprime_integer_valuation_unit _))), map_zero]
      · obtain ⟨e, b, e1, e2⟩ := d.at_4 G R c' q (one_point_measure_def m V n)
        have := congrArg μ (tr _ _ _ _ ((d.rel _ _ _ _).2 e2))
        rw [map_one, one_mul] at this e2
        rw [lb _ (l ((bool_flag_fin4 _).2 ⟨_, rfl⟩)) _ (bound_A_by_F e), z _ ((bool_flag_fin4 _).2 ⟨_, rfl⟩), mul_zero, add_zero, de b, de e, ← e2] at this
        simp only [main_result_step_two, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff _), ← Finset.mul_sum] at this
        rw [(k _).2] at this
        exact (mul_eq_zero.1 (left_eq_add.1 this)).resolve_left e1
  obtain ⟨N, n0, h⟩ := box_projection_property (p := p) (u := fun a i => α (one_point_measure_def m V i) a) (u' := fun a i => β (one_point_measure_def m V i) a) hC (Set.Subset.antisymm (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (galois_span _ a.2.1).2
      have e : g * (g⁻¹ * (γ * a.1.2) * g) * g⁻¹ = γ * a.1.2 := by group
      exact ⟨⟨(a.1.1, _), d, e.symm ▸ mul_mem (le b) a.2.1⟩, funext fun i => by simp only [hα, hβ, e, choose_approximation_element_filtration_pair_tov_chain _ _ _ b]⟩) (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨γ, b, d⟩ := (galois_span _ a.2.2).1
      exact ⟨⟨(a.1.1, _), mul_mem (le b) a.2.2, d⟩, funext fun i => by simp only [hα, hβ, choose_approximation_element_filtration_pair_tov_chain _ _ _ b]⟩)) (fun t z a => by
      obtain ⟨w, rfl⟩ := residue_surjective t
      obtain ⟨w, rfl⟩ := (residue_ne_zero_iff_isUnit w).1 z
      exact ⟨⟨(w * a.1.1, a.1.2), a.2⟩, funext fun i => (hα _ _).trans ((span_inclusion _ _ a.2.1 w i).trans (congrArg (_ * ·) (hα (one_point_measure_def m V i) a).symm)),
        funext fun i => (hβ _ _).trans ((span_inclusion _ _ a.2.2 w i).trans (congrArg (_ * ·) (hβ (one_point_measure_def m V i) a).symm))⟩) bounded_integrality_implies_subring
    fun a => ⟨⟨(1, a.1.2), a.2⟩, residue _ a.1.1⁻¹.1, (a.1.1⁻¹.isUnit.map (residue _)).ne_zero, funext fun i => (hβ _ _).trans
      ((inv_mul_cancel a.1.1 ▸ span_inclusion _ _ a.2.2 a.1.1⁻¹ i).trans (congrArg (_ * ·) (hβ (one_point_measure_def m V i) a).symm)), inv_apply_2 _ a.2⟩
  refine ⟨N, n0, fun η a k => ⟨((iterate_f_bound _ (k N).1).1.2 x).2 pt, ((iterate_f_bound _ (k 0).1).1.2 x).2 pt, fun b q => ?_⟩⟩
  have := h (fun n => ⟨(1, a n * η n), mul_mem (le (k n).2.1) (k n).1, (k n).2.2 ▸ (k (n + 1)).1⟩) fun n => funext fun i => by
    simp only [hα, hβ, choose_approximation_element_filtration_pair_tov_chain _ _ _ (k _).2.1, (k n).2.2]
  have q' := h_mu_property.action_preserves_membership (m.mem_B_iff_mem_Galois_and_integral.1 q).1 (m.mem_B_iff_mem_Galois_and_integral.1 q).2
  have := (hα _ _).symm.trans ((Algebra.adjoin_le (S := AlgHom.equalizer (Pi.evalAlgHom (real_inner_product_compatibility V) (fun _ => real_inner_product_compatibility V) _)
    (Pi.evalAlgHom (real_inner_product_compatibility V) (fun _ => real_inner_product_compatibility V) _)) (Set.range_subset_iff.2 (congrFun this)) ((submonoid_element_is_nonsingular _).2 ⟨⟨b, q'⟩, rfl⟩)).trans (hα _ _))
  simp only [map_one, one_smul, mul_smul, ev_invariant_under_A (k _).2.1 (m.mem_B_iff_mem_Galois_and_integral.1 q).1] at this
  exact (rel_implies (ev_f_in_range (is_rat_int_smul scaling_factor_existence _) (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation (((iterate_f_bound _ (k N).1).1.2 x).2 pt).1 q))
    (ev_f_in_range (is_rat_int_smul scaling_factor_existence _) (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation (((iterate_f_bound _ (k 0).1).1.2 x).2 pt).1 q))).1 this

end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
