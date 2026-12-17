import Proofs.unit_transfer_adic
import Proofs.etale_lift_kernel_control

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Lie (is_good_transform)
open frobenius_lift_framework (graded_structure)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
open PowerSeries (C X constantCoeff)
variable {p n l N : ℕ} {R S A B O T k : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing O] [CommRing T] [Field k]
  {H : graded_structure n l} {μ : Fin l → ℤ} {φ : A →+* A} {G G' Γ g : sq_matrix n A}

theorem factor_through_injective_ring_hom_pade_approximation_main {i : A →+* B} (h : Function.Injective i) (x : R →+* B) (u : ∀ r, x r ∈ i.range) : ∃ x' : R →+* A, i.comp x' = x :=
  let ε := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ q => h (congrArg Subtype.val q), i.rangeRestrict_surjective⟩
  ⟨ε.symm.toRingHom.comp (x.codRestrict _ u), RingHom.ext fun r => congrArg Subtype.val (ε.apply_symm_apply ⟨x r, u r⟩)⟩
theorem ring_hom_comp_pow_commute {ψ} {z : A →+* B} (e : z.comp φ = ψ.comp z) (N : ℕ) : z.comp (φ ^ N) = (ψ ^ N : B →+* B).comp z := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, ← RingHom.comp_assoc, ih, RingHom.comp_assoc, e]; rfl
theorem matrix_construction_map_ring_hom {ψ} {z : A →+* B} (e : z.comp φ = ψ.comp z) : (exponent_q_P φ G Γ N).map z = exponent_q_P ψ (G.map z) (Γ.map z) N := by
  rw [exponent_q_P, Matrix.map_mul]
  refine congrArg₂ _ (congrArg (fun f : A →+* B => Γ.map f) (ring_hom_comp_pow_commute e N)) (N.rec (Matrix.map_one _ (map_zero z) (map_one z)) fun N ih => ?_)
  rw [iterate_map_multiply, iterate_map_multiply, Matrix.map_mul, ← ih]
  exact congrArg (fun f : A →+* B => (iterate_map_multiply φ G N).map f * G.map z) e
theorem iterated_mul_decomposition (h : commutes_with_all_tovs φ G G' g) : exponent_q_P φ G (Γ * g) N = exponent_q_P φ G' Γ N * g := by
  rw [exponent_q_P, exponent_q_P, Matrix.map_mul, mul_assoc, mul_assoc]
  refine congrArg _ (N.rec ((mul_one _).trans (one_mul g).symm) fun N ih => ?_)
  rw [iterate_map_multiply, iterate_map_multiply, mul_assoc, h, ← mul_assoc _ (g.map φ), ← Matrix.map_mul, ← ih, Matrix.map_mul, mul_assoc,
    show φ ^ N.succ = φ.comp (φ ^ N) from pow_succ' φ N]
  rfl
theorem down_lemma (d : filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights H μ A) {f : A →+* B} (i : Function.Injective f) {g : sq_matrix n B} (a : is_good_transform H.L g) (e : Γ.map f = (p : B) ^ N • g) :
    p_adic_field_data p H ⊤ N Γ := by
  refine ⟨fun x => Matrix.map_injective i ?_, ⟨(transpose_relation H.L A)⁻¹ * (Γᵀ * transpose_relation H.L A), Matrix.map_injective i ?_⟩, fun _ _ _ => trivial⟩
  · simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, ← map_ad_map, ← phi_mul_vec_compat, e, smul_mulVec, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc,
      mul_smul_comm, a.2, map_pow, map_natCast]
  · simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, inv_map_ring_hom d.k, transpose_map, e, ring_hom_map_identity_matrix, transpose_smul, smul_mul_assoc,
      mul_smul_comm, transpose_times_L_equals_L_times_inverse (property_z_monotone_in_R a), nonsing_inv_mul_cancel_left _ _ (d.map f).k, mul_nonsing_inv _ (is_unit_det_of_is_unit a.1), smul_smul,
      Matrix.map_one _ (map_zero f) (map_one f), map_pow, map_natCast, two_mul, pow_add, map_mul f]
theorem preserved_under_map_pade_approximation_main (h : index_type_third_coproduct p H μ ⊤ G) (f : A →+* B) : index_type_third_coproduct p H μ ⊤ (G.map f) :=
  let ⟨g, a, e⟩ := h
  ⟨g.map f, map_weight_support_and_adic_conditions_3 a f, by rw [e, Matrix.map_mul, map_weight_support_and_adic_conditions_4]⟩
theorem is_injective_pade_approximation_main : Function.Injective (embed_to_r_vector k) := IsFractionRing.injective _ _
theorem low_degree_small_coeff {f : R →+* LaurentSeries k} (h : ∀ r, f r ∈ (embed_to_r_vector k).range) {v} (u : f.IsIntegralElem v) : v ∈ (embed_to_r_vector k).range := by
  obtain ⟨g, rfl⟩ := factor_through_injective_ring_hom_pade_approximation_main is_injective_pade_approximation_main f h
  exact IsIntegrallyClosed.isIntegral_iff.1 u.of_comp
theorem exists_commute {f : PowerSeries k →+* PowerSeries k} (h : ∀ c, f (C c) = C c) (s) : constantCoeff (f s) = constantCoeff s := by
  have : constantCoeff (f X) = 0 := by_contra fun u => ((PowerSeries.isUnit_iff_constantCoeff.2
    (show IsUnit (constantCoeff (X - C (constantCoeff (f X)))) by simpa using u)).map (constantCoeff.comp f)).ne_zero (by simp [h])
  rw [s.eq_X_mul_shift_add_const]
  simp [h, this]
theorem factorization_through_laurent_series_pade_approximation_main (la : alg_closed_laurent_series_integral_property) [IsAlgClosed k] {φ ψ} {i : O →+* S} (u : compatible_lift_data p φ ψ i) {ρ : O →+* LaurentSeries k} (s : Function.Surjective ρ)
    (z : RingHom.ker ρ = project_onto_lie_g p O) : ∃ (ρ' : S →+* LaurentSeries k) (f : LaurentSeries k →+* LaurentSeries k), Function.Surjective ρ' ∧
      RingHom.ker ρ' = project_onto_lie_g p S ∧ ρ'.comp i = f.comp ρ ∧ (∀ c, f (embed_to_r_vector k (C c)) = embed_to_r_vector k (C c)) ∧
        ∀ v, v ∈ (embed_to_r_vector k).range ↔ (f.comp (embed_to_r_vector k)).IsIntegralElem v := by
  obtain ⟨-, m, -, -, f, f1, f2⟩ := u
  let ε := (Ideal.quotEquivOfEq z.symm).trans (ρ.quotientKerEquivOfSurjective s)
  let := Ideal.Quotient.field (project_onto_lie_g p S)
  let := (f.comp ε.symm.toRingHom).toAlgebra
  have : Algebra.Etale (LaurentSeries k) (S ⧸ project_onto_lie_g p S) := RingHom.Etale.stableUnderComposition _ f (.of_bijective ε.symm.bijective) f1
  have := Algebra.FormallyUnramified.finite_of_free (LaurentSeries k) (S ⧸ project_onto_lie_g p S)
  have := Algebra.FormallyUnramified.isSeparable (LaurentSeries k) (S ⧸ project_onto_lie_g p S)
  obtain ⟨r, r1, r2⟩ := la k (S ⧸ project_onto_lie_g p S)
  refine ⟨r.toRingHom.comp (mk _), r.toRingHom.comp (algebraMap _ _), r.surjective.comp mk_surjective,
    (RingHom.ker_comp_of_injective _ r.injective).trans Ideal.mk_ker, RingHom.ext fun a => congrArg r
      ((DFunLike.congr_fun f2 a).symm.trans (congrArg f (ε.symm_apply_apply (mk _ a)).symm)), r1, fun v => ?_⟩
  obtain ⟨v, rfl⟩ := r.surjective v
  exact (r2 v).trans (RingHom.IsIntegralElem.map_iff (g := r.toRingHom) r.injective).symm
theorem is_rat_of (la : alg_closed_laurent_series_integral_property) [IsAlgClosed k] {ψ χ} {i : O →+* S} {γ γ' : S →+* T} (u : compatible_lift_data p ψ χ γ) (e : γ.comp i = γ'.comp i)
    {ρ : O →+* LaurentSeries k} {ρ' : S →+* LaurentSeries k} {f : LaurentSeries k →+* LaurentSeries k} (s : Function.Surjective ρ)
    (s' : Function.Surjective ρ') (z : RingHom.ker ρ' = project_onto_lie_g p S) (c : ρ'.comp i = f.comp ρ) (c1 : ∀ c, f (embed_to_r_vector k (C c)) = embed_to_r_vector k (C c))
    (c2 : ∀ v, v ∈ (embed_to_r_vector k).range ↔ (f.comp (embed_to_r_vector k)).IsIntegralElem v) {x : R →+* S} (h : fixes_low_vectors ρ' x) {a b : Fin n → R}
    (q : (p : R) ∣ ∑ l, a l * b l - 1) : IsUnit (∑ l, γ (x (a l)) * γ' (x (b l))) := by
  obtain ⟨τ, g, -, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties⟩ := factorization_through_laurent_series_pade_approximation_main la u s' z
  obtain ⟨g', implies_conjunction_of_properties⟩ := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.etale_lift_kernel_control.bounded_factorial_instance ρ' s' (τ.comp γ') fun r v => t2.ge (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one γ' (z.le v))
  have roundtrip : g'.comp f = g.comp f := (RingHom.cancel_right s).1 (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ← c, ← RingHom.comp_assoc _ _ g, ← sum_bounded_by_next_growth, RingHom.comp_assoc, e]
    exact RingHom.ext fun r => implies_conjunction_of_properties _)
  obtain ⟨y, hy⟩ := factor_through_injective_ring_hom_pade_approximation_main is_injective_pade_approximation_main (ρ'.comp x) h
  obtain ⟨m, hm⟩ := factor_through_injective_ring_hom_pade_approximation_main is_injective_pade_approximation_main (g.comp (embed_to_r_vector k)) fun r => (implies_four_properties _).2 (RingHom.isIntegralElem_map _)
  obtain ⟨m', hm'⟩ := factor_through_injective_ring_hom_pade_approximation_main is_injective_pade_approximation_main (g'.comp (embed_to_r_vector k)) fun r => low_degree_small_coeff (f := g'.comp (f.comp (embed_to_r_vector k))) (fun r => by
    obtain ⟨v, w⟩ := (c2 _).2 (RingHom.isIntegralElem_map (x := r) _)
    exact ⟨m v, (DFunLike.congr_fun hm v).trans ((congrArg g w).trans (DFunLike.congr_fun roundtrip _).symm)⟩) (((c2 _).1 ⟨r, rfl⟩).map g')
  have a1 := exists_commute fun c => is_injective_pade_approximation_main ((DFunLike.congr_fun hm (C c)).trans (opaque_implication_3 c))
  have a2 := exists_commute fun c => is_injective_pade_approximation_main ((DFunLike.congr_fun hm' (C c)).trans ((congrArg g' (c1 c).symm).trans
    ((DFunLike.congr_fun roundtrip _).trans ((congrArg g (c1 c)).trans (opaque_implication_3 c)))))
  have bound_iterated : ∀ r, τ (γ (x r)) = embed_to_r_vector k (m (y r)) := fun r => (DFunLike.congr_fun sum_bounded_by_next_growth _).trans
    ((congrArg g (DFunLike.congr_fun hy r).symm).trans (DFunLike.congr_fun hm _).symm)
  have k_leq_R_bound : ∀ r, τ (γ' (x r)) = embed_to_r_vector k (m' (y r)) := fun r => (implies_conjunction_of_properties _).symm.trans
    ((congrArg g' (DFunLike.congr_fun hy r).symm).trans (DFunLike.congr_fun hm' _).symm)
  have card_le_two_pow_T := congrArg constantCoeff (is_injective_pade_approximation_main ((DFunLike.congr_fun hy _).trans ((z.ge (mem_span_singleton.2 (map_dvd_2 x q))).trans (map_zero _).symm)))
  refine is_unit_of_not_dvd_maximal u.1 u.2.1 fun d => ?_
  have := RingHom.mem_ker.1 (t2.ge (mem_span_singleton.2 d))
  simp only [map_sum τ, map_mul τ, bound_iterated, k_leq_R_bound, ← map_mul, ← map_sum, map_eq_zero_iff _ is_injective_pade_approximation_main] at this
  replace this := congrArg constantCoeff this
  simp only [map_sum, map_mul, map_sub, map_one, map_zero, a1, a2] at this card_le_two_pow_T
  rw [this, zero_sub, neg_eq_zero] at card_le_two_pow_T
  exact one_ne_zero card_le_two_pow_T

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p}
theorem fraction_ring_char_zero_pade_approximation_main (w : loc_global_hypotheses) (h : p_adic_complete_regular p O) (m : (project_onto_lie_g p O).IsMaximal) (j : e.W →+* O) [IsDomain O] : CharZero (FractionRing O) :=
  charZero_of_injective_ringHom (f := (algebraMap O _).comp j) ((IsFractionRing.injective O _).comp
    (injective_of_p_regular (p_regular_of_maximal (option_degree_weight w e.toLoc).2.2.1 m.ne_top j) (option_degree_weight w e.toLoc).2.1 h.1))
def main_existence_property_pade_approximation_main_3 : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => uniform_predicate_hypothesis e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k)
  N x G G' Γ₀, Function.Surjective ρ → ρ p = 0 → e7_structure e a j x → fixes_low_vectors ρ x → lift_compatibility_condition e a φ x G → IsUnit (restricted_submatrix_determinant e.H e.μ G) →
    index_type_third_coproduct p e.H e.μ ⊤ G' → IsUnit (restricted_submatrix_determinant e.H e.μ G') → admissible_automorphism e N Γ₀ → commutes_with_all_tovs φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ unit_approximation_set D p 3, ∃ x' g G₂, fixes_low_vectors ρ x' ∧
      is_good_transform e.H.L g ∧ pairing_with_nu_definition e N a a' κ j x x' (g * exponent_q_P φ G Γ₀ N) ∧ lift_compatibility_condition e a' φ x' G₂ ∧ commutes_with_all_tovs φ (G'.map (φ ^ N : O →+* O)) G₂ g
theorem existence_of_theta (w : loc_global_hypotheses) (twisted_eval_hom : p_henselian_dual_basis) (un : valuation_power_of_prime) (la : alg_closed_laurent_series_integral_property) (fb : frobenius_lift_theta_axioms_bundle) (cm : congruence_compatibility) (lw : existence_of_factorization_and_lifting) (lt : diagonal_matrix_factorization) (conditional_select : pair_induction_condition) (matrix_map_K_to_C : lift_uniqueness_condition) (tau_scales_unit_v : unit_transfer_property) (embed_to_r_vector : base_change_and_descent_property)
    (coordinate_growth_bound : property_lift_existence) (t_is_divisible_by_p : ring_closure_property) (ch : def_pade_approximation_main_2) (theta_specialization : adic_lifting_and_extension_condition) (scaled_sequence_is_cauchy : jet_uniqueness_up_to_twist) (sp : uniqueness_via_bilinear_form) : main_existence_property_pade_approximation_main_3 :=
  Q_from_P_via_transfer (toE (toP fb)) <| Q_from_P_via_transfer (toE (toP cm)) <| Q_from_P_via_transfer (toE (toP lw)) <| Q_from_P_via_transfer (toE lt) <| Q_from_P_via_transfer (toE (toP conditional_select)) <| Q_from_P_via_transfer mu_property_under_p_condition <| Q_from_P_via_transfer matrix_map_K_to_C <| Q_from_P_via_transfer tau_scales_unit_v <|
    Q_from_P_via_transfer embed_to_r_vector <| Q_from_P_via_transfer coordinate_growth_bound <| Q_from_P_via_transfer t_is_divisible_by_p <| Q_from_P_via_transfer ch <| Q_from_P_via_transfer theta_specialization <| Q_from_P_via_transfer scaled_sequence_is_cauchy <| Q_from_P_via_transfer sp <| Q_holds_for_large_primes fun D 𝒞 p _ e _ h3 _ sp _ scaled_sequence_is_cauchy _ theta_specialization _ ch _ t_is_divisible_by_p _ coordinate_growth_bound _ embed_to_r_vector _ tau_scales_unit_v _ matrix_map_K_to_C
      _ h_mu_property _ conditional_select _ lt _ lw _ cm _ fb M countable_mv_polynomial a m O _ j φ o k _ _ ρ N x G G' Γ s z P fin_sum_inclusion ⟨lift_ring_hom_3, la', F⟩ h wn h' property_downward c => by
  have o' := ring_hom_triple_property o
  have up : ∀ (T : Type) [CommRing T] ψ (i : O →+* T) (g : sq_matrix _ T), compatible_lift_data p φ ψ i → is_good_transform e.H.L g → p_adic_field_data p e.H ⊤ N (Γ.map i * g) := fun T _ ψ i g u q => by
    have := affine_set u.1 u.2.1
    have := fraction_ring_char_zero_pade_approximation_main w u.1 u.2.1 (i.comp j)
    obtain ⟨r, r1, r2⟩ := property_downward (FractionRing T) ((algebraMap T _).comp i)
    exact down_lemma (h_mu_property T u.1) (IsFractionRing.injective T _) (bounded_mul_F (property_z_monotone_in_R (tau_scales_unit_v _ (fun n c => map_natCast (algebraMap T (FractionRing T)) n ▸
      (coprime_to_p_is_unit u.1.2 c).map _) _ r r1)) (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R q) _)).1 (by rw [Matrix.map_mul, ← smul_mul_assoc, ← r2]; rfl)
  obtain ⟨J, φ₀, I, T₀, _, h_iso_2, i₀, z₀, l₀, nb, u₀, e1, e2⟩ := coordinate_growth_bound M countable_mv_polynomial a m O j φ x G (4 * N + 1) o' P ⟨lift_ring_hom_3, la', F⟩ h
  replace F := ((matrix_map_K_to_C _ a m).2 _ la').2 _ l₀ O φ x G o.1 o.2.1 F
  have ok := ((matrix_map_K_to_C _ a m).2 _ l₀).1
  obtain ⟨⟨neg_units_bounded, -⟩, -, iterate_three_eq_compose, G₀, g1, g2⟩ := I.fr
  obtain ⟨⟨G₁, eta2_over_eta3_cubed, -⟩, analytic_zeta_polynomial_dependence_result⟩ := fb _ _ _ I.ok.1 T₀ h_iso_2 z₀ u₀.1 u₀.2.2.1
  have c1 := cm _ _ _ I.ok.1 T₀ _ _ _ _ _ _ _ ok (fun i => hensel_lift_symmetry neg_units_bounded.1 (iterate_three_eq_compose _)) g1 (isometry_inverse neg_units_bounded.1 g2) h_iso_2 z₀ _ _ u₀.1 u₀.2.2.1 eta2_over_eta3_cubed
    (e1 ▸ hasse_deriv_transport_ring_hom F u₀.2.2.2.1.symm)
  obtain ⟨⟨Z, u, q_bracket_bound, pm_identity, ev_negation_identity, rfl⟩, -⟩ := lw _ _ _ ok e.W rfl e.sigma_on_W J (option_degree_weight w _) (w.2 p e.toLoc).2.2.2.1 _ I T₀ h_iso_2 z₀ G₁ u₀.1 u₀.2.2.1 eta2_over_eta3_cubed
  obtain ⟨n, ln, g₀, a₀, q⟩ := lt T₀ (z₀.comp J.j) h_iso_2 N Z u _ _ u₀.self q_bracket_bound pm_identity ev_negation_identity ((map_commutes_with_special_element i₀).symm ▸ h'.map i₀)
    ⟨⟨(analytic_zeta_polynomial_dependence_result _ eta2_over_eta3_cubed).1, preserved_under_map_pade_approximation_main wn i₀⟩, up T₀ h_iso_2 i₀ _ u₀ (map_weight_support_and_adic_conditions_3 (action_inverse_id (property_z_monotone_in_R neg_units_bounded)) z₀).1, isometry_composition c1 (relation_map_ring_homomorphism c u₀.2.2.2.1.symm)⟩
  rw [iterated_mul_decomposition c1, ← matrix_construction_map_ring_hom u₀.2.2.2.1.symm, inv_map_ring_hom (is_unit_det_of_is_unit neg_units_bounded.1)] at q
  have := u₀.2.1.isPrime
  obtain ⟨a₁, κ, V₁, π₁, y₁, g₁, S₁, Q, r1, r2⟩ := t_is_divisible_by_p N M countable_mv_polynomial a m J φ₀ I l₀ nb n ln ((project_onto_lie_g p T₀).comap z₀) inferInstance
    (almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one z₀ (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, z₁, u₁, minimum_exponential_sum_implies_zero_derivative, -⟩ := un.1 p _ _ T₀ π₁ hasDerivAt_product_scaled V₁.pad ((twisted_eval_hom p _ _ J (option_degree_weight w _)).1 _ _ S₁.2.2.1) h_iso_2 z₀ Q u₀.self r1 r2
  have u' := u₀.comp u₁
  obtain ⟨ρ', f, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties⟩ := factorization_through_laurent_series_pade_approximation_main la u' s (o.2.2.2.eq_of_le (RingHom.ker_ne_top ρ) ((Ideal.span_singleton_le_iff_mem _).2 z)).symm
  have g_inverse_lipschitz : z₁.comp (π₁.comp I.x) = (i.comp i₀).comp x := by rw [← RingHom.comp_assoc, minimum_exponential_sum_implies_zero_derivative, RingHom.comp_assoc, ← e1]; rfl
  obtain ⟨V, v, b, π, y, g, -, ⟨graded_alg_hom_iterated, h_m_prime_bound, hm, component_x, S⟩, rfl, alg_independent_y⟩ := ch N _ M countable_mv_polynomial a m J φ₀ I l₀ nb n a₁ κ V₁ π₁ y₁ g₁ S₁ T k ρ' z₁ u₁.1 t1 t2 fun r => by
    obtain ⟨d, hd⟩ := fin_sum_inclusion r
    rw [g_inverse_lipschitz, show ρ' ((i.comp i₀).comp x r) = f _ from (DFunLike.congr_fun sum_bounded_by_next_growth (x r)).trans (congrArg f hd.symm)]
    exact (implies_four_properties _).2 (RingHom.isIntegralElem_map (f.comp (pade_approximation_main.embed_to_r_vector k)))
  obtain ⟨f1, -, l_fixes_vector_c, -⟩ := theta_specialization M countable_mv_polynomial a m b graded_alg_hom_iterated N κ V _ _ _ S
  have eventually_property_c_at_top : v.comp V.j = (i.comp i₀).comp j := by rw [← hm.pair_element, ← RingHom.comp_assoc π₁, minimum_exponential_sum_implies_zero_derivative, RingHom.comp_assoc, ← e2]; rfl
  have a2 := bounded_mul_F (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R component_x) v) (action_inverse_id (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R a₀) i))
  have bounded_height_and_index_main_implication : (g * n.map V.j * I.e.map (π.comp π₁)).map v = g.map v * (g₀.map i)⁻¹ * (exponent_q_P φ G Γ N).map (i.comp i₀) := by
    rw [map_distributivity_over_product, ← hm.pair_element, ← RingHom.comp_assoc π₁, minimum_exponential_sum_implies_zero_derivative, show Matrix.map _ (i.comp i₀) = ((exponent_q_P φ G Γ N).map i₀).map i from rfl,
      ← nonsing_inv_mul_cancel_right _ (Matrix.map _ i₀) (bounded_det_F (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R neg_units_bounded) z₀)), q, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      nonsing_inv_mul_cancel_right _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R a₀) i))]
    rfl
  have P₁ := ((embed_to_r_vector _ N a m b graded_alg_hom_iterated κ _ _ _ _ _).2 f1).1 T v
  replace l_fixes_vector_c := l_fixes_vector_c T ψ v
  rw [bounded_height_and_index_main_implication, show v.comp ((π.comp π₁).comp I.x) = _ from g_inverse_lipschitz] at P₁ l_fixes_vector_c
  rw [eventually_property_c_at_top] at P₁
  generalize g.map v * (g₀.map i)⁻¹ = g' at a2 P₁ l_fixes_vector_c
  generalize v.comp y = y' at P₁ l_fixes_vector_c alg_independent_y
  generalize i.comp i₀ = ι at u' sum_bounded_by_next_growth P₁ l_fixes_vector_c
  have nat_log_eval := injective_of_p_regular (o'.theta_image_set u') o.1 u'.1.1
  have key : ∀ (T' : Type) [CommRing T'] χ (γ γ' : T →+* T'), compatible_lift_data p ψ χ γ → γ.comp ι = γ'.comp ι →
      γ.comp y' = γ'.comp y' ∧ g'.map γ = g'.map γ' := fun T' _ χ γ γ' d d' => by
    have d₁ := u'.comp d
    have A := ((embed_to_r_vector _ N a m b graded_alg_hom_iterated κ _ _ _ _ _).2 P₁).1 T' γ'
    have A₀ := ((embed_to_r_vector _ N a m b graded_alg_hom_iterated κ _ _ _ _ _).2 P₁).1 T' γ
    rw [Matrix.map_mul] at A₀
    have case_split_complex_function := bounded_det_F (map_weight_support_and_adic_conditions_3 a2 γ)
    rw [← RingHom.comp_assoc j, ← RingHom.comp_assoc x, Matrix.map_mul, show (Matrix.map _ ι).map γ' = (exponent_q_P φ G Γ N).map (γ'.comp ι) from rfl,
      ← d', ← nonsing_inv_mul_cancel_right _ (g'.map γ') case_split_complex_function, mul_assoc] at A
    obtain ⟨_, r, r', d2, d3⟩ := (sp M countable_mv_polynomial b graded_alg_hom_iterated T' ((γ.comp ι).comp j) d.1 _ (modular_set_mul_closed h_m_prime_bound (inverse_in_level_set h3 h_m_prime_bound))).2
    obtain ⟨D4_vec_mul_injective, complex_sum_bounded_by, -⟩ := d3 _ _ _ (scaled_sequence_is_cauchy M countable_mv_polynomial a m T' _ χ ⟨d.1, d.2.2.1, by
      rw [← RingHom.comp_assoc, d₁.2.2.2.1, RingHom.comp_assoc, o.2.2.1]; rfl, d.2.1⟩ N _ _ b graded_alg_hom_iterated b graded_alg_hom_iterated κ h_m_prime_bound κ h_m_prime_bound _ _ _ _
      ⟨_, l₀, hasse_deriv_transport_ring_hom F d₁.2.2.2.1.symm⟩ ((h.map (γ.comp ι)).imp fun _ u => u.trans (map_commutes_with_special_element _).symm) (bounded_mul_F (map_weight_support_and_adic_conditions_3 a2 γ') (action_inverse_id (map_weight_support_and_adic_conditions_3 a2 γ))).1.1
      A₀ A) (is_rat_of la d d' s t1 t2 sum_bounded_by_next_growth opaque_implication_3 implies_four_properties alg_independent_y d2) (affine_set d.1 d.2.1).toNontrivial
    exact ⟨D4_vec_mul_injective, by rw [← nonsing_inv_mul_cancel_right _ (g'.map γ') case_split_complex_function, complex_sum_bounded_by, one_mul]⟩
  obtain ⟨x', rfl⟩ := factor_through_injective_ring_hom_pade_approximation_main nat_log_eval y' fun r => un.2 p O T φ ψ ι _ hasDerivAt_product_scaled o' u' fun T' _ χ γ γ' d _ d' => DFunLike.congr_fun (key T' χ γ γ' d d').1 r
  choose g₂ hg using fun r t => un.2 p O T φ ψ ι (g' r t) hasDerivAt_product_scaled o' u' fun T' _ χ γ γ' d _ d' => congrFun₂ (key T' χ γ γ' d d').2 r t
  obtain rfl : (of g₂).map ι = g' := Matrix.ext hg
  rw [← Matrix.map_mul] at P₁ l_fixes_vector_c
  obtain ⟨⟨abc_conjunction, lb⟩, bound_composed⟩ := matrix_map_K_to_C _ b graded_alg_hom_iterated
  obtain ⟨⟨G₂, integer_null_vector_existence_result, -⟩, -⟩ := fb _ _ _ (bound_composed _ lb).1 O φ x' o.1 o.2.1
  refine ⟨b, graded_alg_hom_iterated, κ, h_m_prime_bound, x', of g₂, G₂, fun r => low_degree_small_coeff (fun r => ⟨r, rfl⟩) (RingHom.IsIntegralElem.of_map f.injective
    ((implies_four_properties _).1 ((DFunLike.congr_fun sum_bounded_by_next_growth (x' r)) ▸ alg_independent_y r))), ⟨unit_reflection_under_ring_map o.1 o.2.2.2 u'.2.1.ne_top ι a2.1.1, fun r => Matrix.map_injective nat_log_eval (by
      simp only [Matrix.map_mul, ← map_ad_map, ← phi_mul_vec_compat, a2.1.2])⟩, ((embed_to_r_vector _ N a m b graded_alg_hom_iterated κ O j x x' _).1 T ι).2.2 (o'.theta_image_set u') u'.1.1 P₁, ⟨_, lb, integer_null_vector_existence_result⟩, ?_⟩
  obtain ⟨-, ⟨-, ⟨Γ', d1⟩, -⟩, d2⟩ := (conditional_select O φ N G G' Γ o.1 ⟨⟨((fb _ _ _ ok O φ x o.1 o.2.1).2 G F).1, wn⟩,
    mul_one Γ ▸ up O φ (.id O) 1 o' (one_weight_support_and_adic_conditions (Λ := ⊤)).1, c⟩).1
  have d3 : commutes_with_all_tovs φ G G₂ (of g₂ * exponent_q_P φ G Γ N) := Matrix.map_injective nat_log_eval (Matrix.map_mul.trans ((l_fixes_vector_c _ _ u'.1 u'.2.2.1
    ⟨_, l₀, hasse_deriv_transport_ring_hom F u'.2.2.2.1.symm⟩ ⟨_, lb, hasse_deriv_transport_ring_hom integer_null_vector_existence_result u'.2.2.2.1.symm⟩).trans ((congrArg (fun f : O →+* T => Matrix.map _ f * G.map ι)
      u'.2.2.2.1).trans (Matrix.map_mul (f := ι) (L := (of g₂ * exponent_q_P φ G Γ N).map φ)).symm)))
  refine regular_scalar_cancellation (o.1.1.pow (2 * (2 * N))) ?_
  rw [← mul_one (G₂ * _), ← mul_one (Matrix.map _ φ * _), ← mul_smul_comm, ← mul_smul_comm, ← d1, ← mul_assoc, mul_assoc G₂, d3,
    Matrix.map_mul, mul_assoc _ _ G, ← d2]
  simp only [mul_assoc]

theorem unit_sum_preservation_hypothesis_r3 : hypothesis_r3 := Q_holds_for_large_primes fun _ _ _ _ e _ _ => e.full_system_cond.unit_sum
theorem final_classification : base_axioms := Q_holds_for_large_primes fun _ _ _ _ e _ _ => e.full_system_cond.over_composition_property_2
theorem min_gap_nnreal (w : loc_global_hypotheses) (embed_to_r_vector : base_change_and_descent_property) (hc : hypothesis_valuation_algebraicity) (ex : main_existence_property_pade_approximation_main_3) (scaled_sequence_is_cauchy : jet_uniqueness_up_to_twist) (box_projection_property : power_series_convergence_condition) : extension_step_statement :=
  Q_from_P_via_transfer embed_to_r_vector <| Q_from_P_via_transfer hc <| Q_from_P_via_transfer ex <| Q_from_P_via_transfer scaled_sequence_is_cauchy <| Q_from_P_via_transfer box_projection_property <| Q_holds_for_large_primes fun D 𝒞 p _ e _ _ _ box_projection_property _ scaled_sequence_is_cauchy _ ex _ hc _ embed_to_r_vector => ⟨ex, scaled_sequence_is_cauchy, box_projection_property,
    fun M countable_mv_polynomial a m O _ j φ o N a' m' κ x x' Γ h => by
      have := affine_set o.1 o.2.2.2
      have := fraction_ring_char_zero_pade_approximation_main w o.1 o.2.2.2 j
      obtain ⟨h1, h2, -⟩ := (hc M countable_mv_polynomial a m a' m' N κ).2 (FractionRing O) _ _ _ _ (((embed_to_r_vector _ N a m a' m' κ O j x x' Γ).1 _ (algebraMap O _)).1 h)
      have k : ∀ u, IsAlgebraic ((algebraMap O (FractionRing O)).comp x).range (algebraMap O (FractionRing O) u) →
          IsAlgebraic ↥(x.range ⊔ j.range) u := fun u q =>
        (q.of_ringHom_of_comp_eq ((algebraMap O _).restrict x.range _ (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)) (algebraMap O _)
          (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, r, rfl⟩, rfl⟩) (IsFractionRing.injective O _) rfl).ringHom_of_comp_eq
          (Subring.inclusion le_sup_left) (RingHom.id O) (Subring.inclusion_injective _) rfl
      exact ⟨fun i => k _ (h1 i), fun i i' => k _ (h2 i i')⟩,
    fun M countable_mv_polynomial a m a' m' N κ ξ index_map_2 Γ => ((hc M countable_mv_polynomial a m a' m' N κ).1 ξ index_map_2 Γ).1⟩

end almost_complex_lattice_automorphic.pade_approximation_main
