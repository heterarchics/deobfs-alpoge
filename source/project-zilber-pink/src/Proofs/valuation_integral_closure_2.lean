import Proofs.cross_annihilation_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open MvPowerSeries IsLocalRing almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : fixed_weight_structure T} {x y : T.X} {I : separating_model_data m} {τ : root_system_parameters T}

theorem integral_divisibility_right_factor {σ : Type} [Finite σ] {E F : MvPowerSeries σ ℂ} (h : lifting_data_pade_approximation_main V E) (u : V.valuation (constantCoeff E) = 1) (k : lifting_data_pade_approximation_main V (E * F)) :
    lifting_data_pade_approximation_main V F := lift_zeros_mod_nilpotent (mem_of_mul_unit_left u (map_mul constantCoeff E F ▸ k 0)) fun G a _ => ⟨E, by
  rw [sub_mul, mul_comm F]; exact subst_preserves_integrality (valuation_subring_mul_closed a h) k, u⟩
theorem integral_preserved_under_substitution {σ σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, a i ∈ integral_power_series_subring V σ') {F : MvPowerSeries σ ℂ}
    (k : lifting_data_pade_approximation_main V F) : subst a F ∈ integral_power_series_subring V σ' := ⟨(pred_subst s fun i => (h i).1).1 k, fun i d => by
  rw [coeff_pderiv, coeff_subst s]
  refine finsum_induction (fun z => V.valuation (z * (d i + 1)) < 1) (by simp)
    (fun _ _ u v => by rw [add_mul]; exact V.valuation.map_add_lt u v) fun n => ?_
  rw [smul_eq_mul, mul_assoc, ← coeff_pderiv]
  exact valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (k n) ((prod_mem (S := integral_power_series_subring V σ') fun l _ => pow_mem (h l) _).2 i d)⟩
theorem residue_class_count_bound {R L : Type} [CommRing R] [Field L] (f : R →+* L) (O : ValuationSubring L) (h : ∀ a, f a ∈ O) :
    ∃ (k : Type) (_ : Field k) (ρ : R →+* k), ∀ a, ρ a = 0 ↔ O.valuation (f a) < 1 :=
  ⟨_, _, (residue O).comp (f.codRestrict O h), fun _ => kernel_map_equality_iff _⟩
theorem ring_hom_factors_through_fraction_field {R L : Type} [CommRing R] [Field L] (f : R →+* L) : ∃ (k : Type) (_ : Field k) (r : R →+* k) (i : k →+* L),
    i.comp r = f ∧ ∀ b, ∃ a a', b = r a / r a' :=
  ⟨_, _, f.codRestrict (Subfield.closure (f.range : Set L)) fun a => Subfield.subset_closure (f.mem_range_self a), Subfield.subtype _, rfl,
    fun b => by
      obtain ⟨_, u, _, v, z⟩ := Subfield.mem_closure_iff.1 b.2
      rw [Subring.closure_eq] at u v
      exact u.imp fun _ u => v.imp fun _ v => Subtype.ext (z.symm.trans (congrArg₂ _ u.symm v.symm))⟩
theorem integral_element_in_integral_closure_valuation_integral_closure_convergence (G : hypothesis_structure_nonzero_weights m V p) (h : f ∈ m.B V ⊥) (a : f ∈ T.span_implies m.Γ) : f ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, k⟩ => k.2.action_preserves_membership a (B_with_bot_is_bot.1 h)
theorem integral_from_valuation_condition (G : hypothesis_structure_nonzero_weights m V p) (u : m.height_bound_system V w) (h : ∀ γ ∈ m.Γ, T.ι (T.ρ γ f) ∈ w) : IsIntegral (m.A V ⊤) f := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨P, a, b, c⟩ := m.exists_nonindep_polynomial f
  exact cell_lifting_data.T.monic_root_in_subring_is_integral _ a (fun n => G.lift_zero_mem u (c n).1 ((c n).2 (w.toSubring.comap T.ι) h)) b
theorem nontrivial_group_element_not_in_subgroup {q : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A} (n : q ≠ (1 : m.Γ)) : (q.out : T.G) ∉ A := fun h =>
  n (q.out_eq.symm.trans (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h)))
variable (m V A w e) in
structure good_element_structure_valuation_integral_closure_convergence : Prop where
  log2_color_count : m.height_bound_system V w
  lv : A ∈ T.Op ∧ A ≤ m.Γ
  mem : e ∈ m.B V A
  dg : ∃ k, T.cyclic_vector_property_cartan_subalgebra_spectral k e
  one : w.valuation (T.ι e) = 1
  off : ∀ γ ∈ m.Γ, γ ∉ A → w.valuation (T.ι (T.ρ γ e)) < 1
theorem structure_block_decomposition.inst_mem_setOf (d : structure_block_decomposition m V w A) (u : m.height_bound_system V w) (o : A ∈ T.Op) (le : A ≤ m.Γ) : ∃ e, good_element_structure_valuation_integral_closure_convergence m V e w A := by
  classical
  have := quotient_subgroup_finite (m := m) le_rfl o
  have := Fintype.ofFinite (norm_bounded_by_p_adic_valuation_galois_2 m.Γ A)
  choose k θ a b c l using fun q : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A => show ∃ k, ∃ θ ∈ m.B V A, T.cyclic_vector_property_cartan_subalgebra_spectral k θ ∧ w.valuation (T.ι θ) = 1 ∧
      ((q.out : T.G) ∉ A → w.valuation (T.ι (T.ρ q.out θ)) < 1) from by_contra fun n => n ⟨0, 1, one_mem _, by simpa using graded_component_zero_of_algebra_map 1, by simp,
    fun z => (z (d _ q.out.2 fun j f a b c => unit_p_adic_valuation_lt_one (inclusion_maps_integral_closure_into_val_ideal u a) fun t => n ⟨j, f, a, b, t, fun _ => c⟩)).elim⟩
  refine ⟨∏ q, θ q, u, ⟨o, le⟩, prod_mem fun q _ => a q, ⟨_, vanishing_prod _ fun q _ => b q⟩, by simp [c], fun γ r n => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A)), map_mul, map_mul]
  refine small (rho_quotient_lift_action (m.mem_B_iff_mem_Galois_and_integral.1 (a _)).1 (⟨γ, r⟩ : m.Γ) ▸ l _ fun z => n ?_) (inclusion_maps_integral_closure_into_val_ideal u (convergent_at_weight r (prod_mem fun q _ => a q)))
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
  exact (A.mul_mem_cancel_right (x := t.1.1) t.2).1 (by simpa [e] using z)
namespace good_element_structure_valuation_integral_closure_convergence
variable (S : good_element_structure_valuation_integral_closure_convergence m V e w A) (G : hypothesis_structure_nonzero_weights m V p)
include S G
theorem nat_poly_bound_growth_bound_predicates (approx_norm : cross_sum_definition) (a : f ∈ T.span_implies A) (h : T.ι f ∈ w) : ∃ N : ℕ, e ^ N * f ∈ m.B V A := by
  obtain ⟨N, k⟩ := ((approx_norm T m V p G).2.1 e).2.2 (m.mem_B_iff_mem_Galois_and_integral.1 S.mem).2
  obtain ⟨n, r⟩ := ((approx_norm T m V p G).2.1 f).1
  have b : e ^ (N * n) * f ∈ T.span_implies A := (symplectic_structure A).mul_mem ((symplectic_structure A).pow_mem (m.mem_B_iff_mem_Galois_and_integral.1 S.mem).1 _) a
  refine ⟨N * n, m.mem_B_iff_mem_Galois_and_integral.2 ⟨b, integral_from_valuation_condition G S.log2_color_count fun γ l => ?_⟩⟩
  by_cases c : γ ∈ A
  · rw [b γ c, map_mul, map_pow]; exact mul_mem (pow_mem (valuation_one_implies_integral S.one) _) h
  have : (p : T.Ω) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  refine mem_pullback_iff.1 ?_
  convert mul_mem (pow_mem (dvd_map ((map_pow (make_tuple (T.ρ γ) w).valuation (T.ι e) N).trans_le (k _ (rho_preserves_integrality_valuation_integral_closure_convergence S.log2_color_count l) (iota_dual_valuation_equiv.2 (S.off γ l c))))) n) ((rho_preserves_integrality_valuation_integral_closure_convergence S.log2_color_count l).int r) using 1
  simp only [map_mul, map_pow, map_natCast, div_pow, pow_mul]; field_simp
theorem scaled_y0 (k : m.triplet_structure V y) (u : V.valuation (T.ev y e) = 1) (l : γ ∈ m.Γ) (n : γ ∉ A) : V.valuation (T.ev y (T.ρ γ e)) < 1 := by
  rw [← valuation_mul_unit_left u, ← map_mul]
  refine multiplicative_map_preserves_nilpotent G S.log2_color_count (mul_mem (e_base_sequence S.mem) (convergent_at_weight l S.mem)) (fun a b => ?_) k
  rw [map_mul, map_mul, ← rho_mul_graded_algebra_evaluation_complex]
  by_cases c : a ∈ A
  exacts [valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (inclusion_maps_integral_closure_into_val_ideal S.log2_color_count (convergent_at_weight b S.mem)) (S.off _ (mul_mem b l) fun z => n ((A.mul_mem_cancel_left c).1 z)),
    small (S.off a b c) (inclusion_maps_integral_closure_into_val_ideal S.log2_color_count (convergent_at_weight (mul_mem b l) S.mem))]
theorem pair_relation_preserves_integrality (approx_norm : cross_sum_definition) (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (c : bounded_spectrum_degree m V y I τ) (u : V.valuation (T.ev y e) = 1) (a : f ∈ T.span_implies A) (h : T.ι f ∈ w) :
    lifting_data_pade_approximation_main V (τ f) ∧ (w.valuation (T.ι f) < 1 → theta_function_properties_trace_identities_and_valuation_bounds V (τ f)) := by
  classical
  have := quotient_subgroup_finite (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (norm_bounded_by_p_adic_valuation_galois_2 m.Γ A)
  have t := c.2.2.1
  have h1 : ∀ f ∈ m.B V A, V.valuation (T.ev y f) = 1 → lifting_data_pade_approximation_main V (τ (e * f)) := fun f a v => by
    have b := neg_mem (mul_mem S.mem a)
    have v : V.valuation (T.ev y (e * f)) = 1 := by simp [u, v]
    refine lift_zeros_mod_nilpotent (t _ ▸ valuation_one_implies_integral v) fun F k l => ⟨∏ q ∈ Finset.univ.erase ((1 : m.Γ) : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A), (F + τ (T.ρ q.out (-(e * f)))), ?_, ?_⟩
    · rw [sub_eq_add_neg, ← map_neg, ← rho_identity_quotient_lift_trivial (H := m.Γ) (m.mem_B_iff_mem_Galois_and_integral.1 b).1, rho_identity_quotient_lift_trivial (H := m.Γ) (m.mem_B_iff_mem_Galois_and_integral.1 b).1]
      have := Polynomial.eval₂_finset_prod (τ : T.R →+* analytic_path_structure T ℂ) Finset.univ
        (fun q : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A => Polynomial.X + Polynomial.C (T.ρ q.out (-(e * f)))) F
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe] at this
      rw [← Finset.mul_prod_erase _ (fun q : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A => F + τ _) (Finset.mem_univ ((1 : m.Γ) : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A)), rho_identity_quotient_lift_trivial (m.mem_B_iff_mem_Galois_and_integral.1 b).1] at this
      rw [← this, Polynomial.eval₂_eq_sum_range]
      refine integral_iff_mem_range_map.2 (sum_mem fun n _ => mul_mem (integral_iff_mem_range_map.1 ((nat_log_eval T m V p G y).2 I τ c ⟨_, integral_element_in_integral_closure_valuation_integral_closure_convergence G ?_ (fixed_by_ring_hom (m.mem_B_iff_mem_Galois_and_integral.1 b).1 n)⟩).1)
        (pow_mem (integral_iff_mem_range_map.1 k) n))
      rw [show (∏ q : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A, _) = (∏ q : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A, (Polynomial.X + Polynomial.C (⟨_, convergent_at_weight q.out.2 b⟩ : m.B V ⊥))).map (m.B V ⊥).subtype by
        simp [Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · rw [map_prod, map_prod]
      refine Finset.prod_eq_one fun q n => Z_satisfies_relation v ?_
      rw [map_add, l, t, t, add_sub_cancel_left, map_neg, map_neg, Valuation.map_neg, map_mul, map_mul]
      exact small (S.scaled_y0 G c.1 u q.out.2 (nontrivial_group_element_not_in_subgroup (Finset.ne_of_mem_erase n))) (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation c.1.1 (convergent_at_weight q.out.2 a))
  have h0 : lifting_data_pade_approximation_main V (τ e) := mul_one e ▸ h1 1 (one_mem _) (by simp)
  have h2 : ∀ (N : ℕ) f, lifting_data_pade_approximation_main V (τ (e ^ N * f)) → lifting_data_pade_approximation_main V (τ f) := fun N f k => integral_divisibility_right_factor (E := τ e ^ N) (integral_iff_mem_range_map.2 (pow_mem (integral_iff_mem_range_map.1 h0) N))
    (by simp [t, u]) (by simpa using k)
  have h3 : ∀ f ∈ T.span_implies A, T.ι f ∈ w → lifting_data_pade_approximation_main V (τ f) := fun f a h => by
    obtain ⟨N, k⟩ := S.nat_poly_bound_growth_bound_predicates G approx_norm a h
    refine h2 N f (h2 1 _ ?_)
    rw [pow_one]
    by_cases v : V.valuation (T.ev y (e ^ N * f)) = 1
    · exact h1 _ k v
    · have := subst_preserves_integrality (h1 _ (add_mem k (one_mem _)) (Z_satisfies_relation (a := 1) (map_one _) (by
        rw [map_add, map_one, add_sub_cancel_right]; exact unit_p_adic_valuation_lt_one (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation c.1.1 k) v))) h0
      rwa [← map_sub, mul_add, mul_one, add_sub_cancel_right] at this
  refine ⟨h3 f a h, fun l => ?_⟩
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := decomposition_of_valuation_small_element G S.log2_color_count l
  rw [card_le_two_pow_T, map_mul, AlgHom.commutes]
  exact strong_pred_mul_left (constant_series_small_valuation bound_iterated) (h3 _ ((symplectic_structure A).mul_mem ((symplectic_structure A).algebraMap_mem _) a) k_leq_R_bound)
theorem transpose_2 (a : f ∈ m.B V A) : ∃ b ∈ m.A V ⊤, w.valuation (T.ι b - T.ι (e * f)) < 1 := by
  classical
  have := quotient_subgroup_finite (m := m) le_rfl S.lv.1
  have := Fintype.ofFinite (norm_bounded_by_p_adic_valuation_galois_2 m.Γ A)
  have b := mul_mem S.mem a
  refine ⟨_, integral_element_in_integral_closure_valuation_integral_closure_convergence G (sum_mem fun q _ => convergent_at_weight q.out.2 b) (fixed_point_eigenvalue_one (m.mem_B_iff_mem_Galois_and_integral.1 b).1), ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1 : m.Γ) : norm_bounded_by_p_adic_valuation_galois_2 m.Γ A)), rho_identity_quotient_lift_trivial (m.mem_B_iff_mem_Galois_and_integral.1 b).1, map_add, add_sub_cancel_left, map_sum]
  refine w.valuation.map_sum_lt one_ne_zero fun q n => ?_
  rw [map_mul, map_mul]
  exact small (S.off _ q.out.2 (nontrivial_group_element_not_in_subgroup (Finset.ne_of_mem_erase n))) (inclusion_maps_integral_closure_into_val_ideal S.log2_color_count (convergent_at_weight q.out.2 a))
theorem tower_existence_from_integrality (fiber_norm_scaling : m_def_14) (c : bounded_spectrum_degree m V x I τ) (a : f ∈ m.B V A) (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : ∃ k, ∃ h ∈ m.A V ⊤, ∃ b ∈ m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral k h ∧
    V.valuation (T.ev x b) = 1 ∧ w.valuation (T.ι (b * f - h)) < 1 := by
  obtain ⟨L, _, ρ, product_triple_le⟩ := residue_class_count_bound (T.ι.comp (m.B V A).subtype) w fun a => inclusion_maps_integral_closure_into_val_ideal S.log2_color_count a.2
  have product_triple_homomorphism : ∀ a b, ρ a = ρ b ↔ w.valuation (T.ι a.1 - T.ι b.1) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, product_triple_le, map_sub]; rfl
  obtain ⟨κ, _, r, i, e1, e2⟩ := ring_hom_factors_through_fraction_field (ρ.comp (Subring.inclusion (m.integral_closure_top_le_B S.lv.2)))
  have g_inverse_lipschitz : ∀ a, i (r a) = ρ ⟨a.1, m.integral_closure_top_le_B S.lv.2 a.2⟩ := RingHom.congr_fun e1
  have R : divisibility_structure r := ⟨fun a => by rw [← map_eq_zero i, g_inverse_lipschitz, product_triple_le]; exact (S.log2_color_count a).2, e2⟩
  obtain ⟨u, u1, double_submodule_via_product⟩ := S.transpose_2 G a
  obtain ⟨v, v1, v2⟩ := S.transpose_2 G (one_mem _)
  have z : i (r ⟨u, u1⟩ / r ⟨v, v1⟩) = ρ ⟨f, a⟩ := by
    rw [map_div₀, g_inverse_lipschitz, g_inverse_lipschitz, (product_triple_homomorphism ⟨v, _⟩ (⟨e, S.mem⟩ * 1)).2 v2, (product_triple_homomorphism ⟨u, _⟩ (⟨e, S.mem⟩ * ⟨f, a⟩)).2 double_submodule_via_product, mul_one, map_mul,
      mul_div_cancel_left₀ _ fun z => ((product_triple_le ⟨e, S.mem⟩).1 z).ne S.one]
  obtain ⟨l, l1, choice_q_H_pi_bound⟩ := c.2.1
  obtain ⟨N, h, k⟩ := fiber_norm_scaling T m m V p _ _ r r G G R R l l1 I ⟨_, monomial_element_in_adic_topology G l I⟩ rfl (r ⟨u, u1⟩ / r ⟨v, v1⟩) fun O o _ _ => by
    letI := r.toAlgebra
    obtain ⟨P, poly_q, lie_adjoint_and_bilinear_forms⟩ := (m.mem_B_iff_mem_Galois_and_integral.1 a).2
    refine cell_lifting_data.T.integral_element_in_valuation_subring_valuation_galois_descent (R := m.A V ⊤) ⟨P, poly_q, (map_eq_zero i).1 ((Polynomial.hom_eval₂ P r i _).trans ?_)⟩ O o
    rw [z, e1, ← Polynomial.hom_eval₂, product_triple_le, RingHom.comp_apply, Polynomial.hom_eval₂]
    exact (congrArg (fun y => w.valuation (T.ι y)) lie_adjoint_and_bilinear_forms).trans_lt (by simp)
  have b := pow_mem (monomial_element_in_adic_topology G l I) (N + 1)
  obtain ⟨n, t⟩ := exists_coeff_valuation_eq_one (T.ev x : T.R →+* ℂ) (fun n => m.ev_preserves_valuation_on_integral_closure c.1.1 _ (m.integral_element_coeffs_in_integral_closure b n)) (by simp [choice_q_H_pi_bound])
  refine ⟨_, _, m.integral_element_coeffs_in_integral_closure h.2 (n + j), _, m.integral_element_coeffs_in_integral_closure b n, graded_map_coeff_is_graded _ _, t, ?_⟩
  have := grw S.log2_color_count (sub_mem (mul_mem (m.integral_closure_top_le_B S.lv.2 b) a) (m.integral_closure_top_le_B S.lv.2 h.2)) (by
    rw [map_sub]
    exact (product_triple_homomorphism (⟨_, m.integral_closure_top_le_B S.lv.2 (monomial_element_in_adic_topology G l I)⟩ ^ (N + 1) * ⟨f, a⟩) ⟨_, m.integral_closure_top_le_B S.lv.2 h.2⟩).1 (by
      rw [map_mul, map_pow, ← z, ← g_inverse_lipschitz h, ← k, map_mul, map_pow, g_inverse_lipschitz])) (n + j)
  rwa [co, map_sub T.indicator_nnreal_module_map_teichmuller, Polynomial.coeff_sub, show (T.indicator_nnreal_module_map_teichmuller _).coeff _ = _ from co_mul_vanishing d _ n] at this
end good_element_structure_valuation_integral_closure_convergence
theorem valuation_unit_existence_valuation_integral_closure_convergence (h : m.triplet_structure V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := let ⟨_, k, e⟩ := (main_structure_graded_algebra_evaluation_complex.membership_char_equivalence.1 h).2; (main_structure_graded_algebra_evaluation_complex.support_function_set k).imp e
theorem valuation_power_sum_unit {L : Type} [Field L] {O : ValuationSubring L} {a b a' b' : L} (p0 : p ≠ 0) (h : O.valuation (a * b ^ p - a' * b' ^ p) < 1)
    (u : a ∈ O) (v : b ∈ O) (u' : O.valuation a' = 1) (v' : O.valuation b' = 1) : O.valuation a = 1 ∧ O.valuation b = 1 :=
  (additive_weight_support_and_adic_conditions u (pow_mem v p) (Z_satisfies_relation (by simp [u', v']) h)).imp_right fun z => pair_well_formed v fun n => ((map_pow O.valuation b p).trans_lt (pow_lt_one₀ zero_le n p0)).ne z
theorem index_to_variable (G : hypothesis_structure_nonzero_weights m V p) (b : rho_structure s g Φ) (Y : Set T.X) (h : ∀ y ∈ Y, m.triplet_structure V y ∧ m.triplet_structure V (s • g • y) ∧
    ∀ i l : m.κ, V.valuation (T.ev y (congr_pred p Φ i l)) < 1) (d : ∀ a : m.A V ⊤, (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.closure_transfer_across_spans V ⊤) :
    ∃ w, frobenius_good_structure m V p Φ w ∧ ∀ f ∈ m.B V ⊥, w.valuation (T.ι f) = 1 → ∃ y ∈ Y, V.valuation (T.ev y f) = 1 := by
  let C : Subring T.R := ⨅ y : Y, V.toSubring.comap (T.ev y.1 : T.R →+* ℂ)
  have c : ∀ {f}, f ∈ C ↔ ∀ y ∈ Y, T.ev y f ∈ V := Subring.mem_iInf.trans Subtype.forall
  let J : Ideal C :=
    { carrier := {f | ∀ y ∈ Y, V.valuation (T.ev y f.1) < 1}
      zero_mem' := fun y _ => by simp
      add_mem' := fun a b y k => by simpa using V.valuation.map_add_lt (a y k) (b y k)
      smul_mem' := fun a _ r y k => by simpa using valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (c.1 a.2 y k) (r y k) }
  have ⟨_, _, _, _, K⟩ := G.2
  have v := fun (a : m.A V ⊤) y k => m.ev_preserves_valuation_on_integral_closure (h y k).1.1 a.1 a.2
  let S : Submonoid C :=
    { carrier := {f | ∃ a ∉ m.closure_transfer_across_spans V ⊤, ∀ y ∈ Y, V.valuation (T.ev y a.1) = 1 → V.valuation (T.ev y f.1) = 1}
      one_mem' := ⟨1, (Ideal.ne_top_iff_one _).1 K.p_prime_in_ring.ne_top, fun _ _ => id⟩
      mul_mem' := fun ⟨a, a1, a2⟩ ⟨b, bound_iterated, k_leq_R_bound⟩ => ⟨a * b, K.p_prime_in_ring.mul_notMem a1 bound_iterated, fun y k u => by
        have := additive_weight_support_and_adic_conditions (v a y k) (v b y k) (map_mul (T.ev y) _ _ ▸ u)
        simp [a2 y k this.1, k_leq_R_bound y k this.2]⟩ }
  obtain ⟨q, _, q_bracket_bound, pm_identity⟩ := J.exists_le_prime_disjoint S (Set.disjoint_left.2 fun f k ⟨a, a1, a2⟩ =>
    a1 (d a fun y l => unit_p_adic_valuation_lt_one (v a y l) fun z => (k y l).ne (a2 y l z)))
  obtain ⟨w, k⟩ := cell_lifting_data.T.valuation_subring_from_prime_ideal_valuation_galois_descent (f := T.ι.comp C.subtype) (local_inclusion_map_is_injective_graded_algebra_evaluation_complex.comp Subtype.val_injective) q
  have u : m.height_bound_system V w := fun a => (k ⟨a, c.2 (v a)⟩).imp_right fun e => e.trans ⟨fun z => by_contra fun n =>
    Set.disjoint_left.1 pm_identity z ⟨a, n, fun _ _ => id⟩, fun z => q_bracket_bound fun y l => main_structure_graded_algebra_evaluation_complex.mv_to_univariate_eval_pointwise (h y l).1.1 z⟩
  have φ : ∀ i, Φ (m.z i) ∈ C := fun i => c.2 fun y l => (b y _).symm ▸ (h y l).2.1.1 i
  obtain ⟨i, z⟩ := exists_unit_valuation_z G u
  refine ⟨w, ⟨u, fun i => (k ⟨_, φ i⟩).1, ⟨i, pair_well_formed (k ⟨_, φ i⟩).1 fun n => Set.disjoint_left.1 pm_identity ((k ⟨_, φ i⟩).2.1 n)
    ⟨one_point_measure_def m V i, fun t => ((u _).2.2 t).ne z, fun y l t => ?_⟩⟩, fun i l => (k ⟨_, c.2 fun y t => image_membership_equiv ((h y t).2.2 i l)⟩).2.2
      (q_bracket_bound fun y t => (h y t).2.2 i l)⟩, fun f a t => by_contra fun n => ((k ⟨f, c.2 fun y l => main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation (h y l).1.1 a⟩).2.2
        (q_bracket_bound fun y l => unit_p_adic_valuation_lt_one (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation (h y l).1.1 a) fun z => n ⟨y, l, z⟩)).ne t⟩
  obtain ⟨n, o⟩ := valuation_unit_existence_valuation_integral_closure_convergence (h y l).2.1
  have := (h y l).2.2 i n
  simp only [map_sub, map_mul (T.ev y), map_pow (T.ev y)] at this
  exact (valuation_power_sum_unit G.1.ne_zero this (c.1 (φ i) y l) ((h y l).1.1 n) ((b y _).symm ▸ o) t).1
theorem valuation_preservation_under_rho (G : hypothesis_structure_nonzero_weights m V p) (i : m.matroid_isomorphism V m g) (u : m.height_bound_system V w) : m.height_bound_system V (make_tuple (T.ρ g) w) := fun a => by
  have ⟨_, _, _, _, K⟩ := G.2
  have b : ∀ a : m.A V ⊤, T.ι a.1 ∈ make_tuple (T.ρ g) w := fun a => mem_pullback_iff.2 (inclusion_maps_integral_closure_into_val_ideal u ((i.1 _).2 (m.integral_closure_top_le_B bot_le a.2)))
  refine ⟨b a, fun l => by_contra fun n => ?_, fun l => ?_⟩
  · obtain ⟨c, c1, c2, abs_le_one_cases⟩ := decomposition_of_valuation_small_element G u (iota_dual_valuation_equiv.1 l)
    obtain ⟨e, e1, e2, g_inverse_lipschitz⟩ := root_in_subring_closure_with_valuation G bot_le u zero_mem_integral_closure c2
    have c0 : c ≠ 0 := fun z => n (by rw [show a = 0 from Subtype.ext ((T.ρ g).injective (by simpa [z] using abs_le_one_cases))]; exact zero_mem _)
    have := inclusion_maps_integral_closure_into_val_ideal u ((i.1 _).2 (B_with_bot_is_bot.2 (K.approx_norm (f := T.ρ g⁻¹ (algebraMap algebraic_closure_Q_in_C T.R c⁻¹ * e)) fun v t => mem_of_mul_unit_left (t.lift_mul_invariance n)
      (map_mul T.ι _ _ ▸ inclusion_maps_integral_closure_into_val_ideal t ((i.1 _).1 (by rw [map_mul, rho_inv]; convert g_inverse_lipschitz using 1; ring))))))
    have := small ((u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap c).2 c1) this
    rw [rho_inv, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c0, map_one, one_mul] at this
    exact this.ne e2
  · obtain ⟨q, -, k⟩ := cell_lifting_data.T.sequence_term (T.ι.comp (m.A V ⊤).subtype) _ b
    refine (k a).1 ((Ideal.span_le.2 ?_ : m.closure_transfer_across_spans V ⊤ ≤ q) l)
    rintro a ⟨c, l, r⟩
    exact (k a).2 (iota_dual_valuation_equiv.2 (by rw [show (m.A V ⊤).subtype a = _ from r, AlgEquiv.commutes]; exact (u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap c).2 l))
theorem ev_invariant_under_A (a : f ∈ T.span_implies A) (l : γ ∈ A) (x : T.X) : T.ev (γ • x) f = T.ev x f := (congrArg _ (a γ l).symm).trans (T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action γ f x)
theorem commutes_with_action_energy_approximation_bounds (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) (l : γ ∈ m.Γ) : bounded_spectrum_degree m V (γ • x) I (τ.comp (T.ρ γ⁻¹)) :=
  ⟨c.1.smul l, c.2.1.imp fun a k => ⟨k.1, (ev_invariant_under_A (m.integral_closure_K_mem_Galois (monomial_element_in_adic_topology G a I)) l x).symm ▸ k.2⟩,
    fun f => (c.2.2.1 _).trans (by simpa using rho_ev_commute γ⁻¹ x f), fun b =>
      (congrArg τ (m.z_in_gamma_invariant _ _ (inv_mem l))).trans ((ev_invariant_under_A (m.z_in_gamma_invariant (I b)) l x).symm ▸ c.2.2.2 b)⟩

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
