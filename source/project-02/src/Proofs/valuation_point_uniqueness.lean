import Proofs.modular_form_axioms

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open derivation_interpolation_data

namespace cone_type
open CategoryTheory AlgebraicGeometry

theorem valuation_point_uniqueness (ad_module_type : evaluation_at_maximal_ideal) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    {p : Spec (.of L) ⟶ X} {f : X.functionField} {z z' : L} (h : stalk_eval_at_point p f z) (h' : stalk_eval_at_point p f z') :
    z = z' := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := ad_module_type X L p
  obtain ⟨a, rfl⟩ := (hψ f z).1 h
  obtain ⟨b, rfl⟩ := (hψ f z').1 h'
  rfl

theorem field_power_identity_valuation_point_uniqueness_field_identity {K : Type} [Field K] (x y d ε κ : K) (m : ℕ) (hd : d ≠ 0) (hε : ε ≠ 0)
    (hκ : κ ≠ 0) :
    x * κ ^ m * (y / (d * ε * κ)) ^ m = x * ε⁻¹ ^ m * (y / d) ^ m := by
  rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow]
  field_simp

end cone_type

theorem instance_modular_axioms_implications : axioms_imply_local_section_height_bound := by
  intro hK Φ P U m u_maximal N
  have hCD := hK.bounded_specialization_prop
  have hL := hK.filtration_comb_bound
  have h_approximation_3 := hK.stalk_specialization
  have h_field_prop_2 := hK.quasi_theta_properties_2
  have sl_condition := hK.sieve_main_bounds_3
  have h_ring := hK.mv_poly_iterated
  have h_contradiction_3 := hK.smooth_point_condition_2
  classical
  have total_coeff_degree : ∀ l, ∃ nilpotent_triple, log_asymptotic_bound P.A (P.u l) (P.δ (P.u l)) nilpotent_triple :=
    fun l => hCD P.A P.B P.δ P.derivation_is_jacobian_2 (P.u l)
  choose state_type_bounded_approximation_arrays h_det_nonzero using total_coeff_degree
  obtain ⟨M', hM'⟩ := hL P.n m N
  have : Fintype P.g := P.finite.fintype
  refine ⟨P.n * Fintype.card P.g + ∑ l, state_type_bounded_approximation_arrays l, M', ?_⟩
  intro E _ _ φ τ κ H _ group_convolution_form hH
  by_cases hU : derivative_region φ.q ∈ P.U
  swap
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro β η η' _ hb _
    exact absurd (u_maximal hb.1) hU
  obtain ⟨t, ρ, hres⟩ := (h_ring Φ E φ P.toaffine_cover_pair).1 hU
  obtain ⟨hgen, -⟩ := (h_ring Φ E φ P.toaffine_cover_pair).2 t ρ hres
  obtain ⟨⟨ψ, hψ, h_period_pair_eq⟩, -⟩ := h_approximation_3 Φ.X φ.C.field φ.q
  have hc : Φ.c (derivative_region φ.q) ≠ 0 := (sl_condition Φ _).1
  have h_u_fourth_bound : regular_and_invertible (derivative_region φ.q) (P.e / Φ.c (derivative_region φ.q)) := P.unit _ hU
  set ε := ψ ⟨P.e / Φ.c (derivative_region φ.q), h_u_fourth_bound.2.1⟩ with set_eps
  have hε : ε ≠ 0 := (h_period_pair_eq _).2 h_u_fourth_bound
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact group_convolution_form.1 (zero_smul _ _)
  have frame_derivative_formula : ∀ b, ∃ h, ψ ⟨P.ι b, h⟩ = ρ b := fun b => (hψ _ _).1 (hres.2.2 b)
  have hD : ∀ l, KaehlerDifferential.D E φ.C.field (ρ (P.u l)) =
      (ρ (P.δ (P.u l)) * ε * κ) • KaehlerDifferential.D E φ.C.field τ := by
    intro l
    obtain ⟨h1, e1⟩ := frame_derivative_formula (P.δ (P.u l))
    have eventually_near_zero_3 : Φ.power_condition (Φ.c (derivative_region φ.q)) (P.ι (P.u l))
        (P.ι (P.δ (P.u l)) * (P.e / Φ.c (derivative_region φ.q))) := by
      unfold geometric_setup_field_extension_valuation.power_condition
      rw [P.slope (P.u l)]
      congr 1
      field_simp
    have complex_sign_to_zmod2 : stalk_eval_at_point φ.q (P.ι (P.δ (P.u l)) * (P.e / Φ.c (derivative_region φ.q))) (ρ (P.δ (P.u l)) * ε) :=
      (hψ _ _).2 ⟨mul_mem h1 h_u_fourth_bound.2.1, by
        rw [show (⟨_, mul_mem h1 h_u_fourth_bound.2.1⟩ : stalk_image_subring (derivative_region φ.q)) =
          ⟨_, h1⟩ * ⟨_, h_u_fourth_bound.2.1⟩ from rfl, map_mul, e1]⟩
    rw [group_convolution_form.2 _ _ _ _ eventually_near_zero_3 (hres.2.2 _) complex_sign_to_zmod2, smul_smul]
  let cell : Fin P.n × P.g → φ.C.field × φ.C.field × E := fun p =>
    (ρ (P.u p.1), ρ (P.δ (P.u p.1)) * ε * κ, t p.2)
  let S := (Finset.univ : Finset (Fin P.n × P.g)).filter
    (fun p => ρ (P.δ (P.u p.1)) ≠ 0 ∧ t p.2 ≠ 0)
  refine ⟨S.image cell, ?_, ?_, ?_⟩
  · refine (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_add_right _ _
  · intro w hw
    obtain ⟨⟨l, a⟩, hp, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨-, hd, hypotheses_imply_all_satisfying⟩ := Finset.mem_filter.1 hp
    refine ⟨hD l, mul_ne_zero (mul_ne_zero hd hε) hκ, ?_, hypotheses_imply_all_satisfying, ?_⟩
    · refine ((h_det_nonzero l E φ.C.field t ρ hgen hd).2).trans ?_
      refine (Finset.single_le_sum (f := state_type_bounded_approximation_arrays) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans ?_
      exact Nat.le_add_left _ _
    · exact hH a.1 a.2 _ (hres.2.1 a.1)
  · intro β η η' hβ hb eta_bound
    obtain ⟨w, weight_diff_eq_g, hw⟩ := hb.2 _ (Set.mem_insert _ _)
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ b, P.ι b ∈ P.section_space_on_open → ρ b ∈ β N := by
      intro b hb'
      obtain ⟨y, hy, hvy⟩ := hb.2 _ (Set.mem_insert_of_mem _ hb')
      rwa [cone_type.valuation_point_uniqueness h_approximation_3 (hres.2.2 b) hvy]
    have hwe : w = η' * ε⁻¹ ^ m := by
      obtain ⟨h1, e1⟩ := (hψ _ _).1 eta_bound
      obtain ⟨h2, e2⟩ := (hψ _ _).1 hw
      have he : P.e ≠ 0 := by
        intro h0
        exact h_u_fourth_bound.1 (by rw [h0, zero_div])
      have hinv : ψ ⟨(P.e / Φ.c (derivative_region φ.q))⁻¹, h_u_fourth_bound.2.2⟩ = ε⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [set_eps, ← map_mul, ← map_one ψ]
        congr 1
        exact Subtype.ext (mul_inv_cancel₀ h_u_fourth_bound.1)
      have hsplit : (⟨η / P.e ^ m, h2⟩ : stalk_image_subring (derivative_region φ.q)) =
          ⟨η / Φ.c (derivative_region φ.q) ^ m, h1⟩ * ⟨(P.e / Φ.c (derivative_region φ.q))⁻¹, h_u_fourth_bound.2.2⟩ ^ m := by
        apply Subtype.ext
        change η / P.e ^ m = η / Φ.c (derivative_region φ.q) ^ m * ((P.e / Φ.c (derivative_region φ.q))⁻¹) ^ m
        rw [inv_div, div_pow]
        field_simp
      rw [← e2, hsplit, map_mul, map_pow, e1, hinv]
    obtain ⟨h_bound_90, -⟩ := hres.2.1 0
    obtain ⟨a, ha, hab⟩ := (P.smooth _ h_bound_90).1 (h_contradiction_3 Φ E φ).2
    obtain ⟨χ, hχ⟩ := ((h_field_prop_2 Φ.T P.V E).1 φ.t).1 h_bound_90
    have hypotheses_imply_all_satisfying : t a ≠ 0 := by
      rw [← ((hχ a).1 (t a)).1 (hres.2.1 a)]
      exact (hχ a).2.2 hab
    have h_tsupport_subset_2 : ∀ x : P.A, ρ (algebraMap P.A P.B x) = algebraMap E φ.C.field (t x) :=
      fun x => RingHom.congr_fun hgen.1 x
    set e : Fin P.n → φ.C.field := fun l => ρ (P.δ (P.u l)) with euler_eval_def
    have hsa : algebraMap E φ.C.field (t a) = ∑ l, ρ (P.h a l) * e l := by
      rw [← h_tsupport_subset_2, P.eq' a ha, map_sum]
      simp only [map_mul, euler_eval_def]
    have transcendence_basis_implies_intermediate_field_generation : ∀ l, ρ (P.u l) = ∑ l', ρ (P.γ l l') * e l' := by
      intro l
      conv_lhs => rw [P.eq l]
      rw [map_sum]
      simp only [map_mul, euler_eval_def]
    have kernel_nonzero : e ≠ 0 := by
      intro h0
      apply hypotheses_imply_all_satisfying
      apply (algebraMap E φ.C.field).injective
      rw [hsa, map_zero]
      simp [h0]
    obtain ⟨l, slope_eq_lambda, hl⟩ := (hM' φ.C.field β e hβ).2 kernel_nonzero
    refine ⟨cell (l, ⟨a, ha⟩), Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, slope_eq_lambda, hypotheses_imply_all_satisfying⟩), Or.inl ⟨?_, ?_, ?_⟩⟩
    · exact hβ.mono N M' (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ ⟨_, Or.inl (Or.inl ⟨l, rfl⟩), rfl⟩)
    · have key := hl (fun l' => ρ (P.γ l l')) w
        (fun l' => homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ ⟨_, Or.inl (Or.inr ⟨(l, l'), rfl⟩), rfl⟩) weight_diff_eq_g
      rw [← transcendence_basis_implies_intermediate_field_generation, hwe] at key
      convert key using 1
      exact cone_type.field_power_identity_valuation_point_uniqueness_field_identity _ _ _ _ _ _ slope_eq_lambda hε hκ
    · have key := hl (fun l' => ρ (P.h a l')) w
        (fun l' => homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ ⟨_, Or.inr ⟨a, ha, l', trivial, rfl⟩, rfl⟩) weight_diff_eq_g
      rw [← hsa, hwe] at key
      convert key using 1
      exact cone_type.field_power_identity_valuation_point_uniqueness_field_identity _ _ _ _ _ _ slope_eq_lambda hε hκ

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
