import Proofs.fisher_metric_correction

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem matrix_group_action_vanishing.analytic_bilinear_contdiff {n N : ℕ} {p Y : E n → E N} {z : E n} (hp : AnalyticAt ℂ p z) (hY : AnalyticAt ℂ Y z) : ContDiffAt ℝ ∞ (fun z => inner_product_def (p z) (Y z)) z :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => Complex.conjCLE (p z i) * Y z i) fun i _ => (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_pi.1 (hp.contDiffAt.restrict_scalars ℝ) i)).mul
    (contDiffAt_pi.1 (hY.contDiffAt.restrict_scalars ℝ) i)

theorem matrix_group_action_vanishing.partial_derivative_neg {n : ℕ} (l : Fin n) (f : E n → ℂ) (z : E n) : power_basis_from_adjoin l (fun z => -f z) z = -power_basis_from_adjoin l f z := by
  simp only [power_basis_from_adjoin, fderiv_fun_neg, neg_apply, smul_eq_mul]
  ring

theorem main_theorem_composite_implication : vanishing_implies_expansion → local_frame_properties → fibered_manifold_structure → characteristic_class_existence → nonvanishing_function_existence_spectral_sl2_analytic → fraction_ring_of_integral → base_case_property_spectral_sl2_analytic := by
  rintro main_composite_vanishing_transfer fl perm_cond_apply family_restrict_to_inl delta_commutes_with_frac_ring_poly_relation_properties_3 cf n N d J _ θ ⟨m, Γ, Z, ε, K, h⟩ k U G F y hy v h0
  have pr : ∀ t ∈ U, projection_structure_step_filtration_projection d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h _ (perm_cond_apply n N k d 1 0 J U G F t ht)).1
  obtain ⟨b, ι, fr, hθ⟩ := (h _ (perm_cond_apply n N k d 1 0 J U G F y hy)).2 _ rfl
  obtain ⟨μ, hμ⟩ := (family_restrict_to_inl.2 n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  obtain ⟨e, γ, -, hγ⟩ := F.canonical
  obtain ⟨Ω, one_le_I1, one_le_two_pow_nat⟩ := delta_commutes_with_frac_ring_poly_relation_properties_3 n N d e J (G y) _ _ (γ y) (pr y hy) (hγ y hy)
  have z : self_matrix_representation b ((K (G y)).a_component μ) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  obtain ⟨w, f, hw⟩ := main_composite_vanishing_transfer n _ Γ _ (K (G y)) _ b fr μ Ω one_le_I1 one_le_two_pow_nat z fun x => by
    obtain ⟨c, _, hc, hx, -⟩ := ((family_restrict_to_inl.1 n N d J (G y) _ _ _ (pr y hy)).2.2 μ hμ).1 x
    obtain ⟨p, hp⟩ := ((pr y hy).c_prime_is_valid c).1 hc x hx
    obtain ⟨Y, hY⟩ := hμ.2.1 c p x hc hp
    have membership_predicate_from_set_family := (pr y hy).metric c p x hc hp
    refine ⟨c, -correction_direction p Y, energy_functional p, fun z => -(inner_product_def (p z) (Y z) / inner_product_def (p z) (p z)), hμ.2.2 c p Y x hY, ?_, ?_⟩
    · filter_upwards [(fl n N p Y _ hp.2.self_of_nhds.1).2.2.1, membership_predicate_from_set_family] with z h1 h2
      rwa [h2]
    · filter_upwards [hp.2, membership_predicate_from_set_family, hY.2.2.1.eventually_analyticAt] with z h1 h2 h3
      refine ⟨ContDiffAt.neg ?_, fun l => ?_⟩
      · simp only [div_eq_mul_inv]
        exact (matrix_group_action_vanishing.analytic_bilinear_contdiff h1.1.1 h3).mul ((matrix_group_action_vanishing.analytic_bilinear_contdiff h1.1.1 h1.1.1).inv fun e => h1.2.1.1 (dotProduct_star_self_eq_zero.1 e))
      · rw [matrix_group_action_vanishing.partial_derivative_neg, ((fl n N p Y z h1.1).2.2.2.2.2.2.1 h3).1 l, h2]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  exact cf n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end ideal_saturation_main_theorems.spectral_sl2_analytic
