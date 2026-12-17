import Proofs.orbit_growth_bounds
import Proofs.lie_algebra_group_action

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.galois_root_adjoin
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure Filter
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {Γ : Subgroup (gl_int n)}

theorem eventually_approximation_rational (x : vec_2 n ℚ) : ∀ᶠ s in atTop, rational_bounded_by s x := eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
theorem eventually_property_for_domain (D : theta_structure_torus_fourier_theta_series n) : ∀ᶠ s in atTop, choice_admissibility D s := by
  obtain ⟨T, e⟩ := IsNoetherian.noetherian D.u
  exact (eventually_ge_atTop n).and ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((eventually_approximation_rational _).and ((T.eventually_all.2 fun x _ => eventually_approximation_rational x).mono fun s h =>
      e.ge.trans (Submodule.span_mono fun x m => ⟨e.le (Submodule.subset_span m), h x m⟩))))
theorem eventually_main_property (h : automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ) : ∀ᶠ s in atTop, witt_eval2_map_commute D μ₀ Γ s :=
  let ⟨_, f, t⟩ := h.2
  (eventually_ge_atTop _).mono fun _ l => ⟨h.1, f.toFinset, l, fun γ m => (t γ m).imp fun _ i => ⟨f.mem_toFinset.2 i.1, i.2⟩⟩
theorem monotonicity_in_delta {δ δ' : ℕ} {V} (h : involutive_structure D μ₀ Γ δ V) (l : δ ≤ δ') : involutive_structure D μ₀ Γ δ' V := h.imp fun _ h => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := h.1 m
  ⟨k, a.trans l, s, f, fun χ i => ⟨fun j => ((b χ i).1 j).imp l.trans' l.trans', (b χ i).2⟩, c⟩, h.2⟩
theorem main_conclusion_chain_holds : main_conclusion_chain_diophantine_approximation_bounds_8 := fun _ em to_onnf_abbrev lm pa mp property_B_monotone_in_R fintype_index col_dot_symm S al n D μ₀ Γ h₀ ar => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨M₀, m0, z⟩ := theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (to_onnf_abbrev n D μ₀ h₀ g r B 𝔲 e) (lm g)
  have m := Nat.mul_pos three_pos m0
  obtain ⟨⟨Λ, gp⟩, h⟩ := z (3 * M₀) m (dvd_mul_left _ _)
  replace h := h (dvd_mul_right _ _) r B _ _ _ ((S.C B.D).base _ m (dvd_mul_right _ _)).1
  obtain ⟨c, c1, d⟩ := col_dot_symm n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨c', c2, f⟩ := al g r _ B h
  obtain ⟨s1, s2, cancellation_mod_three⟩ := mp n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨𝒯, monomial_to_poly⟩ := h.mod
  obtain ⟨d1, d2⟩ := cancellation_mod_three (fun x => c x + x) fun δ => ⟨fun V v => ((d δ).1 V v).imp fun _ i => ⟨fun P j =>
    ⟨(i.1 P j).1.imp fun _ k => ⟨k.1.trans le_self_add, k.2⟩, (i.1 P j).2⟩, i.2⟩, fun Z v => monotonicity_in_delta ((d δ).2 Z v) le_self_add⟩
  have abs_le_one_cases : Monotone fun x => c x + x := c1.add monotone_id
  obtain ⟨R, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := ((eventually_ge_atTop 65536).and ((eventually_property_for_domain D).and ((eventually_main_property gp.1).and (eventually_main_property ar)))).exists
  exact ⟨_, fintype_index n D μ₀ h₀ Λ Γ R _ r1 r2 minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table (fun x z l => abs_le_one_cases ((ack_mono_right 6).iterate 1 (Nat.add_le_add_right (c2 (abs_le_one_cases l)) _)))
    (property_B_monotone_in_R n D μ₀ h₀ Λ _ gp.1 (pa n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ c' gp.1 monomial_to_poly s1 s2 le_add_self le_self_add abs_le_one_cases
      (fun _ => le_add_self) d1 d2 f))⟩
end diophantine_approximation_bounds_7.galois_root_adjoin
