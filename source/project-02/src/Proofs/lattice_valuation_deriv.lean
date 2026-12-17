import Proofs.derivation_lattice_reduction

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem single_zero_int_finsupp.sup_exponential_weight (cl : conjecture_bundle_reduced_basis_valuation) (co : has_valuation_axioms) (la : has_derivative_axioms) (lo : has_compatible_deriv_val_axioms) {k F : Type} [Field k] [Field F]
    [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F) (d : Derivation ℤ k k) {D : Finset (valuation_subring_data_reduced_basis_valuation k F)} (hD : D.Nonempty)
    {z : valuation_subring_data_reduced_basis_valuation k F → F} (hz : ∀ P ∈ D, P.to_fin_conversion (z P) = 1) (N₀ : ℕ) : ∃ a, ∃ N ≥ N₀, good_element_condition_growth_sequence_moments d a ∧ valuation_height_bounds_2 a D z N := by
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la k F X).1 d 0
  obtain ⟨D₁, N₁, hp⟩ := (lo k F X d a₀ ha₀).1
  obtain ⟨Q, hQ⟩ := hD
  obtain ⟨f, h1, h2⟩ := cl.approx_one_extra_reg k F ((D₁ ∪ X.K.support).erase Q) Q
    (fun P => -(a₀ P.frame_K_of_other_place / X.D P.frame_K_of_other_place)) X.K (by simp)
  refine ⟨a₀ + node_image X f, N₀ + 1 + ∑ x ∈ D, (x.to_fin_conversion ((a₀ + node_image X f) (z x))).natAbs, by omega, derivation_add_mul_preserves ha₀ f,
    fun P hP => ⟨hz P hP, Or.inr ?_⟩, fun P hP => ?_⟩
  · have := Finset.single_le_sum (f := fun x : valuation_subring_data_reduced_basis_valuation k F => (x.to_fin_conversion ((a₀ + node_image X f) (z x))).natAbs)
      (fun _ _ => Nat.zero_le _) hP
    omega
  · have hp1 := P.valuation_uniformizer_val cl.h_val_surjective
    have kernel_nonzero : P ≠ Q := fun h => hP (h ▸ hQ)
    by_cases hS : P ∈ (D₁ ∪ X.K.support).erase Q
    · have h0 := X.frame_derivative_nonzero_at_root_reduced_basis_valuation cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value P hp1
      convert (valuation_shift_by_K (X := X) co hp1 0 _).1 (by simpa using h1 P hS) using 1
      simp only [Derivation.add_apply, derivation_add_mul_simp]
      field_simp
      ring
    · have h3 : P ∉ D₁ ∧ X.K P = 0 := by simpa [kernel_nonzero] using hS
      exact cl.multiplicative_to_additive_valuation k F P _ _ _ (hp.2 P h3.1) ((valuation_shift_by_K co hp1 0 f).1 (by simpa [h3.2] using h2 P hS kernel_nonzero))

theorem lattice_valuation_derivative_compatible_implication : prop_o_lattice_reduction_core := by
  intro cl co la lo nat_literal_bound rc scaled_reduction be fl L Ω F _ _ _ _ _ _ t ht hg X b S M hM d D hd hD
  obtain ⟨N₀, hN₀⟩ := fl L Ω F t ht hg X b S M hM D hD
  have hz : ∀ x ∈ D, x.to_fin_conversion (reduced_coordinate M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  obtain ⟨i₁⟩ := S.pos
  obtain ⟨x₁, hx₁, -⟩ := hD.2.2 i₁
  obtain ⟨a₁, N, hN, ha₁, hp₁⟩ := single_zero_int_finsupp.sup_exponential_weight cl co la lo X d ⟨x₁, hx₁⟩ hz N₀
  obtain ⟨w₀, hw₀, uniform_valuation_bound_valuation_bound_construction⟩ := be L Ω F t ht hg X b S M hM (X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)))
    (fun i => a₁ (M.z i)) (fun i => X.D (M.z i)) (cl.h_finite_dim_7 _ _ _)
  have hp : valuation_height_bounds_2 (a₁ + node_image X (-w₀)) D (reduced_coordinate M) N := hp₁.add cl ((iff_region_membership cl co hz _).2 (neg_mem hw₀))
  have ha := derivation_add_mul_preserves (X := X) ha₁ (-w₀)
  have ev : ∀ i, (a₁ + node_image X (-w₀)) (M.z i) = a₁ (M.z i) - w₀ * X.D (M.z i) := fun i => by
    simp [sub_eq_add_neg]
  refine ⟨_, N, hd, ha, hD, hp, ?_⟩
  generalize a₁ + node_image X (-w₀) = a at *
  simp only [← ev] at uniform_valuation_bound_valuation_bound_construction
  by_contra! h_det_norm_lower_bound
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => M.v i (a (M.z i))
  obtain ⟨c, hc⟩ := hM.group i₀ (a (M.z i₀))
  have le : ∀ i, M.v i (a (M.z i)) ≤ b.1 c := fun i => by
    rw [← hc, ← hi₀]
    exact Finset.le_sup (f := fun i => M.v i (a (M.z i))) (Finset.mem_univ i)
  have c1 : 1 < b.1 c := h_det_norm_lower_bound.elim fun i hi => hi.trans_le (le i)
  have cp : 0 < b.1 c := zero_lt_one.trans c1
  have c0 : c ≠ 0 := by simpa using cp.ne'
  have smul_2 : ∀ e, b.1 e ≤ 1 → b.1 (c⁻¹ * e) < 1 := fun e he => by
    rw [map_mul, map_inv₀, inv_mul_lt_iff₀ cp, mul_one]
    exact he.trans_lt c1
  have hI : Integral M b.1 (c⁻¹ • d) (algebraMap Ω F c⁻¹ • a) D N := by
    refine ⟨fun e => ?_, derivation_smul_preserves ha _, hD, hp.smul cl _, fun i => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ cp]
      exact (hd e).trans (le_mul_of_one_le_left' c1.le)
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, hM.ext, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact le i
  obtain ⟨hs, -, hn⟩ := scaled_reduction L Ω F t ht hg X b S M hM _ _ D N hI fun l => smul_2 _ ((hd _).trans (b.b_algebraMap_le_one l))
  obtain ⟨w, hw, frame_derivative_formula, hr⟩ := hN₀ N hN _ hs fun β hβ => by
    obtain ⟨e, e0, -, he⟩ := (hM.par β).2.2 hβ
    refine (nat_literal_bound L Ω F t ht hg X b S M hM).2.1 _ _ _ (hn β hβ e he) ?_
    rw [witt_congruence_pair, map_zero, sub_zero, Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    refine smul_2 _ ?_
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (by simpa using e0))]
    exact hd e
  refine absurd (uniform_valuation_bound_valuation_bound_construction (w₀ + c • w) (add_mem hw₀ (Submodule.smul_mem _ _ ((iff_region_membership cl co hz _).1 hw)))) ?_
  rw [not_le, hi₀, hc, Finset.sup_lt_iff cp]
  intro i _
  have h1 := (hM.tocompatible_valuation_axioms.cast_zmod_eq_iff_dvd (hI.size i) (frame_derivative_formula i)).1 (congrFun hr i).symm
  have h2 : a₁ (M.z i) - (w₀ + c • w) * X.D (M.z i) =
      c • ((algebraMap Ω F c⁻¹ • a) (M.z i) - node_image X w (M.z i)) := by
    have : algebraMap Ω F c ≠ 0 := by simpa using c0
    simp only [Derivation.smul_apply, ev, derivation_add_mul_simp, Algebra.smul_def, map_inv₀, Algebra.algebraMap_self,
      RingHom.id_apply]
    field_simp
    ring
  rw [h2, hM.tocompatible_valuation_axioms.val_smul_valuation_order_reduction]
  exact mul_lt_of_lt_one_right cp h1

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
