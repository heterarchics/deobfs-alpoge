module
public import Proofs.dual_transfer_instance
public import Proofs.smooth_frame_criterion

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace dual_valuation_lifting_dual_space_heights
open NumberField IsDedekindDomain Polynomial
open scoped NNReal

variable {L' K' F : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Field F] [Algebra dual_algebraic_closure_Q F]

theorem height_one_spectrum_transfer_dual_height_one_spectrum_transfer {g : ℕ} (s : ultrametric_data) (v : Valuation F ℝ≥0) (a' : L' →+* dual_algebraic_closure_Q) (ψ' : K' →+* F)
    (w' : HeightOneSpectrum (𝓞 L')) (T' : Fin g → K')
    (hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap dual_algebraic_closure_Q F (a' c)) (hw' : s.good_bound_structure_ackermann_iterate_bounds_3 a' w')
    (hG : valuation_subring_condition_Frame s.v v (ψ' ∘ T')) : height_one_spectrum_integral_condition w' T' (v.comap ψ').valuationSubring := by
  intro P
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ψ' (MvPolynomial.aeval T' P) = MvPolynomial.aeval (ψ' ∘ T') (P.map a') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
    ext c
    exact hsq c
  rw [homogeneous_form_eval_diophantine_approximation_main_2, hG, Finset.sup_le_iff, MvPolynomial.support_map_of_injective _ a'.injective]
  constructor
  · intro h d
    by_cases hd : d ∈ P.support
    · rw [← hw']
      simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le_one
  · intro h d _
    rw [MvPolynomial.coeff_map, hw']
    exact h d

end dual_valuation_lifting_dual_space_heights

open dual_valuation_lifting_dual_space_heights Polynomial in
theorem dual_valuation_lifting_dual_space_heights.main_result_from_hypothesis_dual_space_heights (hL : dual_transfer_property) : dual_prop_j_dual_space_heights_3 := by
  classical
  intro h_exists_base h_intro_53 h_transfer_7 L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g s v T φ hE
  obtain ⟨L', K', _, _, _, _, _, b, a', ψ', hcomp, hab, h_psi_prop_3, hψ, hS, complex_sign_to_zmod2⟩ :=
    hL h_exists_base h_transfer_7 L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g s v T (insert φ (Finset.univ.image T)) hE.place hE.frame.basis
  obtain ⟨w', hw'⟩ := (h_intro_53 L' a').2.1 s
  have h_symplectic_invariance : ∀ i, T i ∈ Set.range ψ' := fun i => hS (by simp)
  choose T' hT' using h_symplectic_invariance
  obtain ⟨φ', hφ'⟩ := hS (Finset.mem_insert_self _ _)
  have h_indep_family : ψ' ∘ T' = T := funext hT'
  have hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap dual_algebraic_closure_Q F (a' c) := fun c => congrArg (· c) h_psi_prop_3.1
  set O := (v.comap ψ').valuationSubring with h_def_open_set
  have hO : ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1 := fun x => by
    rw [h_def_open_set, Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have q_exists := Valuation.isEquiv_valuation_valuationSubring (v.comap ψ')
  have hbasis : dual_algebraic_independent_finite_adjoin L' T' := ((h_exists_base L' K' F a' ψ' h_psi_prop_3 g φ' T').1).2 (by rw [h_indep_family]; exact hE.frame.basis)
  have height_one_integral_cond : height_one_spectrum_integral_condition w' T' O :=
    height_one_spectrum_transfer_dual_height_one_spectrum_transfer s v a' ψ' w' T' hsq hw' (by rw [h_indep_family]; exact hE.gauss_norm)
  have h_valuation_surj : ∀ x : K', ∃ c : L', O.valuation x = O.valuation (algebraMap L' K' c) := by
    intro x
    obtain ⟨c, hc⟩ := complex_sign_to_zmod2 x
    refine ⟨c, (q_exists.val_eq).1 ?_⟩
    rw [Valuation.comap_apply, Valuation.comap_apply, hsq, hE.place.const, hc]
  have hres : ∀ x ∈ O, ∃ q : K'[X], (∀ i, q.coeff i ∈ O ∧
      q.coeff i ∈ IntermediateField.adjoin L' (Set.range T')) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hqc, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator⟩ := hE.coordinate_field_transcendental_separable (ψ' x) ((hO x).1 hx)
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure (Set.range T) = (Subfield.closure (Set.range T')).map ψ' := by
      rw [RingHom.map_field_closure, ← Set.range_comp, h_indep_family]
    have hlift : q ∈ Polynomial.lifts ψ' := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have h := (hqc n).1
      rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat] at h
      obtain ⟨d, -, hd⟩ := h
      exact ⟨d, hd⟩
    obtain ⟨q', rfl⟩ := Polynomial.mem_lifts _ |>.1 hlift
    refine ⟨q', fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hO, ← Polynomial.coeff_map]
      exact (hqc i).2
    · have h := (hqc i).1
      rw [Polynomial.coeff_map, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat] at h
      obtain ⟨d, hd, hde⟩ := h
      rw [← ψ'.injective hde]
      exact (Subfield.closure_le.2 fun y hy => IntermediateField.subset_adjoin L' _ hy) hd
    · rw [← map_one O.valuation, ← q_exists.lt_iff_lt, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      rwa [map_one]
    · rw [← map_one O.valuation, ← q_exists.val_eq, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map]
      rwa [map_one]
  obtain ⟨O', h_comap_bound, eventually_near_zero⟩ :=
    smooth_frame_approximation_height_bounds.valuation_ring_smooth_frame_criterion_smooth_frame_approximation_height_bounds_3 L' K' g w' O T' hbasis.1 hbasis.2 height_one_integral_cond h_valuation_surj hres
  refine ⟨L', K', _, _, _, _, _, b, a', ψ', w', O', T', φ', hcomp, hab, h_psi_prop_3, hψ, hw', eventually_near_zero, h_indep_family, hφ', fun x => ?_⟩
  rw [← SetLike.mem_coe, h_comap_bound]
  exact hO x

public theorem main_result_public_dual_space_heights : dual_prop_j_dual_space_heights_3 := dual_valuation_lifting_dual_space_heights.main_result_from_hypothesis_dual_space_heights dual_valuation_lifting_dual_space_heights.dual_instance_dual_height_one_spectrum_transfer

end bounded_height_framework.gaussian_theta_transformations.Dual
