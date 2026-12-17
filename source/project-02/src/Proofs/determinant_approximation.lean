import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace determinant_approximation

theorem determinant_approximation_preservation {K : Type} [Field K] [Algebra ℂ K] (X : bounded_height_framework.V.extended_scheme_height_properties.auxiliary_polynomial_system_height_bound_transcendence ℂ K) (hV : evaluation_at_maximal_ideal)
    {n : ℕ} (y : Fin (X.M + 1) → ℂ) (b : Fin (X.M + 1)) (hy : is_special_point_height_valuation_transfer X y) (hb : y b ≠ 0)
    (M : Fin n → Fin n → K) (A : Fin n → Fin n → ℂ) (hM : ∀ i l, maps_to_approximation_maps X (M i l) y (A i l)) :
    maps_to_approximation_maps X (Matrix.of M).det y (Matrix.of A).det := by
  obtain ⟨q, ev, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hV ℂ K X y b hy hb
  choose hm he using fun i l => (homogeneous_form_eval_diophantine_approximation_main_2 (M i l) (A i l)).1 (hM i l)
  let N : Matrix (Fin n) (Fin n) (center_subring q) := Matrix.of fun i l => ⟨M i l, hm i l⟩
  have h1 : (center_subring q).val N.det = (Matrix.of M).det := by
    rw [AlgHom.map_det]
    congr 1
  have h2 : ev N.det = (Matrix.of A).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i l
    exact he i l
  rw [← h1]
  exact (homogeneous_form_eval_diophantine_approximation_main_2 _ _).2 ⟨N.det.2, h2⟩

end determinant_approximation

theorem determinant_approximation : prop_implication_k_schanuel_main := by
  intro hV hS h_exists_18 K _ _ X n b b' D D' z z' U U' W W' ψ ψ' hc hc'
  classical
  have hcont : ContinuousOn ψ U := hc.smooth.continuousOn
  have h1 : ContinuousOn (fun w => ψ w b') U := (continuous_apply b').comp_continuousOn hcont
  have extension_defect : IsOpen (U ∩ (fun w => ψ w b') ⁻¹' {0}ᶜ) :=
    h1.isOpen_inter_preimage hc.isOpen.1 isOpen_compl_singleton
  have h2 : ContinuousOn (fun w => (ψ w b')⁻¹ • ψ w) (U ∩ (fun w => ψ w b') ⁻¹' {0}ᶜ) :=
    ((h1.mono Set.inter_subset_left).inv₀ fun w hw => hw.2).smul (hcont.mono Set.inter_subset_left)
  have hSo : IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} := by
    have := h2.isOpen_inter_preimage extension_defect hc'.isOpen.2
    convert this using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_singleton_iff]
    tauto
  refine ⟨hSo, ?_⟩
  set S := {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} with h_s_def_3
  have hex : ∀ w, ∃ v, w ∈ S → v ∈ U' ∧ ψ' v = (ψ w b')⁻¹ • ψ w := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨h_intro_91, hb', hW'⟩ := hw
      obtain ⟨existence_special_eigenvector, -, -⟩ := hc.point w h_intro_91
      obtain ⟨v, frame_derivative_formula, h_psi_eq_3⟩ := hc'.surjective_cover _ hW' ((hS ℂ K X _ _ (inv_ne_zero hb')).1 existence_special_eigenvector)
        (by simp [hb'])
      exact ⟨v, fun _ => ⟨frame_derivative_formula, h_psi_eq_3⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose T hT using hex
  have complex_sign_to_zmod2 : ∀ w ∈ S, ∀ l, maps_to_approximation_maps X (z' l) (ψ w) (T w l) := by
    intro w hw l
    have h := hc'.value (T w) (hT w hw).1 l
    rw [(hT w hw).2] at h
    have h' := (hS ℂ K X _ (ψ w b') hw.2.1).2 _ _ h
    rwa [smul_inv_smul₀ hw.2.1] at h'
  have h_s_c_ne_zero := fun l => h_exists_18 K X n b D z U W ψ S (z' l) (fun w => T w l) hc hSo
    (fun w hw => hw.1) (fun w hw => complex_sign_to_zmod2 w hw l)
  have hdiff : ∀ l, ∀ w ∈ S, DifferentiableAt ℂ (fun w => T w l) w := fun l w hw =>
    ((h_s_c_ne_zero l).1.differentiableOn one_ne_zero).differentiableAt (hSo.mem_nhds hw)
  have hcomp : ∀ w ∈ S, ∀ v l, fderiv ℂ T w v l = fderiv ℂ (fun w => T w l) w v := by
    intro w hw v l
    have := fderiv_pi (φ := fun l x => T x l) (x := w) (fun l => hdiff l w hw)
    exact congrArg (fun f => f v l) this
  refine ⟨T, ?_⟩
  intro w h_intro_91 hb' hW'
  have hw : w ∈ S := ⟨h_intro_91, hb', hW'⟩
  obtain ⟨existence_special_eigenvector, hb1, -⟩ := hc.point w h_intro_91
  have hA : ∀ i l, maps_to_approximation_maps X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l) := by
    intro i l
    rw [hcomp w hw]
    exact (h_s_c_ne_zero l).2 w hw i
  refine ⟨(hT w hw).1, (hT w hw).2, differentiableAt_pi.2 fun l => hdiff l w hw, ?_, hA⟩
  have hd := determinant_approximation.determinant_approximation_preservation X hV (ψ w) b existence_special_eigenvector (by rw [hb1]; exact one_ne_zero)
    (fun i l => D i (z' l)) (fun i l => fderiv ℂ T w (Pi.single i 1) l) hA
  have det_bound_divisibility : (fderiv ℂ T w).det = (Matrix.of fun i l => fderiv ℂ T w (Pi.single i 1) l).det := by
    change LinearMap.det (fderiv ℂ T w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = _
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose]
    congr 1
  rw [det_bound_divisibility]
  exact hd

end bounded_height_framework.schanuel_main
