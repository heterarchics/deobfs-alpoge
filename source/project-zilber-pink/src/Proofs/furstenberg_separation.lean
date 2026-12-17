import Mathlib
import Proofs.galois_matrix_data

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.GL.gl_separation_existence

noncomputable section

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.GL

theorem exists_integer_matrix_lattice {D : quaternion_structure} {T : ℝ} {N : Fin D.n → ℕ} {z : Fin D.n → ℂ}
    {g : Fin D.n → Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : ∀ (i : Fin D.n) (r s : Fin 2), (∃ k : ℤ, g i r s = k) ∧ |g i r s| ≤ T)
    (h2 : ∀ i, (g i).det = N i) (h3 : morse_condition D.quadratic_form_bound_span D.a D.main_structure_valuation_subgroup_factorization g z) :
    ∃ g' : gl_int_matrix D.n, bounded_matrix_config D T N g' z := by
  obtain ⟨k, hk⟩ : ∃ k : gl_int_matrix D.n, ∀ (i : Fin D.n) (r s : Fin 2), g i r s = (k i r s : ℝ) :=
    ⟨fun i => Matrix.of fun r s => Classical.choose (h1 i r s).1,
      fun i r s => Classical.choose_spec (h1 i r s).1⟩
  have hg : toR k = g := by
    funext i
    ext r s
    simp [toR, Matrix.map_apply, hk]
  refine ⟨k, fun i r s => ?_, fun i => ?_, ?_⟩
  · rw [← hk]
    exact (h1 i r s).2
  · have e : ((k i).det : ℝ) = ((N i : ℤ) : ℝ) := by
      rw [Int.cast_natCast, ← h2 i, ← hg]
      simp [toR, Matrix.det_fin_two]
    exact_mod_cast e
  · rw [hg]
    exact h3

theorem eventually_one_le : ∀ᶠ m in good_element_structure_graded_factorization_step, 1 ≤ m :=
  Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    (eventually_ge_atTop 1)

theorem gl_property_instance : ideal_geometry_conjectures.GL.contradiction_implies_main_result := by
  intro H n quadratic_form_bound_span a main_structure_valuation_subgroup_factorization h_idempotent_11 index_membership_2 ε hε
  classical
  let D : quaternion_structure := ⟨n, quadratic_form_bound_span, a, main_structure_valuation_subgroup_factorization, h_idempotent_11, index_membership_2⟩
  by_contra kernel_nonzero
  have key : ∀ c : ℝ, ∃ T : ℝ, 1 ≤ T ∧ ∃ (N : Fin n → ℕ) (pure_shimura_bounds_composite_structure : Finset (Fin n → ℂ)),
      (∀ z ∈ pure_shimura_bounds_composite_structure, ∃ g : gl_int_matrix D.n, bounded_matrix_config D T N g z) ∧
      c * T ^ ε < (pure_shimura_bounds_composite_structure.card : ℝ) ∧ ∀ p ∈ pure_shimura_bounds_composite_structure, ¬ is_good_embedding_p_adic_galois_framework quadratic_form_bound_span a main_structure_valuation_subgroup_factorization p := by
    intro c
    by_contra h'
    apply kernel_nonzero
    refine ⟨c, fun T hT N pure_shimura_bounds_composite_structure pure_shimura_hypothesis hc => ?_⟩
    by_contra h''
    refine h' ⟨T, hT, N, pure_shimura_bounds_composite_structure, fun z hz => ?_, hc, fun p hp hA => h'' ⟨p, hp, hA⟩⟩
    obtain ⟨g, h1, h2, h3⟩ := pure_shimura_hypothesis z hz
    exact exists_integer_matrix_lattice (D := D) h1 h2 h3
  choose T analytic_approx_3 N pure_shimura_bounds_composite_structure pure_shimura_hypothesis hc hA using fun m : ℕ => key (m : ℝ)
  choose G hG using pure_shimura_hypothesis
  let T' : ℕ → ℝ := fun m => max (T m) m
  let S : finite_set_sequence_pair D.n 0 := fun m => (pure_shimura_bounds_composite_structure m).image (fun z => (z, (0 : Fin 0 → ℂ)))
  let g : gl_poly_matrix D.n := fun m x => if h : x.1 ∈ pure_shimura_bounds_composite_structure m then G m x.1 h else 0
  refine H D T' N S g ?_ ?_ ?_
  · refine ⟨?_, fun m => le_trans (analytic_approx_3 m) (le_max_left _ _)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) good_element_structure_graded_factorization_step atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    have hx1 : x.1 ∈ pure_shimura_bounds_composite_structure m := by
      rw [← hzx]
      exact hz
    have hg : g m x = G m x.1 hx1 := dif_pos hx1
    rw [hg]
    obtain ⟨h1, h2, h3⟩ := hG m x.1 hx1
    exact ⟨⟨fun i r s => le_trans (h1 i r s) (le_max_left _ _), h2, h3⟩, hA m x.1 hx1⟩
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [eventually_one_le] with m hm
    have hcard : (S m).card = (pure_shimura_bounds_composite_structure m).card :=
      Finset.card_image_of_injective _ (fun z w h => congrArg Prod.fst h)
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h_one_le_t_pow_2 : 1 ≤ T m ^ ε := Real.one_le_rpow (analytic_approx_3 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) h_one_le_t_pow_2
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (analytic_approx_3 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

theorem loc_monotone_in_refinement {n : ℕ} {T : ℕ → ℝ} {S S' : finite_set_sequence_pair n 0} (hs : good_decomposition_data_basis_existence_decomposition S' S) :
    Loc T S ≤ Loc T S' := by
  intro μ hμ
  have hμ' : μ ∈ loc_approximating_set T S := hμ
  show μ ∈ loc_approximating_set T S'
  intro η hη
  obtain ⟨C, hC⟩ := hμ' η hη
  exact ⟨C, hC.mono fun m hm => by
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, fun x hx => hc x (hs m hx)⟩⟩

theorem local_stability_under_furstenberg_existence : ideal_geometry_conjectures.GL.loc_stability_existence := by
  intro n T S hS
  let K : Set ℕ := {k | ∃ S' : finite_set_sequence_pair n 0, good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ Module.finrank ℚ (Loc T S') = k}
  have kernel_nonzero : K.Nonempty := ⟨_, S, fun _ => subset_rfl, hS, rfl⟩
  have hbdd : BddAbove K := by
    refine ⟨n, ?_⟩
    rintro k ⟨S', -, -, rfl⟩
    calc Module.finrank ℚ (Loc T S') ≤ Module.finrank ℚ (Fin n → ℚ) := Submodule.finrank_le _
      _ = n := Module.finrank_fin_fun ℚ
  obtain ⟨S', hs, hb, hk⟩ := Nat.sSup_mem kernel_nonzero hbdd
  refine ⟨S', hs, hb, fun S'' hs' hb' => ?_⟩
  have hle : Loc T S' ≤ Loc T S'' := loc_monotone_in_refinement hs'
  have hfin : Module.finrank ℚ (Loc T S'') ≤ Module.finrank ℚ (Loc T S') := by
    rw [hk]
    exact le_csSup hbdd ⟨S'', fun m => (hs' m).trans (hs m), hb', rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le hle hfin).symm

theorem log_sq_le_four_over_eta_sq_x_eta (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (4 / η ^ 2) * x ^ η := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div (by linarith) (by linarith)
  have h2 : (x ^ (η / 2)) ^ 2 = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have eta_bound : η ≠ 0 := hη.ne'
  calc Real.log x ^ 2 ≤ (x ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (4 / η ^ 2) * (x ^ (η / 2)) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [h2]

theorem gl_separation_existence_corollary : ideal_geometry_conjectures.GL.separation_existence_statement := by
  intro hP D T N S g hT h_extra_50 h_growth_conditions_2 hMax
  classical
  let F : Finset (Fin D.n) → finite_set_sequence_pair D.n 0 := fun P m =>
    (S m).filter (fun x => Finset.univ.filter (fun j => (x.1 j).im ≤ auxiliary_structure_hypotheses_transcendence_flatness_framework T m) = P)
  obtain ⟨P, S', hs, hb, hsF⟩ := hP (X D.n 0) T hT.1 S (Finset (Fin D.n)) F h_growth_conditions_2
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  refine ⟨S', hs, hb, fun j hj => Filter.Eventually.of_forall fun m x hx => ?_⟩
  have hxF := Finset.mem_filter.mp (hsF m hx)
  by_contra hle'
  have hle : (x.1 j).im ≤ auxiliary_structure_hypotheses_transcendence_flatness_framework T m := not_lt.mp hle'
  have h_mem_p : j ∈ P := by
    rw [← hxF.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  apply hj
  rw [← hMax S' hs hb]
  show _ ∈ loc_approximating_set T S'
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [holds_respects_refinement h_extra_50 hs] with m' hm'
  refine ⟨0, fun y hy => ?_⟩
  have primitive_recursive_primitive_recursive_approximation_3 := Finset.mem_filter.mp (hsF m' hy)
  have h_im_le_flatness : (y.1 j).im ≤ auxiliary_structure_hypotheses_transcendence_flatness_framework T m' := by
    have hmem : j ∈ Finset.univ.filter (fun j => (y.1 j).im ≤ auxiliary_structure_hypotheses_transcendence_flatness_framework T m') := by
      rw [primitive_recursive_primitive_recursive_approximation_3.2]
      exact h_mem_p
    exact (Finset.mem_filter.mp hmem).2
  have hpos : 0 < (y.1 j).im := ((hm' y hy).1.2.2.2 j).2.2.1
  have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin D.n → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
      (y.1 j).im := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'
  rw [hsum, sub_zero, abs_of_pos hpos]
  exact h_im_le_flatness.trans (log_sq_le_four_over_eta_sq_x_eta η hη (T m') (hT.2 m'))

end

end ideal_geometry_conjectures.GL.gl_separation_existence
