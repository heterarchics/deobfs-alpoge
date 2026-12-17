import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace scaled_pair_decomposition_2

theorem module_map_invariance {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (β : S.dependent_pair_type) : M.computable_with_exp_bound (S.H_dominates_image β) = M.computable_with_exp_bound β := by
  ext a
  simp only [reduction_problem_data.computable_with_exp_bound, reduction_problem_data.Over, S.involution_is_identity, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem single_smul_2 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} (κ : Fin ρ → Ω) (g : F) (j : Fin ρ) :
    valuation_subring_ring_hom_quadratic_adjoin_valuation κ (g • ((Pi.single j 1 : Fin ρ → F), (0 : F))) = (algebraMap Ω F (κ j) * g, 0) := by
  simp [valuation_subring_ring_hom_quadratic_adjoin_valuation, Pi.single_apply, Algebra.smul_def]

theorem sum_decomposition_identity_scaled_pair_decomposition {F : Type} [Field F] {ρ : ℕ} (rank_bound_condition_rank_bound_group_action x g q τ : F) (a l : Fin ρ → F) (hτ : τ ≠ 0) :
    ∑ j, a j * (rank_bound_condition_rank_bound_group_action * (x / g * l j)) = rank_bound_condition_rank_bound_group_action * x * (q / g) + rank_bound_condition_rank_bound_group_action * (x * (τ * (∑ j, a j * l j - q) / g) / τ) := by
  have h : ∑ j, a j * (rank_bound_condition_rank_bound_group_action * (x / g * l j)) = rank_bound_condition_rank_bound_group_action * x / g * ∑ j, a j * l j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  by_cases hg : g = 0
  · simp [hg]
  · field_simp
    ring

theorem quotient_pair_dichotomy {F : Type} [Field F] (a D : F → F) (p q : F) (hq : q = a p / D p) :
    (q / (p / D p), 1 / (p / D p)) = ratio_pair a D p ∨ (q / (p / D p), 1 / (p / D p)) = 0 := by
  by_cases hp : p = 0
  · right; simp [hp]
  by_cases hD : D p = 0
  · right; simp [hD]
  left
  subst hq
  simp only [ratio_pair, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp

theorem scaled_pair_decomposition {F : Type} [Field F] (a D : F → F) (φ q gen k τ : F) (hτ : τ ≠ 0) (hφ : φ ≠ 0) (hD : D φ ≠ 0)
    (hk : k = τ * (a φ - q * D φ)) :
    (q / gen, 1 / gen) = (φ * (gen * D φ)⁻¹) • ratio_pair a D φ - (k * (gen * D φ)⁻¹ / τ, 0) := by
  by_cases hg : gen = 0
  · simp [hg]
  subst hk
  simp only [ratio_pair, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp

end scaled_pair_decomposition_2

open scaled_pair_decomposition_2 in
theorem implication_e_holds_extended_scheme_cofinal_bounds : prop_implication_d_extended_scheme_cofinal_bounds := by
  intro k valuation_extension_property_via_adjoin L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV i hi
  obtain ⟨β, hβ⟩ := valuation_extension_property_via_adjoin.centre L Ω F t hB E.X b S M hP.model.pre V hV
  set τ : Ω := t - algebraMap L Ω c with tau_def_proof
  obtain ⟨one_then_delta, hdt, hdc, hlift⟩ := hE.lift
  have h_gen_diff_eq_one : one_then_delta τ = 1 := by simp [tau_def_proof, hdt, hdc]
  have g_nonzero_tau : τ ≠ 0 := fun h => by simp [h] at h_gen_diff_eq_one
  have w_taylor_bound : algebraMap Ω F τ ≠ 0 := by simpa using g_nonzero_tau
  have a_tau_in_set : E.a (algebraMap Ω F τ) = 1 := by rw [hlift, h_gen_diff_eq_one, map_one]
  have h_dual_deriv_2 : E.X.D (algebraMap Ω F τ) = 0 := E.X.D.map_algebraMap τ
  have h_aeval_in_p : G β ≠ 0 := hG.eval_term.ne β
  obtain ⟨i', hi', hs⟩ := Finset.exists_mem_eq_sup d ⟨i, hi⟩ fun i => V.valuation i.s
  have log_height_upper_bound_height_bounds_and_monotonicity : V.valuation i'.s = V.valuation (G β) := by
    rw [← hs]; exact hd.size β V hβ
  have hs0 : i'.s ≠ 0 := by
    intro h; rw [h, map_zero, eq_comm, map_eq_zero] at log_height_upper_bound_height_bounds_and_monotonicity; exact h_aeval_in_p log_height_upper_bound_height_bounds_and_monotonicity
  have hu : G β / i'.s ∈ V := (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hs0).1 log_height_upper_bound_height_bounds_and_monotonicity.ge
  set T : Submodule V (F × F) :=
    Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • ratio_pair E.a E.X.D i''.φ} with hT
  have hdl : ∀ φ, (∃ j ∈ d, j.φ = φ) → ∀ z ∈ V, (G β * z) • ratio_pair E.a E.X.D φ ∈ T := by
    rintro φ ⟨j, hj, rfl⟩ z hz
    have hmem : i'.s • ratio_pair E.a E.X.D j.φ ∈ T := Submodule.subset_span ⟨i', hi', j, hj, rfl⟩
    have := T.smul_mem (⟨G β / i'.s * z, mul_mem hu hz⟩ : V) hmem
    convert this using 1
    change _ = (G β / i'.s * z) • i'.s • ratio_pair E.a E.X.D j.φ
    rw [smul_smul]
    congr 1
    field_simp
  have hcst : ∀ z ∈ V, (G β * (z / algebraMap Ω F τ), (0 : F)) ∈ T := by
    intro z hz
    obtain ⟨j, hj, h_base_result⟩ := hd.base
    have := hdl _ ⟨j, hj, h_base_result⟩ z hz
    convert this using 1
    simp only [ratio_pair, a_tau_in_set, h_dual_deriv_2, Prod.smul_mk, smul_eq_mul, zero_div, mul_zero]
    congr 1
    ring
  have hV' : ∀ β', (β' = β ∨ β' = S.H_dominates_image β) → ∀ a ∈ M.computable_with_exp_bound β', a ∈ V := by
    rintro β' (rfl | rfl) a ha
    · exact hβ a ha
    · exact hβ a (by rwa [module_map_invariance] at ha)
  have coeff_eval_eq : ∀ β', (β' = β ∨ β' = S.H_dominates_image β) → valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β') ∈ T := by
    intro β' hβ'
    have hO := hV' β' hβ'
    have hxx : par_or_unit M P β' ∈ V := by
      unfold par_or_unit; split_ifs
      · exact hO _ (hP.model.par β').1
      · exact V.one_mem
    set p := M.par β' with poly_map_exists
    set q := E.a p / E.X.D p with hq_def
    set gen := M.gen E.X β' with h_gen_def
    set A : F := ∑ j, E.κ j • lam β' j with ha_def_2
    have hw0 := hO _ (hc.lift β')
    set kronecker_delta_index := τ • (A - q) / gen with kronecker_def
    have hsplit : valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β') =
        (G β * par_or_unit M P β') • (q / gen, 1 / gen) + (G β * (par_or_unit M P β' * kronecker_delta_index / algebraMap Ω F τ), 0) := by
      simp only [valuation_subring_ring_hom_quadratic_adjoin_valuation, scaled_lift_vector_extended_scheme_cofinal_bounds, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, add_zero, Pi.smul_apply]
      rw [kronecker_def, Algebra.smul_def]
      refine Prod.ext ?_ ?_
      · simp only [Algebra.smul_def, ha_def_2]
        exact sum_decomposition_identity_scaled_pair_decomposition _ _ _ _ _ _ _ w_taylor_bound
      · ring
    rw [hsplit]
    refine T.add_mem ?_ (by simpa [mul_div_assoc] using hcst _ (mul_mem hxx hw0))
    by_cases hn : β' ∈ S.count_in_N
    · have hgen : gen = p / E.X.D p := by simp [h_gen_def, reduction_problem_data.gen, hn, poly_map_exists]
      rcases quotient_pair_dichotomy E.a E.X.D p q hq_def with h | h
      · rw [hgen, h]
        obtain ⟨j, hj, h_base_result⟩ := hd.node β' hn
        exact hdl _ ⟨j, hj, h_base_result⟩ _ hxx
      · rw [hgen, h, smul_zero]; exact T.zero_mem
    · obtain ⟨j, hj, phi_in_o, h_d, -, hinv⟩ := hd.smooth β' hn
      have hk := hO _ (hc.keep β' j.φ phi_in_o)
      have phi_bound : j.φ ≠ 0 := fun h => h_d (by simp [h])
      rw [scaled_pair_decomposition E.a E.X.D j.φ q gen (τ • (E.a j.φ - q * E.X.D j.φ)) (algebraMap Ω F τ) w_taylor_bound phi_bound h_d
        (Algebra.smul_def _ _)]
      rw [smul_sub]
      refine T.sub_mem ?_ ?_
      · rw [smul_smul, mul_assoc]
        exact hdl _ ⟨j, hj, rfl⟩ _ (mul_mem hxx (mul_mem (hO _ phi_in_o) (hO _ hinv)))
      · have := hcst _ (mul_mem hxx (mul_mem hk (hO _ hinv)))
        convert this using 1
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
        congr 1
        ring
  have hgen : ∀ x ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β, scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β)}), valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ x ∈ T := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨j, rfl⟩ | hx
    · rw [single_smul_2]
      have := hcst _ (hV (τ * E.κ j) (hc.base j))
      convert this using 1
      congr 1
      rw [map_mul]
      field_simp
    · rcases hx with rfl | rfl
      · exact coeff_eval_eq β (.inl rfl)
      · exact coeff_eval_eq _ (.inr rfl)
  have hmem : i.g ∈ energy_vector (g_image_finset d) V := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  rw [hd.span β V hβ] at hmem
  suffices h : ∀ x ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β, scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β)})), valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ x ∈ T from h _ hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero =>
    have h0 : valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ (0 : multiplicative_submultiplicative F ρ) = 0 := by ext <;> simp [valuation_subring_ring_hom_quadratic_adjoin_valuation]
    rw [h0]
    exact T.zero_mem
  | add x y _ _ hx hy => rw [← linear_map_from_kappa_apply, map_add]; exact T.add_mem hx hy
  | smul a x _ hx =>
    have : valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ (a • x) = a • valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ x := by
      change linear_map_from_kappa E.κ ((a : F) • x) = (a : F) • linear_map_from_kappa E.κ x
      exact map_smul _ _ _
    rw [this]; exact T.smul_mem a hx

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
