import Proofs.scaled_span_lattice
import Proofs.measure_valuation_scaling

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

open integral_element_structure in
theorem prop_imp_chain_i_holds : braid_monodromy_implication_chain := by
  intro K _ _
  have h0 : modular_form_existence_property (0 : lattice_integral_closure K) := ⟨{1}, fun V => by simp [divisor_valuation_zero]⟩
  have h1 : ∀ D D' : lattice_integral_closure K, modular_form_existence_property D → modular_form_existence_property D' → modular_form_existence_property (D + D') := fun D D' ⟨S, h⟩ ⟨S', h'⟩ =>
    ⟨(S ×ˢ S').image fun p => p.1 * p.2, fun V => by
      rw [S_bound_add_le_shift, h, h', Finset.sup_image, Finset.sup_product_left, mul_comm, ← scale_params.sup_mul_distributes]
      exact Finset.sup_congr rfl fun a _ => by simp [mul_comm (S'.sup _), ← scale_params.sup_mul_distributes]⟩
  have h2 : ∀ (q : ℚ) (D : lattice_integral_closure K), 0 ≤ q → modular_form_existence_property D → modular_form_existence_property (q • D) := fun q D hq ⟨S, h⟩ => by
    choose f hf using fun s : K => IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.den_pos
    refine ⟨S.image f, fun V => value_group_pow_injective q.den_ne_zero ?_⟩
    obtain ⟨s, hs, e⟩ := S.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => divisor_valuation_ne_zero D V (by
      simp [h, e, bot_eq_zero])) V.valuation
    have : (S.image f).sup V.valuation = V.valuation (f s) :=
      le_antisymm (Finset.sup_le fun a ha => by
        obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        rw [← value_group_pow_le_iff q.den_ne_zero, ← map_pow, ← map_pow, hf, hf, map_pow, map_pow]
        exact pow_le_pow_left₀ zero_le (e ▸ Finset.le_sup ha') _) (Finset.le_sup (Finset.mem_image_of_mem _ hs))
    rw [this, ← map_pow, hf, map_pow, ← e, ← h, ← valuation_nsmul_divisor, ← valuation_nsmul_divisor, smul_smul, Rat.den_mul_eq_num,
      ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  refine ⟨fun ι _ s => ?_, h1, h2, fun D => ?_⟩
  · rw [mk_word]
    split_ifs
    · exact ⟨_, valuation_single_divisor _⟩
    · exact h0
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, h0, by simpa using h0⟩
  | add f g hf hg =>
    obtain ⟨⟨D, a, b⟩, D', a', b'⟩ := And.intro hf hg
    exact ⟨D + D', h1 _ _ a a', by convert h1 _ _ b b' using 1; abel⟩
  | single S q =>
    refine ⟨|q| • Finsupp.single S 1, h2 _ _ (abs_nonneg q) ⟨_, valuation_single_divisor S⟩, ?_⟩
    convert h2 _ _ (sub_nonneg.2 (le_abs_self q)) ⟨_, valuation_single_divisor S⟩ using 1
    simp [sub_smul]

theorem span_image2_eq_smul {K W : Type} [Field K] [AddCommGroup W] [Module K W] {V : ValuationSubring K} {S : Finset K} {a : K}
    (ha : a ≠ 0) (h : S.sup V.valuation = V.valuation a) (G : Set W) :
    Submodule.span V (Set.image2 (· • ·) (S : Set K) G) = span_scaled_image V a G := by
  refine le_antisymm (Submodule.span_le.2 ?_) (scaled_span_le_of_membership fun g hg => ?_)
  · rintro _ ⟨s, hs, g, hg, rfl⟩
    exact scaled_span_contains_rescaled ha ((valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V ha).1 (h ▸ Finset.le_sup hs)) hg
  · exact component_in_admissible_set (LinearMap.toSpanSingleton K W g) (fun s hs => Submodule.subset_span ⟨s, hs, g, hg, rfl⟩)
      ((mem_valuation_ideal_iff V S a).2 h.ge)

open integral_element_structure in
theorem prop_b_holds_integral_section_main : representable_as_sum := by
  intro K W _ _ _ _ G₁ G₂ D D₁ D₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
  refine ⟨Finset.image₂ (· • ·) S₁ G₁ ∪ Finset.image₂ (· • ·) S₂ G₂, fun V u u₁ sum_problem_instance_parameters g g₁ g₂ => ?_⟩
  rw [energy_vector, Finset.coe_union, Submodule.span_union, Finset.coe_image₂, Finset.coe_image₂,
    span_image2_eq_smul (div_ne_zero (divisor_equiv_nonzero g) (divisor_equiv_nonzero g₁)) (by rw [← h₁, valuation_sub_div, map_div₀, divisor_equiv_iff_valuation_eq.1 g, divisor_equiv_iff_valuation_eq.1 g₁]),
    span_image2_eq_smul (div_ne_zero (divisor_equiv_nonzero g) (divisor_equiv_nonzero g₂)) (by rw [← h₂, valuation_sub_div, map_div₀, divisor_equiv_iff_valuation_eq.1 g, divisor_equiv_iff_valuation_eq.1 g₂])]

open integral_element_structure in
theorem degree_injection_implies_bounded_matrix_bound_integral_section_main_3 : degree_injection_implies_bounded_matrix_bound_integral_section_main_2 := by
  intro o L Ω K _ _ _ _ _ t x hb hK B hI
  have := hK.closed
  have approx_construction : ∀ (D : lattice_integral_closure K) (S : Finset K), (∀ V, Over L Ω V → weight_function_sieve_bilinear_intersection_axioms D V = S.sup V.valuation) → bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B D := by
    intro D S h N hN
    have hS : ∃ s ∈ S, s ≠ 0 := by
      by_contra! h0
      refine divisor_valuation_ne_zero D ⊤ ?_
      rw [h ⊤ fun _ => trivial]
      exact le_zero_iff.1 (Finset.sup_le fun s hs => by simp [h0 s hs])
    rw [hI.symm, (equivalent_characters.valuation_eventually_max (D' := Finsupp.single ⟨S, hS⟩ 1) fun V hV =>
      (h V hV).trans (valuation_single_divisor ⟨S, hS⟩ V).symm).right hI, hI.symm]
    exact hI.effective_hilbert_nullstellensatz_char_zero_reduction_valuation _ N hN
  refine ⟨fun D ⟨S, h⟩ => approx_construction D S fun V _ => h V, fun r G G' D D' ε e M hS he hM =>
    approx_construction _ (G'.image (e.coord (Fin.last r).castSucc)) fun V hV => ?_⟩
  have last : ∀ w, e.repr w (Fin.last _) = w.2 := fun w =>
    LinearMap.congr_fun (e.ext (f₁ := e.coord (Fin.last _)) (f₂ := LinearMap.snd K _ _) fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Basis.coord_apply, Basis.repr_self, he.2]
        simp
      · rw [Basis.coord_apply, Basis.repr_self, he.1]
        simp [up, (Fin.castSucc_lt_last i).ne]) w
  obtain ⟨y, hy⟩ := divisor_equiv_exists (M (Fin.last r).castSucc) V
  obtain ⟨u, hu⟩ := divisor_equiv_exists D V
  obtain ⟨u', hu'⟩ := divisor_equiv_exists D' V
  have u0 := divisor_equiv_nonzero hu
  have h_in_span_5 := divisor_equiv_nonzero hu'
  have residual_vector := divisor_equiv_nonzero hy
  rw [S_bound_add_le_shift, valuation_sub_div, ← divisor_equiv_iff_valuation_eq.1 hy, ← divisor_equiv_iff_valuation_eq.1 hu, ← divisor_equiv_iff_valuation_eq.1 hu', ← map_div₀, ← map_mul]
  refine le_antisymm ((mem_valuation_ideal_iff V _ _).1 ?_) (Finset.sup_le fun a ha => ?_)
  · obtain ⟨w, hw, h1, h2⟩ := hM.1 V hV _ y hy
    have := component_in_admissible_set (e.coord (Fin.last r).castSucc) (U := energy_vector (G'.image (e.coord (Fin.last r).castSucc)) V)
      (fun s hs => Submodule.subset_span (Finset.mem_image_of_mem _ hs)) ((hS V hV u u' hu hu' (u⁻¹ • w)).2
        ⟨by rw [Prod.smul_snd, ← last, h1 _ (Fin.castSucc_lt_last _), smul_zero], by rwa [smul_inv_smul₀ u0]⟩)
    convert this using 1
    simp only [map_smul, Basis.coord_apply, h2, smul_eq_mul]
    ring
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h1, h2⟩ := (hS V hV u u' hu hu' (u'⁻¹ • g)).1 (by rw [smul_inv_smul₀ h_in_span_5]; exact Submodule.subset_span hg)
    have := hM.2 V hV _ y _ hy ⟨_, h2, fun j hj => by
      rw [show j = Fin.last _ from Fin.ext (by have := j.2; simp [Fin.lt_def] at hj ⊢; omega), last, Prod.smul_snd, h1,
        smul_zero], rfl⟩
    refine (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V (mul_ne_zero (div_ne_zero residual_vector u0) h_in_span_5)).2 ?_
    convert this using 1
    simp only [map_smul, Basis.coord_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
