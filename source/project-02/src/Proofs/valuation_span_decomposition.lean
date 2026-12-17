import Proofs.scaled_span_lattice
import Proofs.witt_vector_span_map
import Proofs.measure_valuation_scaling
import Proofs.valuation_cross_product

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem span_scalar_rewrite {F W : Type} [Field F] [AddCommGroup W] [Module F W] {V : ValuationSubring F} {S S' : Set W} {a : F}
    (h : Submodule.span V S = span_scaled_image V a S') (c : F) : span_scaled_image V c S = span_scaled_image V (c * a) S' :=
  le_antisymm (scaled_span_le_of_membership fun _ hs => smul_weighted_span_membership c (fun _ h => smul_mem_scaled_span _ h) (h ▸ Submodule.subset_span hs))
    (scaled_span_le_of_membership fun s hs => mul_smul c a s ▸ smul_span_membership c (fun _ h => smul_mem_scaled_span _ h) (h ▸ smul_mem_scaled_span a hs))

theorem root_of_valuation_subring {F : Type} [Field F] {V : ValuationSubring F} {a : F} {n : ℕ} (hn : 0 < n) (h : a ^ n ∈ V) :
    a ∈ V := by
  rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le hn.ne', V.valuation_le_one_iff] at h

section

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {ρ N : ℕ} {V : ValuationSubring K} {κ : Fin ρ → Ω}
  {E G G' : Set (multiplicative_submultiplicative K ρ)} {Λ : Set (K × K)} {p l : multiplicative_submultiplicative K ρ} {u x z m a θ : K}
  (h : Loc V N κ E G G' Λ p l u (x ^ N) z m) (hN : 0 < N) (hu : u ≠ 0) (hx : x ≠ 0) (ha : a ≠ 0)
include h hN hu hx ha

theorem Loc.low : span_scaled_image V a E ⊔ span_scaled_image V (a / (u * x)) G' = span_scaled_image V a (insert (x⁻¹ • p) E) := by
  have e : ∀ y ∈ span_scaled_image V (u * x ^ N) E, (a / (u * x)) • y ∈ span_scaled_image V a E := fun y =>
    smul_weighted_span_membership _ fun s => scaled_span_contains_rescaled ha <| by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 hN
      convert pow_mem (root_of_valuation_subring hN h.frobenius_twist_def) N using 1
      field_simp
      ring
  have e' : a • x⁻¹ • p = (a / (u * x) * u) • p := by
    rw [smul_smul]
    congr 1
    field_simp
  refine le_antisymm (sup_le (scaled_span_monotone_set (Set.subset_insert _ _)) (scaled_span_le_of_membership fun v frame_derivative_formula => ?_)) (scaled_span_le_of_membership ?_)
  · obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub v frame_derivative_formula)
    rw [smul_add]
    refine add_mem (smul_weighted_span_membership _ ?_ hy) (scaled_span_monotone_set (Set.subset_insert _ _) (e _ hy'))
    rintro _ rfl
    exact e' ▸ smul_mem_scaled_span a (Set.mem_insert _ _)
  · rintro _ (rfl | hs)
    · obtain ⟨y, hy, y', hy', e1⟩ := Submodule.mem_sup.1 h.gen
      rw [e', mul_smul, ← e1, smul_add, add_comm]
      exact Submodule.add_mem_sup (e _ hy') (smul_span_membership _ (fun _ => smul_mem_scaled_span _) hy)
    · exact Submodule.mem_sup_left (smul_mem_scaled_span a hs)

theorem Loc.high (hθ : θ ≠ 0) (h1 : ∀ g ∈ G, g.2 / (u * θ * x ^ N) ∈ V)
    (h2 : ∃ g ∈ G, g.2 ≠ 0 ∧ u * θ * x ^ N / g.2 ∈ V) : span_scaled_image V a (insert (x⁻¹ • p) E) ⊔ span_scaled_image V (a / (u * x ^ N / x)) G =
      span_scaled_image V a (insert ((θ * x) • l) (insert (x⁻¹ • p) E)) := by
  have key : ∀ g ∈ G, (a / (u * x ^ N / x)) • (g - g.2 • l) ∈ span_scaled_image V a (insert (x⁻¹ • p) E) := fun g hg => by
    refine smul_weighted_span_membership _ ?_ (h.sec g hg)
    rintro _ (rfl | hs)
    · have : z * x ^ 2 ∈ V := root_of_valuation_subring hN (by convert h.off_diagonal_block using 1; ring)
      convert valuation_ring_smul_mem this (smul_mem_scaled_span a (Set.mem_insert (x⁻¹ • p) E)) using 1
      simp only [smul_smul]
      congr 1
      field_simp
    · exact scaled_span_contains_rescaled ha (by convert root_of_valuation_subring hN h.frobenius_twist_def using 1; field_simp) (Or.inr hs)
  refine le_antisymm (sup_le (scaled_span_monotone_set (Set.subset_insert _ _)) (scaled_span_le_of_membership fun g hg => ?_)) (scaled_span_le_of_membership ?_)
  · rw [← sub_add_cancel g (g.2 • l), smul_add]
    refine add_mem (scaled_span_monotone_set (Set.subset_insert _ _) (key g hg)) ?_
    convert valuation_ring_smul_mem (h1 g hg) (smul_mem_scaled_span a (Set.mem_insert ((θ * x) • l) _)) using 1
    simp only [smul_smul]
    congr 1
    field_simp
  · rintro _ (rfl | hs)
    · obtain ⟨g, hg, g_at_base, g1⟩ := h2
      convert valuation_ring_smul_mem g1 (Submodule.add_mem_sup (neg_mem (key g hg)) (smul_mem_scaled_span (a / (u * x ^ N / x)) hg)) using 1
      rw [smul_sub, neg_sub, sub_add_cancel]
      simp only [smul_smul]
      congr 1
      field_simp
    · exact Submodule.mem_sup_left (smul_mem_scaled_span a hs)

end

open extended_scheme_cofinal_bounds.witt_vector_valuation_span integral_element_structure in
theorem main_result_inter_section_integral_section_main : base_and_condition_implies_result := by
  intro o hR hS L Ω K _ _ _ _ _ t x₀ hb hK A A' hA r κ ν P G G' Ψ N D full_reduction_construction admissible_degree_instances Q h q_bracket_bound pm_identity
  have := hK.closed
  have ht : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c e => by
    have := hA.edge_point
    rw [sub_eq_zero.1 e, show algebraMap Ω K (algebraMap L Ω c) = card_le_pow_self Ω c from rfl, hA.const] at this
    exact zero_ne_one this
  have t0 : t ≠ 0 := by simpa using ht 0
  obtain ⟨r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := hR K
  obtain ⟨k, hk⟩ := o.valuation_extension_property_via_adjoin.module_approximation L Ω t hb _ ν ⊤ h.combined_axioms
  obtain ⟨Y, hY⟩ := hk k le_rfl
  obtain ⟨Z, morphism_evaluation_at_points⟩ := h.monic_degree_bound
  set D₁ := D - admissible_degree_instances + Q + (k : ℚ) • ef K t with obtain_extra
  obtain ⟨H', h_apply_27⟩ := hS K _ (Y.image (up K)) G' D₁ ((k : ℚ) • ef K t) (D + -admissible_degree_instances) (by simpa [obtain_extra] using pm_identity)
    (by convert r2 _ _ q_bracket_bound (real_inequality_convexity k (ef K t) (by positivity) (r1 _ _)) using 1; rw [obtain_extra]; abel)
  obtain ⟨R, s1, s2⟩ := zmod4_eval_ring_hom (D + (N : ℚ) • -admissible_degree_instances - -admissible_degree_instances - D₁)
  obtain ⟨H, hH⟩ := hS K _ H' G (D₁ + R) D₁ (D + (N : ℚ) • -admissible_degree_instances - -admissible_degree_instances) (by simpa using s1)
    (by convert s2 using 1; abel)
  have key : ∀ b V, scheme_height_bounds.adjoin_simple_condition b.1 V → ∃ θ x p, ∃ l : multiplicative_submultiplicative K r, good_element_structure_derivation_valuation_approximation full_reduction_construction V θ ∧ good_element_structure_derivation_valuation_approximation (-admissible_degree_instances) V x ∧ x ∈ V ∧ ν b p ≤ 1 ∧
      (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ l.2 = 1 ∧
      (∀ a, good_element_structure_derivation_valuation_approximation D₁ V a → energy_vector H' V = span_scaled_image V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
      ∀ a, good_element_structure_derivation_valuation_approximation (D₁ + R) V a → energy_vector H V = span_scaled_image V a (insert ((θ * x) • l) (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
        ∀ g ∈ H, valuation_subring_ring_hom_quadratic_adjoin_valuation κ g ∈ span_scaled_image V a (ratio_pair A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
    intro b V hV
    obtain ⟨u, θ, x, z, m, p, l, unit_determinant_in_group, small_power_threshold, nested_aeval_evaluation_map, hp, hp', top, hl⟩ := h.loc b V hV
    obtain ⟨-, g1, g2, -⟩ := o.gen K V
    obtain ⟨special_powers_result, -, -, h_intro_64⟩ := special_element_powers_integral o.gen t0 b V ((o.valuation_extension_property_via_adjoin.under L Ω t hb K V).2 b hV) k
    have u0 := divisor_equiv_nonzero unit_determinant_in_group
    have x0 := divisor_equiv_nonzero nested_aeval_evaluation_map
    have xV := root_of_valuation_subring h.pos hl.frobenius_twist_def
    have low : ∀ a, good_element_structure_derivation_valuation_approximation D₁ V a → energy_vector H' V = span_scaled_image V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})) := fun a ga => by
      rw [h_apply_27 V a _ _ ga ((g2 _ _ k).1 special_powers_result) (divisor_equiv_mul unit_determinant_in_group nested_aeval_evaluation_map), ← hl.low h.pos u0 x0 (divisor_equiv_nonzero ga), Finset.coe_image]
      congr 1
      refine le_antisymm (scaled_span_le_of_membership ?_) (scaled_span_le_of_membership ?_)
      · rintro _ ⟨q, hq, rfl⟩
        rw [← up_map_scalar_commute t0 b k, div_mul_cancel₀ _ (pow_ne_zero _ h_intro_64)]
        exact smul_mem_scaled_span a ⟨_, norm_bound_implies_unit h.combined_axioms b ((hY b).1 q hq).2, rfl⟩
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨c, hc, e1⟩ := (hY b).2 _ trivial (unit_norm_scaling_bound h.combined_axioms b k he)
        rw [show a • up K e = (a / algebraMap Ω K (witt_vector_valuation_span.sup_det_log_bound b) ^ k) • up K (witt_vector_valuation_span.sup_det_log_bound b ^ k • e) by
          rw [up_commutes_with_smul, smul_smul, map_pow, div_mul_cancel₀ _ (pow_ne_zero k h_intro_64)], e1, up_finite_sum, Finset.smul_sum]
        exact sum_mem fun q hq => by
          rw [smul_comm]
          exact valuation_ring_smul_mem (hV _ (hc q)) (smul_mem_scaled_span _ (Set.mem_image_of_mem _ hq))
    refine ⟨θ, x, p, l, small_power_threshold, nested_aeval_evaluation_map, xV, hp, hp', hl.one, low, fun a ga => ?_⟩
    obtain ⟨a', a_i_in_sphere_radius_one⟩ := divisor_equiv_exists D₁ V
    have a0 := divisor_equiv_nonzero ga
    have n0 : u * θ * x ^ N ≠ 0 := mul_ne_zero (mul_ne_zero u0 (divisor_equiv_nonzero small_power_threshold)) (pow_ne_zero _ x0)
    have e1 := hH V a a' _ ga a_i_in_sphere_radius_one ((g1 _ _ (divisor_equiv_mul unit_determinant_in_group ((g2 _ _ N).1 nested_aeval_evaluation_map))).2.2.2 _ _ nested_aeval_evaluation_map).2
    rw [span_scalar_rewrite (low a' a_i_in_sphere_radius_one), div_mul_cancel₀ _ (divisor_equiv_nonzero a_i_in_sphere_radius_one)] at e1
    refine ⟨e1.trans (hl.high h.pos u0 x0 a0 (divisor_equiv_nonzero small_power_threshold) (fun g hg => (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V n0).1
      (top ▸ Finset.le_sup (f := fun g : multiplicative_submultiplicative K r => V.valuation g.2) hg)) ?_), fun g hg => ?_⟩
    · obtain ⟨g, hg, e⟩ := G.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => n0 <| by
        rw [e, Finset.sup_empty, bot_eq_zero] at top
        exact (map_eq_zero _).1 top.symm) fun g => V.valuation g.2
      have g_at_base : g.2 ≠ 0 := fun e' => n0 ((map_eq_zero V.valuation).1 (by rw [← top, e, e', map_zero]))
      exact ⟨g, hg, g_at_base, (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V g_at_base).1 (top.symm.trans e).le⟩
    have sub : ratio_pair A A' '' Ψ ⊆ ratio_pair A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c)) :=
      Set.image_mono (by simp)
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (e1.le (Submodule.subset_span hg))
    rw [← linear_map_from_kappa_apply, map_add]
    refine add_mem (linear_map_smul_span_membership _ ?_ hy) (linear_map_smul_span_membership _ (fun g hg => smul_weighted_span_membership _ (fun s hs => scaled_span_contains_rescaled a0 ?_ (sub hs))
      (hl.log g hg)) hy')
    · rintro _ (rfl | ⟨e, he, rfl⟩)
      · rw [map_smul, smul_smul]
        refine smul_weighted_span_membership _ (fun s hs => scaled_span_contains_rescaled a0 (root_of_valuation_subring h.pos ?_) (sub hs)) hl.loc_membership
        convert hl.mm using 1
        rw [← div_pow]
        congr 1
        field_simp
      · obtain ⟨c, hc, e2⟩ := morphism_evaluation_at_points b
        have := derivation_scaling_formula hA c (ht c) one_ne_zero 0 κ a0 a e
        rw [← map_smul, linear_map_from_kappa_apply, this]
        refine valuation_ring_smul_mem (by simpa [a0] using hV _ (e2 e he)) ?_
        rw [pow_zero, mul_one]
        exact smul_mem_scaled_span a ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc), rfl⟩
    · convert xV using 1
      field_simp
  refine ⟨H, H', D₁ + R, k, ⟨h.combined_axioms, fun b V hV => ?_, h.flat,
    Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c), fun V hV a ga g hg => ?_⟩, fun V hV a a' ga a_i_in_sphere_radius_one w => ?_⟩
  · obtain ⟨θ, x, p, l, small_power_threshold, nested_aeval_evaluation_map, xV, hp, hp', l1, -, e⟩ := key b V hV
    obtain ⟨a, ga⟩ := divisor_equiv_exists (D₁ + R) V
    refine ⟨a, θ, x, ga, small_power_threshold, nested_aeval_evaluation_map, xV, p, hp, hp', (a * θ * x) • l.1, (e a ga).1.trans ?_⟩
    rw [span_scaled_image, Set.image_insert_eq, Set.image_insert_eq, Set.image_image, Set.union_insert, Set.union_singleton,
      Set.insert_comm, smul_smul, smul_smul, div_eq_mul_inv, ← mul_assoc]
    congr 3
    exact Prod.ext rfl (by simp [l1])
  · obtain ⟨b, hV⟩ := (o.valuation_extension_property_via_adjoin.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, -, -, -, -, -, -, -, e⟩ := key b V hV
    have := (e a ga).2 g hg
    rwa [span_scaled_image, Set.image_image] at this
  · obtain ⟨b, hV⟩ := (o.valuation_extension_property_via_adjoin.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, small_power_threshold, nested_aeval_evaluation_map, -, -, -, l1, e', e⟩ := key b V hV
    have z : ∀ y ∈ Submodule.span V (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})), y.2 = 0 := fun y hy =>
      component_in_admissible_set (LinearMap.snd K _ _) (U := ⊥) (by rintro _ (rfl | ⟨e, -, rfl⟩) <;> simp [up]) hy
    rw [e' a' a_i_in_sphere_radius_one, (e a ga).1, span_scaled_image, span_scaled_image, scale_params.span_smul_membership_iff (divisor_equiv_nonzero a_i_in_sphere_radius_one), scale_params.span_smul_membership_iff (divisor_equiv_nonzero ga),
      inv_smul_smul₀ (divisor_equiv_nonzero a_i_in_sphere_radius_one), inv_smul_smul₀ (divisor_equiv_nonzero ga)]
    refine ⟨fun hw => ⟨z w hw, Submodule.span_mono (Set.subset_insert _ _) hw⟩, fun ⟨h0, hw⟩ => ?_⟩
    obtain ⟨c, y, hy, rfl⟩ := Submodule.mem_span_insert.1 hw
    have : (c : K) = 0 := by simpa [valuation_subring_smul_coeq, z y hy, l1, divisor_equiv_nonzero small_power_threshold, divisor_equiv_nonzero nested_aeval_evaluation_map] using h0
    rwa [valuation_subring_smul_coeq, this, zero_smul, zero_add]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
