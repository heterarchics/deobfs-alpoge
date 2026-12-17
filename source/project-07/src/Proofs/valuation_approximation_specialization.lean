module
public import Proofs.integral_lift_descent_bounds
import Proofs.bivariate_taylor_divisibility
import Proofs.resultant_degree_bounds_3
import Proofs.transcendental_place_bound
import Proofs.valuation_transcendental_approximation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

private theorem residue_map_well_defined {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : upper_range_set F K) {f : K} (hf : f ∈ O.1) :
    O.1.valuation (f - algebraMap F K (valuation_apply_x O f)) < 1 := by
  have e : valuation_apply_x O f = (O.2.2 f hf).choose := by simp [valuation_apply_x, hf]
  rw [e]
  exact (O.2.2 f hf).choose_spec

private theorem valuation_approximation_unique {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : upper_range_set F K) {f : K} {c : F} (hf : f ∈ O.1) (h : O.1.valuation (f - algebraMap F K c) < 1) :
    valuation_apply_x O f = c := by
  by_contra kernel_nonzero
  have e : algebraMap F K (valuation_apply_x O f - c) =
      (f - algebraMap F K c) - (f - algebraMap F K (valuation_apply_x O f)) := by rw [map_sub]; ring
  have hlt : O.1.valuation (algebraMap F K (valuation_apply_x O f - c)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h (residue_map_well_defined O hf))
  rw [bounded_height_framework.valuation_transcendence_main.valuation_linear_independence_2.valuation_extends_to_extension O.2.1 (sub_ne_zero.2 kernel_nonzero)]
    at hlt
  exact lt_irrefl _ hlt

private theorem valuation_approximation_outside_ring {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : upper_range_set F K) {f : K} (hf : f ∉ O.1) : valuation_apply_x O f = 0 := by
  simp [valuation_apply_x, hf]

private theorem specialization_commutes_with_map_heights_valuations_kahler {k F : Type} [Field k] [Field F] (z : valuation_data_diophantine_approximation_framework_2 k F) (ι : k →+* F)
    (hz : ∀ c, z.val c = ι c) (G : k[X][X]) : spec z G = G.map (mapRingHom ι) := by
  have h1 : ∀ B : k[X], lift_polynomial_heights_valuations_kahler z B = B.map ι := fun B => by
    ext n
    rw [lift_polynomial_heights_valuations_kahler, finsetSum_coeff, coeff_map]
    simp only [coeff_monomial, hz]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [notMem_support_iff.mp hn, map_zero]
  ext1 n
  rw [spec, finsetSum_coeff, coeff_map]
  simp only [coeff_monomial, h1]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, coe_mapRingHom, Polynomial.map_zero]

private theorem encard_preimage_bound {α β : Type} (f : α → β) (T : Finset β) {m : ℕ∞}
    (hm : ∀ b, (f ⁻¹' {b}).encard ≤ m) : (f ⁻¹' (T : Set β)).encard ≤ (T.card : ℕ∞) * m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    rw [Finset.coe_insert, Set.insert_eq, Set.preimage_union, Finset.card_insert_of_notMem hb]
    calc (f ⁻¹' {b} ∪ f ⁻¹' (T : Set β)).encard ≤ (f ⁻¹' {b}).encard + (f ⁻¹' (T : Set β)).encard :=
          Set.encard_union_le _ _
      _ ≤ m + (T.card : ℕ∞) * m := add_le_add (hm b) ih
      _ = ((T.card + 1 : ℕ) : ℕ∞) * m := by push_cast; ring

private theorem iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (k x : ℕ) : x ≤ G^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hx : x ≤ G x :=
      le_trans (le_trans (by omega : x ≤ x + 2) (Nat.le_self_pow (by omega) _)) (hG.2 x)
    exact le_trans hx (ih _)

private theorem count_scaled (g : ℕ) : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ (g + 2) ^ (g + 2) := by
  rcases lt_or_ge g 3 with h | h
  · interval_cases g <;> norm_num
  · calc 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ 2 * g * (1 + g + g ^ 2 * (2 * g)) := by
          gcongr; omega
      _ ≤ (g + 2) ^ 5 := by ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 5)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem min_poly_preserved_by_prim_part {k K : Type} [Field k] [DecidableEq k] [Field K] [Algebra k K]
    {P : k[X][X]} {t y : K}
    (hM : entropy_axioms_full P t y) : entropy_axioms_full P.primPart t y := by
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  have total_coeff_degree : P.primPart.natDegree = P.natDegree := natDegree_primPart P
  refine ⟨hM.transcendental, hM.adjoin_eq, ?_, total_coeff_degree ▸ hM.natDegree_pos, total_coeff_degree ▸ hM.natDegree_eq⟩
  have bounded_integral_power_and_root := hM.root
  rw [eq_C_content_mul_primPart P, eval₂_mul, eval₂_C] at bounded_integral_power_and_root
  refine (mul_eq_zero.1 bounded_integral_power_and_root).resolve_left fun h => hM.transcendental ⟨P.content, hc, ?_⟩
  simpa using h

private theorem degree_bound_preserved_by_prim_part {k : Type} [Field k] [DecidableEq k] {P : k[X][X]} {g : ℕ}
    (hP0 : P ≠ 0) (total_coeff_degree : bounded_bivariate_polynomial P g) : bounded_bivariate_polynomial P.primPart g := by
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  refine ⟨(natDegree_primPart P).symm ▸ total_coeff_degree.1, fun i => ?_⟩
  by_cases hq : P.primPart.coeff i = 0
  · rw [hq, natDegree_zero]; exact Nat.zero_le _
  · have e : P.coeff i = P.content * P.primPart.coeff i := by
      conv_lhs => rw [eq_C_content_mul_primPart P]
      rw [coeff_C_mul]
    refine le_trans (natDegree_le_of_dvd (dvd_mul_left _ _) ?_) (e ▸ total_coeff_degree.2 i)
    exact mul_ne_zero hc hq

theorem main_result_instance_heights_valuations_kahler_2 : lift_preserves_prop_d_heights_valuations_kahler := by
  classical
  intro complex_sign_to_zmod2 alg_elem_in_bot_over_alg_closed hgen theta_series_eq G G' hlift F₀ F K _ _ _ _ _ _ _ P t y g hC total_coeff_degree hM
  set ι := algebraMap F₀ F with hι
  let z : valuation_data_diophantine_approximation_framework_2 F₀ F := ⟨⊤, ι.comp (⊤ : Subring F₀).subtype⟩
  have hz : ∀ c, z.val c = ι c := fun c => by
    simp only [valuation_data_diophantine_approximation_framework_2.val]
    split_ifs with h
    · rfl
    · exact absurd (Subring.mem_top c) h
  have h_ih_result_3 : ∀ Γ, has_basis_decomposition z Γ := fun Γ =>
    ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩
  have hspec : spec z P = P.map (mapRingHom ι) := specialization_commutes_with_map_heights_valuations_kahler z ι hz P
  have h_m_le_z : entropy_axioms_full (spec z P) t y := hspec ▸ hM
  obtain ⟨K₀, _, _, t₀, y₀, hC₀, h_continuous_bound⟩ :
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀),
        transcendental_extension_with_trivial_residues_heights_valuations_kahler F₀ K₀ ∧ entropy_axioms_full P t₀ y₀ := by
    rcases alg_elem_in_bot_over_alg_closed F₀ P with h | ⟨Γ, hΓ⟩
    · exact h
    · exact absurd h_m_le_z (hΓ F z (h_ih_result_3 Γ) K t y hC)
  have gen_bound : kaehler_differential_rank F K = kaehler_differential_rank F₀ K₀ := by
    obtain ⟨Γ, hΓ⟩ := hgen F₀ K₀ P t₀ y₀ hC₀ h_continuous_bound
    exact hΓ F z (h_ih_result_3 Γ) K t y h_m_le_z
  have hP0 : P ≠ 0 := fun h => by simpa [h] using h_continuous_bound.natDegree_pos
  set Q := P.primPart with hQ
  have m_q_transpose_inv : entropy_axioms_full Q t₀ y₀ := min_poly_preserved_by_prim_part h_continuous_bound
  have const_in_ideal : bounded_bivariate_polynomial Q g := degree_bound_preserved_by_prim_part hP0 total_coeff_degree
  set singular_point := {p : F₀ × F₀ | Q.evalEval p.1 p.2 = 0 ∧ (derivative Q).evalEval p.1 p.2 = 0}
    with h_preimage_covering
  have h_singular_encard_bound : singular_point.encard ≤ (g ^ 2 * (2 * g - 1) : ℕ) := by
    have := bounded_height_framework.valuation_transcendence_main.namespace_valuation_transcendence_main F₀ K₀ Q t₀ y₀ g m_q_transpose_inv const_in_ideal (isPrimitive_primPart P)
    exact_mod_cast this
  have lead_coeff_ne_zero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  set S : Set F₀ := {0} ∪ {a | P.leadingCoeff.eval a = 0} ∪ Prod.fst '' singular_point with hS
  have hroots : {a | P.leadingCoeff.eval a = 0}.encard ≤ g := by
    have e : {a | P.leadingCoeff.eval a = 0} = (P.leadingCoeff.roots.toFinset : Set F₀) := by
      ext a; simp [mem_roots lead_coeff_ne_zero]
    rw [e, Set.encard_coe_eq_coe_finsetCard]
    have h1 := (Multiset.toFinset_card_le P.leadingCoeff.roots).trans (card_roots' _)
    have h2 : P.leadingCoeff.natDegree ≤ g := total_coeff_degree.2 _
    exact_mod_cast h1.trans h2
  have val_le_one : S.encard ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
    calc S.encard ≤ ({0} ∪ {a | P.leadingCoeff.eval a = 0} : Set F₀).encard +
          (Prod.fst '' singular_point).encard :=
          Set.encard_union_le _ _
      _ ≤ (1 + g : ℕ∞) + (g ^ 2 * (2 * g - 1) : ℕ) := by
          gcongr
          · exact (Set.encard_union_le _ _).trans (by rw [Set.encard_singleton]; gcongr)
          · exact Set.encard_image_le _ _ |>.trans h_singular_encard_bound
      _ = (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by push_cast; ring
  have h_finite_2 : S.Finite := Set.finite_of_encard_le_coe val_le_one
  have logHeight_nat_bound : (P.map (mapRingHom ι)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (Polynomial.map_injective ι ι.injective) P
  have hfr : finrank F⟮t⟯ K = P.natDegree := by rw [← hM.natDegree_eq, logHeight_nat_bound]
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (by rw [hfr, ← logHeight_nat_bound]; exact hM.natDegree_pos)
  have w_forall_c : ∀ c : F,
      ((fun O : upper_range_set F K => valuation_apply_x O t) ⁻¹' {c}).encard ≤ ((2 * g : ℕ) : ℕ∞) := by
    intro c
    refine ((complex_sign_to_zmod2 F K).2 t hM.transcendental hfin c).trans ?_
    have : finrank F⟮t⟯ K ≤ g := hfr ▸ total_coeff_degree.1
    exact_mod_cast Nat.mul_le_mul_left 2 this
  set B : Set (upper_range_set F K) := (fun O : upper_range_set F K => valuation_apply_x O t) ⁻¹' (ι '' S) with hB
  have b_le_g_sub_u : B.encard ≤ G' g := by
    have h_frobenius : (ι '' S).Finite := h_finite_2.image ι
    have e : ι '' S = (h_frobenius.toFinset : Set F) := (Set.Finite.coe_toFinset h_frobenius).symm
    have h1 := encard_preimage_bound (fun O : upper_range_set F K => valuation_apply_x O t) h_frobenius.toFinset w_forall_c
    rw [← e] at h1
    have h2 : (h_frobenius.toFinset.card : ℕ∞) ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← e]
      exact (Set.encard_image_le _ _).trans val_le_one
    have h3 : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ G' g :=
      (count_scaled g).trans ((hlift.1.2 g).trans ((iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hlift.1 98 (G g)).trans
        (by rw [← Function.iterate_succ_apply]; exact hlift.2 g)))
    calc B.encard ≤ (h_frobenius.toFinset.card : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := h1
      _ ≤ ((1 + g + g ^ 2 * (2 * g - 1) : ℕ) : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * g * (1 + g + g ^ 2 * (2 * g - 1)) : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast h3
  refine ⟨K₀, inferInstance, inferInstance, t₀, y₀, B, hC₀, h_continuous_bound, gen_bound.symm, b_le_g_sub_u, ?_, ?_⟩
  · intro P' t' y' hM'
    obtain ⟨Γ, hΓ⟩ := theta_series_eq F₀ P P' ⟨K₀, inferInstance, inferInstance, t₀, y₀, t', y', h_continuous_bound, hM'⟩
    obtain ⟨t'', y'', h⟩ := hΓ F z (h_ih_result_3 Γ) K t y h_m_le_z
    exact ⟨t'', y'', specialization_commutes_with_map_heights_valuations_kahler z ι hz P' ▸ h⟩
  · intro O hO a b ha hb
    have quotient_mv_poly_prop : ∀ c ∈ S, valuation_apply_x O t = ι c → False := fun c hc he => hO ⟨c, hc, he.symm⟩
    have ht : t ∈ O.1 := by
      by_contra h
      exact quotient_mv_poly_prop 0 (by simp [hS]) (by rw [valuation_approximation_outside_ring O h, map_zero])
    have hlc : P.leadingCoeff.eval a ≠ 0 := fun h => quotient_mv_poly_prop a (by simp [hS, h]) ha.symm
    have hypotheses_imply_all_satisfying : O.1.valuation (t - algebraMap F K (ι a)) < 1 := by
      rw [ha]; exact residue_map_well_defined O ht
    have forall_c_f0 : ∀ c : F₀,
        (P.map (mapRingHom ι)).leadingCoeff.eval (ι c) = ι (P.leadingCoeff.eval c) := by
      intro c
      rw [leadingCoeff_map_of_injective (Polynomial.map_injective ι ι.injective), coe_mapRingHom,
        eval_map, eval₂_at_apply]
    have hy : y ∈ O.1 := by
      by_contra h
      have := bounded_height_framework.valuation_transcendence_main.height_bound_implication_chain.uniform_bounded_zero_set_bound.valuation_leading_coeff_vanishes O.2 hM.root ht h hypotheses_imply_all_satisfying
      rw [forall_c_f0, map_eq_zero] at this
      exact hlc this
    have hyb : O.1.valuation (y - algebraMap F K (ι b)) < 1 := by
      rw [hb]; exact residue_map_well_defined O hy
    have pos_semidef_sum : P.evalEval a b = 0 := by
      have := bounded_height_framework.valuation_transcendence_main.height_bound_implication_chain.uniform_bounded_zero_set_bound.valuation_zero_implies_eval_zero O.2 hM.root ht hy hypotheses_imply_all_satisfying hyb
      rwa [map_mapRingHom_evalEval, map_eq_zero] at this
    have hcont : P.content.eval a ≠ 0 := by
      intro h
      apply hlc
      rw [eq_C_content_mul_primPart P, leadingCoeff_mul, leadingCoeff_C, eval_mul, h, zero_mul]
    have h_morphism_eval_3 : Q.evalEval a b = 0 := by
      rw [eq_C_content_mul_primPart P, evalEval_mul, evalEval_C] at pos_semidef_sum
      exact (mul_eq_zero.1 pos_semidef_sum).resolve_left hcont
    have deriv_nonzero : (derivative Q).evalEval a b ≠ 0 := fun h =>
      quotient_mv_poly_prop a (Or.inr ⟨(a, b), ⟨h_morphism_eval_3, h⟩, rfl⟩) ha.symm
    obtain ⟨h_valuation_subring, h_exists_6, ht₀, hy₀, taylor_instance, h_last_obtained⟩ := bounded_height_framework.valuation_transcendence_main.bivariate_taylor_expansion_instance
      F₀ K₀ Q t₀ y₀ hC₀ m_q_transpose_inv (isPrimitive_primPart P) a b h_morphism_eval_3 deriv_nonzero
    exact ⟨⟨h_valuation_subring, h_exists_6⟩, valuation_approximation_unique _ ht₀ taylor_instance,
      valuation_approximation_unique _ hy₀ h_last_obtained⟩

end valuation_height_bounds_4.heights_valuations_kahler
