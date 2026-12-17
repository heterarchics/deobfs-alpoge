import Proofs.mean_value_inequality_2
import Proofs.valuation_subring_arith
import Proofs.geometric_height_conjecture

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open Polynomial IntermediateField NumberField Height height_bound_conjectures_2 Module main_theorems_and_valuation_conditions

variable (b : derivation_interpolation_data.main_structure) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
include b

theorem main_theorems_and_valuation_conditions.monic_splits_has_roots {P : Pair F} (σ : P.matrix_split_data E n) {u : P.C.field} {f : F[X]} (h : P.monic_polynomial_divisibility_characterization u f) :
    ∃ (U : σ.C.field) (α : Fin n → E), f.map (algebraMap F E) = ∏ j, (.X - C (α j)) ∧ Function.Injective α ∧ E⟮U⟯ = ⊤ ∧
      U ∉ stalk_image_subring σ.x.sequence_term ∧ ∀ j, integral_element_at_point (σ.y j).sequence_term (U - algebraMap E _ (α j)) := by
  obtain ⟨e, he, frame_derivative_formula, hp, inj, ht⟩ := valuation_subring_bijection_existence b σ.C
  obtain ⟨i, hi, top, hr⟩ := b.field_morphism_lift F E P.C σ.C σ.p σ.change
  have ev (p : F[X]) : i (aeval u p) = aeval (i u) (p.map (algebraMap F E)) :=
    map_aeval_eq_aeval_map (RingHom.ext fun a => (hi a).symm) p u
  have hg : E⟮i u⟯ = ⊤ := eq_top_iff.2 (top ▸ adjoin_le_iff.2 (by
    rintro _ ⟨g, rfl⟩
    obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F g).1 (h.1 ▸ mem_top)
    exact (mem_adjoin_simple_iff E _).2 ⟨_, _, by rw [map_div₀, ev, ev]⟩))
  have hx : i u ∉ stalk_image_subring σ.x.sequence_term := fun c => h.2.1 (σ.point ▸ (hr _ _).1.1 c)
  have m := h.2.2.1.map (algebraMap F E)
  have restrict_to_left_component (j) : (e (σ.y j).sequence_term).1.valuation (aeval (i u) (f.map (algebraMap F E))) < 1 := ev f ▸ (frame_derivative_formula _ _).1
    ((hr _ _).2.2 ((h.2.2.2 f).1 dvd_rfl _ (σ.divisor.ge ⟨j, rfl⟩)))
  have mu (j) := monic_poly_small_valuation_implies_T_in_W (e _).2 m (restrict_to_left_component j)
  choose α hα using fun j => (hp (σ.y j)).2 _ (mu j)
  have hα' (j) : (e (σ.y j).sequence_term).1.valuation (aeval (i u) (.X - C (α j) : E[X])) < 1 := by simpa using hα j
  have le (j l) (c : α j = α l) := valuation_ring_ordering_by_irreducible hg (e _).2 (mu j) (e _).2 (mu l) (irreducible_X_sub_C _) (hα' j) (c ▸ hα' l)
  have unit_embedding : Function.Injective α := fun j l c =>
    σ.injective (inj (e.injective (Subtype.ext (le_antisymm (le j l c) (le l j c.symm)))))
  refine ⟨i u, α, eq_of_monic_of_associated m (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    (associated_of_dvd_dvd ?_ (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C unit_embedding) fun j =>
      dvd_iff_isRoot.2 (eval_zero_of_aeval_zero (e _).2 (hα j) (restrict_to_left_component j)))), unit_embedding, hg, hx, fun j => (frame_derivative_formula _ _).2 (hα j)⟩
  obtain ⟨N, hN⟩ := irreducible_divisibility_power (p := ∏ j, (.X - C (α j))) m.ne_zero fun r hr' ⟨s, hs⟩ => by
    obtain ⟨W, hW, threshold_max_approximation_framework, l⟩ := exists_valuation_strict_on_ideal (ht _ _ hx) hr'.not_isUnit
    obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
    obtain rfl : (e z).1 = W := congrArg _ hz
    obtain ⟨j, rfl⟩ := σ.divisor.le (pair_membership_from_valuation b h ((hr z _).2.1 ((frame_derivative_formula _ _).2 (by
      rw [ev, hs, mul_comm, map_mul]; exact valuation_mul_lt_one_bivariate_polynomial_evaluation (aeval_fin_bot_in_adjoin hW threshold_max_approximation_framework s) l))))
    exact (irreducible_divisibility_from_valuation hW threshold_max_approximation_framework hr' l (hα' j)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  exact (((b.separable_polynomial_pair_statement_theorem F).1 P).2 u f h).1.map.squarefree.isRadical N _ hN

theorem main_theorems_and_valuation_conditions.valuation_bound_on_inserted_set {C : smooth_proper_integral_curve E} {x : C.pointed_stalk_hom} {y : Fin n → C.pointed_stalk_hom} {U : C.field} {α : Fin n → E}
    {i j : Fin n} {H : ℝ} (hα : α j ≠ α i) (hU : E⟮U⟯ = ⊤) (hx : U ∉ stalk_image_subring x.sequence_term)
    (hy : ∀ l, integral_element_at_point (y l).sequence_term (U - algebraMap E _ (α l))) (hH : pairwise_difference_log_height α ≤ H) :
    transcendence_approximation_property (insert x (Set.range y)) 1 H := by
  obtain ⟨e, he, frame_derivative_formula, -, -, ht⟩ := valuation_subring_bijection_existence b C
  have h0 := (_root_.map_ne_zero (algebraMap E C.field)).2 (sub_ne_zero.2 hα)
  obtain ⟨z, rfl⟩ : ∃ z, U = algebraMap E _ (α j - α i) * z + algebraMap E _ (α i) :=
    ⟨(U - algebraMap E _ (α i)) / algebraMap E _ (α j - α i), by field_simp; ring⟩
  have hz : z ∉ (e x.sequence_term).1 := fun c => hx ((he _ _).1 (add_mem (mul_mem ((e _).2 _) c) ((e _).2 _)))
  refine ⟨E, C.field, _, inferInstance, _, inferInstance, inferInstance, .id _, ![z, 0], .X 1, fun _ => rfl, by simp,
    ⟨adjoin_theta_is_top hU (add_mem (mul_mem (_root_.algebraMap_mem _ _) (subset_adjoin _ _ ⟨0, rfl⟩))
      (_root_.algebraMap_mem _ _)), MvPolynomial.X_ne_zero _, by simp, (MvPolynomial.totalDegree_X _).le⟩,
    ht _ _ (mt (he _ _).2 hz), ?_, ?_⟩
  · simpa [sum_log_height_coefficients, MvPolynomial.support_X] using (logHeight_nonneg _).trans hH
  · rintro _ (rfl | ⟨l, rfl⟩)
    · exact ⟨_, he _, .inl hz⟩
    refine ⟨_, he _, .inr ⟨(α l - α i) / (α j - α i), ?_, ?_⟩⟩
    · convert valuation_mul_lt_one_bivariate_polynomial_evaluation ((e _).2 (α j - α i)⁻¹) ((frame_derivative_formula _ _).1 (hy l)) using 2
      rw [map_div₀, map_inv₀, map_sub _ (α l)]; field_simp; simp; ring
    · rw [finrank_self, Nat.cast_one, one_mul, logHeight₁_div_eq_logHeight]
      convert (logHeight_comp_le ![(l, i), (j, i)] _).trans hH using 2
      exact List.ofFn_injective rfl

omit b in
theorem implication_to_modular_axioms_implications : derivation_interpolation_data.main_structure → genus_two_equivalence := fun b n hn => by
  have ne : (⟨1, hn⟩ : Fin n) ≠ ⟨0, two_pos.trans_le hn⟩ := by simp
  refine ⟨fun d ε B h F E _ _ _ _ _ P σ S hd g good m hm => ?_, fun h d => ?_⟩
  · obtain ⟨u, f, hf⟩ := ((b.separable_polynomial_pair_statement_theorem F).1 P).1.1 g
    obtain ⟨U, α, e, inj, hU, hx, hy⟩ := monic_splits_has_roots b σ hf
    have := (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 (h F E P u f α S hd hf e good)
    intro t s a s' a' h1 h2 h3 h4
    rw [σ.divisor] at h2 h3
    refine (height_bound_with_distinct_values b differential_operator_structure.log_valuation_sum_property_holds (inj.ne ne) hm hU hx hy t s a s' a' h1 h2 h3 h4).trans ?_
    rw [mul_assoc]
    gcongr
    refine this.trans ?_
    unfold bound
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨B, h⟩ := h d
    refine ⟨1, max 2 B, fun F E _ _ _ _ _ P σ S hd g good => ?_⟩
    obtain ⟨u, f, hf⟩ := ((b.separable_polynomial_pair_statement_theorem F).1 P).1.1 g
    obtain ⟨U, α, e, inj, hU, hx, hy⟩ := monic_splits_has_roots b σ hf
    refine valuation_bound_on_inserted_set b (inj.ne ne) hU hx hy
      (((div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 (h F E P u f α S hd hf e good)).trans ?_)
    unfold bound
    rw [Real.log_abs]
    gcongr <;> simp

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
