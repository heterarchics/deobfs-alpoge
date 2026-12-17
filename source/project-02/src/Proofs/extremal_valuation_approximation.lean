import Proofs.valuation_approximation_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module IntermediateField Polynomial WithZero smooth_proper_integral_curve ultraproduct_valuation_hierarchy height_bound_conjectures_2
open scoped Classical LaurentSeries

namespace approximation_extremal_valuation
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem punctured_nhdb_image_power (P : place_type_measure_minkowski_constructions K L) {t : L} {a : K} (h : P.1 (t - algebraMap K L a) < 1) {q : K[X]} (hq : P.1 (aeval t q) < 1) :
    q.eval a = 0 := by
  obtain ⟨r, e⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  refine valuation_ball_uniqueness P (f := aeval t q) ?_ (by simpa using hq)
  have := congrArg (aeval t) e
  simp only [map_sub, map_mul, aeval_C, aeval_X] at this
  rw [this, map_mul]
  exact (mul_le_of_le_one_right' (valuation_polynomial_eval_bound_valuation_derivation_degree P (valuation_element_bound P h) r)).trans_lt h

theorem line_chart [IsAlgClosed K] [transcendence_cone_data K L] {t : L} (ht : K⟮t⟯ = ⊤) {x : place_type_measure_minkowski_constructions K L} (hx : ¬ x.1 t ≤ 1) : x.to_fin_conversion t = -1 ∧
    (∀ P ≠ x, P.1 t ≤ 1) ∧ ∀ P ≠ x, ∀ Q ≠ x, P.ev t = Q.ev t → P = Q := by
  obtain ⟨e, e1, e2⟩ := algebraically_closed_val_divisor_equiv ht
  have s : ∀ a, (e (some a)).1 (t - algebraMap K L a) < 1 := fun a => by
    have : (e (some a)).to_fin_conversion (t - algebraMap K L a) = 1 := by rw [← valuation_of_element, e2]; simp
    exact ((e (some a)).valuation_of_over_prime_positive fun c => by simp [c, place_type_measure_minkowski_constructions.to_fin_conversion] at this).1 (by omega)
  obtain ⟨_ | a, rfl⟩ := e.surjective x
  swap
  · exact (hx (valuation_element_bound _ (s a))).elim
  refine ⟨e1, fun P hP => ?_, fun P hP Q hQ h => ?_⟩
  · obtain ⟨_ | a, rfl⟩ := e.surjective P
    exacts [(hP rfl).elim, valuation_element_bound _ (s a)]
  · obtain ⟨_ | a, rfl⟩ := e.surjective P
    · exact (hP rfl).elim
    obtain ⟨_ | b, rfl⟩ := e.surjective Q
    · exact (hQ rfl).elim
    rw [place_type_measure_minkowski_constructions.valuation_residue_unique _ (s a), place_type_measure_minkowski_constructions.valuation_residue_unique _ (s b)] at h
    rw [h]

end approximation_extremal_valuation
open approximation_extremal_valuation

theorem pair_glue_result (_h : prop_level_11_valuation_approximation_hierarchy_3) : valuation_approximation_hierarchy.arith_definability_transfer := by
  intro K L _ _ _ _ _ _ F _ _ _ _ P ι m x y u f G hf
  obtain ⟨period_matrix_col0, between_points_inequality⟩ := (pole_instance.separable_polynomial_pair_statement_theorem F).1 P
  have ht : K⟮ι u⟯ = ⊤ := by
    rw [eq_top_iff, ← G.top, adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ F⟮u⟯ := hf.1 ▸ mem_top
    induction hz using adjoin_induction with
    | mem _ h => exact h ▸ mem_adjoin_simple_self K _
    | algebraMap c => exact G.const c ▸ IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ h h' => exact map_add ι _ _ ▸ add_mem h h'
    | inv _ _ h => exact map_inv₀ ι _ ▸ inv_mem h
    | mul _ _ _ _ h h' => exact map_mul ι _ _ ▸ mul_mem h h'
  obtain ⟨h1, h2, h3⟩ := line_chart ht fun c => hf.2.1 ((G.point u).1 c)
  have ne : ∀ j, y j ≠ x := fun j e => G.union_translated_tiles.1 ⟨j, e⟩
  have inj : Function.Injective fun j => (y j).ev (ι u) := fun a b e => G.union_translated_tiles.2 (h3 _ (ne a) _ (ne b) e)
  have scaling_factor_existence : ∀ j, aeval ((y j).ev (ι u)) f = 0 := fun j => by
    rw [← eval_map_algebraMap]
    refine punctured_nhdb_image_power (y j) ((y j).valuation_sub_algebra_map_lt_one (h2 _ (ne j))) ?_
    rw [← map_aeval_eq_aeval_map (φ := algebraMap F K) (ψ := ι) (RingHom.ext fun c => (G.const c).symm)]
    exact G.divisor _ ((hf.2.2.2 f).1 dvd_rfl) j
  refine ⟨period_matrix_col0.2 ⟨u, f, hf⟩, mem_bounded_iff_valuation_bound.2 fun Q => ?_, h1, inj, fun a => ⟨fun ha => ?_, fun ⟨j, e⟩ => e ▸ scaling_factor_existence j⟩⟩
  · rcases eq_or_ne Q x with rfl | c
    · rw [Q.v_factors_through_W fun c => by simp [c, place_type_measure_minkowski_constructions.to_fin_conversion] at h1, h1]
      simp
    · simpa [c] using h2 Q c
  · have mem : ∀ b : K, b ∈ (f.aroots K).toFinset ↔ aeval b f = 0 := fun b => by
      simp [hf.2.2.1.ne_zero]
    have : Finset.univ.image (fun j => (y j).ev (ι u)) = (f.aroots K).toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
        exact (mem _).2 (scaling_factor_existence j)
      · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
        refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
        rw [natDegree_map, (between_points_inequality u f hf).2, G.degree]
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 (this ▸ (mem a).2 ha)
    exact ⟨j, e.symm⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
