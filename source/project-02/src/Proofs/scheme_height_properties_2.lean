import Proofs.adelic_minkowski_bound
noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open Module NumberField KaehlerDifferential smooth_proper_integral_curve
open Scheme (is_wth_power_form)
open scoped ENNReal NNReal
open place_degree_determinant adelic_product_formula_minkowski_bound
theorem adelic_product_formula_minkowski_bound : prop_a6_implication_chain := by
  intro hB h_intro_var_32 h_local_analytic_frac h_ae_linear hG limit_of_frobenius_twists hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' hA M n s hM
    hs b_mem_m
  obtain ⟨⟨hK', ht'⟩, -, bound_monotone_exponent⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  obtain ⟨hs', hint⟩ := bound_monotone_exponent n s
  replace hs' := hs' hs
  have valuation_ring_result : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨M', hM', hFG, -⟩ := h_intro_var_32 E K hK d t m ht d1 hd hm hA
  obtain rfl : M' = M := SetLike.coe_injective (hM'.trans hM.symm)
  obtain ⟨-, β, hβ, h_beta_first, h_graded_ring_cond⟩ := h_ae_linear E K M' n s hFG hs.1 b_mem_m fun φ hφ => (hs.2 φ).1 (hM ▸ hφ : φ ∈ kahler_span d m).1
  obtain ⟨f, hf, hsum⟩ := restrict_2 hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ h_beta_first
  rw [h_graded_ring_cond] at hsum
  have next_n_formula := fun σ => hG E K hK d t m ht d1 hd hm σ n s
  have defect_function := fun τ => hG L K' hK' d' _ m ht' valuation_ring_result hD' hm τ n fun j => algebraMap K K' (s j)
  have residue_field_alg_instance := fun σ => limit_of_frobenius_twists m n _ hm ((next_n_formula σ).2.2 hs)
  have hloc : ∀ (w : FinitePlace L) (c : Fin n → L), cone_bound_implication_chain d' (bounded_degree_set w) m (∑ j, c j • algebraMap K K' (s j)) ↔
      ∑ j, c j • algebraMap K K' (s j) ∈ Submodule.span (bounded_degree_set w) (.range fun i =>
        ∑ j, (β (f w)).map (algebraMap E L) i j • algebraMap K K' (s j)) := fun w c => by
    rw [h_local_analytic_frac E K hK d t m ht d1 hd hm L K' d' ha hd' hD' hA _ (((hB L).2 _).2 ⟨w, rfl⟩) _
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s j, hM ▸ b_mem_m j, rfl⟩)), ← hM]
    have h := (hβ (f w)).2
    rw [← hf w] at h
    simp only [Matrix.map_apply, map_is_span]
    refine SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)) _
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := span_comap_valuation_subring (K' := K') (bounded_degree_set w) (h ▸ Submodule.subset_span hx)
      rwa [← Set.range_comp] at h1
    · rintro _ ⟨i, rfl⟩
      exact span_comap_valuation_subring (bounded_degree_set w) (h.le (Submodule.subset_span ⟨i, rfl⟩))
  set g : (E →+* ℂ) → ℝ := fun σ => Real.log (hermite_minimum_norm m (character_integral_power_mean σ m s t)).toReal with hg
  have gc : ∀ σ, g (InfinitePlace.mk σ).embedding = g σ := fun σ => by
    rcases InfinitePlace.embedding_mk_eq σ with h | h
    · rw [h]
    · have e : character_integral_power_mean (ComplexEmbedding.conjugate σ) m s t = fun c => character_integral_power_mean σ m s t (star c) :=
        funext fun c => by rw [← (next_n_formula σ).2.1, star_star]
      simp only [hg, h, e, (residue_field_alg_instance σ).2.2.2.1]
  have hgs : ∑ w : InfinitePlace L, w.mult * g (w.embedding.comp (algebraMap E L)) = finrank E L * ∑ σ, g σ := by
    have e := main_approximation_theorem.extending_embeddings_to_complex E L fun v => g v.embedding
    rw [main_approximation_theorem.extending_embeddings_to_complex.sum_mult_infinite_place E] at e
    simp only [gc] at e
    rw [← e]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← gc, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  have total_coeff_degree : finrank E L * log_index_minus_sum M' m s t =
      ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) +
        ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E L (β (f w)).det)) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hgs, hsum, log_index_minus_sum]
    ring
  rw [total_coeff_degree]
  refine ⟨adelic_minkowski_bound hs' fun γ γ' h1 h2 h3 => add_le_add (Finset.sum_le_sum fun w _ => ?_)
    (finsum_le_finsum (singular_locus h3) (singular_locus hfin) fun w => ?_), fun hi h hV => ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := (residue_field_alg_instance (w.embedding.comp (algebraMap E L))).2.2.2.2.1 ((γ w).map w.embedding)
      (by rw [det_commutes_with_ring_hom_place_degree_determinant]; exact (_root_.map_ne_zero _).2 (h1 w).1) fun i => by
        rw [← hint]
        exact ((defect_function w.embedding).1 (γ w i)).trans_le ((h1 w).2 i _ w.mk_embedding)
    rwa [det_commutes_with_ring_hom_place_degree_determinant, InfinitePlace.norm_embedding_eq] at h
  · obtain ⟨c, hc, e⟩ := det_mem_valuation_subring_intermediate_field_integral_subalgebra (bounded_degree_set w) hs'.1 fun i => (hloc w _).1 ((h2 w).2 i)
    refine Real.log_le_log (FinitePlace.pos_iff.2 (h2 w).1) ?_
    rw [e, map_mul, det_commutes_with_ring_hom_place_degree_determinant]
    exact mul_le_of_le_one_left (apply_nonneg _ _) (((hB L).1 w c).1 hc)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    choose γ h0 h1 h2 using fun w : InfinitePlace L =>
      (residue_field_alg_instance (w.embedding.comp (algebraMap E L))).2.2.2.2.2 L w.embedding hi _ (div_pos hε hpos)
    have key := hV n _ γ (fun w => (β (f w)).map (algebraMap E L)) hs'
      (fun w => ⟨h0 w, fun i τ hτ => by
        have h := h1 w i
        rw [← hint] at h
        rw [← (defect_function τ).1]
        rcases InfinitePlace.mk_eq_iff.1 (w.mk_embedding.trans hτ.symm) with rfl | rfl
        · exact h
        · exact ((defect_function w.embedding).2.1 fun j => w.embedding (γ w i j)).trans_le h⟩)
      (fun w => ⟨by rw [det_commutes_with_ring_hom_place_degree_determinant]; exact (_root_.map_ne_zero _).2 (hβ _).1, fun i =>
        (hloc w _).2 (Submodule.subset_span ⟨i, rfl⟩)⟩) (by simpa only [det_commutes_with_ring_hom_place_degree_determinant] using hfin)
    simp only [det_commutes_with_ring_hom_place_degree_determinant] at key
    have h3 : ∑ w : InfinitePlace L, w.mult * -g (w.embedding.comp (algebraMap E L)) ≤
        ∑ w : InfinitePlace L, w.mult * (Real.log (w (γ w).det) + ε / finrank ℚ L) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (by simpa only [InfinitePlace.norm_embedding_eq] using h2 w) (Nat.cast_nonneg _)
    simp only [mul_add, Finset.sum_add_distrib] at h3
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_div_cancel₀ _ hpos.ne'] at h3
    linarith
end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
