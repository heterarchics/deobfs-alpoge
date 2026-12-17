module

public import Proofs.energy_bound_injectivity

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.height_lower_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding

open Classical in
theorem lower_bound_height_inequality (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (point_y_coordinate : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ inner_product_form (fibonacci_map_zmod_p (P : ℕ) (insert OnePoint.infty
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) point_y_coordinate)
    (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F) {δ δ' : ℝ}
    (hz : ∀ v, dist (z (int_to_onepoint_embedding P ν v)) ((w.core P).core_morphism_map (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ)
    (hzi : dist (z OnePoint.infty) ((w.core P).core_morphism_map (zc OnePoint.infty)) ≤ δ)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).core_morphism_map point_y_coordinate) ≤ δ') :
    b - ((k + 1) * δ * norm_from_origin y + δ' * ∑ v ∈ insert OnePoint.infty
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), norm_from_origin (zc v)) ≤
      inner_product_form (limit_of_frobenius_twists (P : ℕ) (insert OnePoint.infty (Finset.univ.image (int_to_onepoint_embedding P ν))) z
        ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) := insert OnePoint.infty
    (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) with h_c_def_3
  set modulus_exponent_shifted : Finset (OnePoint (algebraic_closure_zmod P)) := insert OnePoint.infty (Finset.univ.image (int_to_onepoint_embedding P ν)) with h_cast_left
  set r := entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) (K := algebraic_closure_zmod P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have h_hypothesis_4 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = int_to_onepoint_embedding P ν v := fun v => by
    rw [hr, cast_commutes_with_map]; rfl
  have h_r_infty : r OnePoint.infty = OnePoint.infty := by rw [hr]; simp [entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k]
  have hC : C.map r = modulus_exponent_shifted := by
    rw [h_c_def_3, h_cast_left, Finset.map_insert, h_r_infty, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun t => (w.core P).core_morphism_map (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
    rw [hr, cast_commutes_with_map]
  have e1 : inner_product_form (fibonacci_map_zmod_p (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) point_y_coordinate =
      inner_product_form (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ((w.core P).core_morphism_map point_y_coordinate) := by
    rw [scalar_map_padic_val_property.evaluation_form_invariant_under_reindexing w P C zc _ point_y_coordinate, hC, hs]
  have h_delta_nonneg_3 : 0 ≤ δ := dist_nonneg.trans hzi
  have delta_nonneg : 0 ≤ δ' := dist_nonneg.trans hy
  have extended_node_to_base : ∀ t ∈ modulus_exponent_shifted, dist (z t) (z' t) ≤ δ := by
    intro t ht
    rw [h_cast_left, Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨v, -, rfl⟩
    · have : z' OnePoint.infty = (w.core P).core_morphism_map (zc OnePoint.infty) := by
        rw [hz', ← h_r_infty]; beta_reduce; rw [hinv]
      rw [this]; exact hzi
    · have : z' (int_to_onepoint_embedding P ν v) = (w.core P).core_morphism_map (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
        rw [hz', ← h_hypothesis_4 v]; beta_reduce; rw [hinv]
      rw [this]; exact hz v
  have hcard : (modulus_exponent_shifted.card : ℝ) ≤ k + 1 := by
    have h1 : modulus_exponent_shifted.card ≤ (Finset.univ.image (int_to_onepoint_embedding P ν)).card + 1 := Finset.card_insert_le _ _
    have h2 : (Finset.univ.image (int_to_onepoint_embedding P ν)).card ≤ k := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := int_to_onepoint_embedding P ν)
    exact_mod_cast (h1.trans (by omega))
  have hlip : dist (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
      (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ≤ (k + 1) * δ := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    calc ∑ t ∈ modulus_exponent_shifted, dist (z t) (z' t) ≤ ∑ _t ∈ modulus_exponent_shifted, δ := Finset.sum_le_sum extended_node_to_base
      _ = modulus_exponent_shifted.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k + 1) * δ := mul_le_mul_of_nonneg_right hcard h_delta_nonneg_3
  have hn' : norm_from_origin (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ≤ ∑ v ∈ C, norm_from_origin (zc v) := by
    refine (norm_sum_le_sum_norm_probabilistic_independence_bounds _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show norm_from_origin ((w.core P).core_morphism_map (zc (Function.invFun r (r v)))) = norm_from_origin (zc v)
    rw [hinv]
    exact (Core.embedding_preserves_gram_and_norm (w.core P) (zc v) (zc v)).2
  have m1 := cross_inner_product_approx y (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
    (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
  have double_poly_map := cross_inner_product_approx (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y ((w.core P).core_morphism_map point_y_coordinate)
  rw [inner_symm_normed_cone_structure y, inner_symm_normed_cone_structure y] at m1
  have a1 := neg_abs_le (inner_product_form (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y -
    inner_product_form (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y)
  have a2 := neg_abs_le (inner_product_form (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y -
    inner_product_form (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ((w.core P).core_morphism_map point_y_coordinate))
  have hny := norm_nonneg_normed_cone_structure_3 y
  have choice_2_aI1_n1_le_k0_2T : norm_from_origin y * dist (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
      (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ≤ norm_from_origin y * ((k + 1) * δ) :=
    mul_le_mul_of_nonneg_left hlip hny
  have choice_a_n1_bound : norm_from_origin (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) * dist y ((w.core P).core_morphism_map point_y_coordinate) ≤
      (∑ v ∈ C, norm_from_origin (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((norm_nonneg_normed_cone_structure_3 _).trans hn')
  rw [e1] at hwit
  nlinarith

end spectral_character_approximation.global_zeta_properties.height_lower_bound
