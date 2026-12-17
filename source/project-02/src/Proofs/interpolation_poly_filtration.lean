module

public import Proofs.artin_hasse_witt_vectors

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial

variable {ι : Type} [DecidableEq ι]

private theorem poly_map_commutes_with_ring_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : ι × ι × ι × ι → R) (T : Finset ι) (i j l : ι) :
    (branch_polynomial_from_map r T i j l).map f = branch_polynomial_from_map (f ∘ r) T i j l := by
  unfold branch_polynomial_from_map
  split_ifs <;> simp

private theorem interpolation_product_equals_one {k : Type} [Field k] {a : ι → k} {T : Finset ι}
    {i j l l' : ι} (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) (hl : l ≠ l') :
    (branch_polynomial_from_map (cross_ratio_quadruple a) T i j l').eval (cross_ratio_quadruple a (l, i, j, i)) *
      (if l' ∈ T then cross_ratio_quadruple a (j, i, l, l') else cross_ratio_quadruple a (l', i, l', l)) = 1 := by
  have hji : a j - a i ≠ 0 := sub_ne_zero.2 (ha.ne hij.symm)
  have hll : a l - a l' ≠ 0 := sub_ne_zero.2 (ha.ne hl)
  unfold branch_polynomial_from_map
  split_ifs with h
  · simp only [eval_sub, eval_X, eval_C, cross_ratio_quadruple]
    field_simp
    ring
  · have hli : a l' - a i ≠ 0 := sub_ne_zero.2 (ha.ne fun e => h (by rwa [e]))
    have hll' : a l' - a l ≠ 0 := sub_ne_zero.2 (ha.ne hl.symm)
    simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C, cross_ratio_quadruple]
    field_simp
    ring

private theorem aeval_interpolation_polynomial_formula {k K : Type} [Field k] [Field K] [Algebra k K] {a : ι → k}
    {T : Finset ι} {i j l : ι} (t : K) (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) :
    aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
        (branch_polynomial_from_map (cross_ratio_quadruple a) T i j l) =
      if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
      else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i) := by
  have hinj := (algebraMap k K).injective
  have hji : algebraMap k K (a j) - algebraMap k K (a i) ≠ 0 :=
    sub_ne_zero.2 (hinj.ne (ha.ne hij.symm))
  unfold branch_polynomial_from_map
  split_ifs with h
  · simp only [map_sub, aeval_X, aeval_C, cross_ratio_quadruple, map_div₀]
    field_simp
    ring
  · have hli : algebraMap k K (a l) - algebraMap k K (a i) ≠ 0 :=
      sub_ne_zero.2 (hinj.ne (ha.ne fun e => h (by rwa [e])))
    simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, cross_ratio_quadruple, map_div₀]
    field_simp
    ring

private theorem constant_plus_linear_in_level_set {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A) {c₀ c₁ : A} (h₀ : c₀ ∈ F.level 2) (h₁ : c₁ ∈ F.level 1) :
    C c₀ + C c₁ * X ∈ filtered_polynomial_submodule F 2 := by
  refine fun m => ⟨fun hm => ?_, fun hm => ?_⟩
  · interval_cases m
    · simpa [coeff_C, coeff_C_mul_X] using h₀
    · simpa [coeff_C, coeff_C_mul_X] using h₁
    · simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    simp

private theorem interpolation_poly_in_filtration_level {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A) {r : ι × ι × ι × ι → A} {T : Finset ι} {i j l : ι}
    (opaque_X_property_from_group_data : l ∈ T → r (l, i, j, i) ∈ F.level 1) (hout : l ∉ T → r (j, i, l, i) ∈ F.level 1) :
    branch_polynomial_from_map r T i j l ∈ filtered_polynomial_submodule F 2 := by
  have one_mem (n : ℕ) : (1 : A) ∈ F.level n := F.mono (Nat.zero_le n) F.one_mem
  unfold branch_polynomial_from_map
  split_ifs with h
  · convert constant_plus_linear_in_level_set F (F.mono (by norm_num) (neg_mem (opaque_X_property_from_group_data h))) (one_mem 1)
      using 1
    simp [sub_eq_neg_add]
  · convert constant_plus_linear_in_level_set F (one_mem 2) (neg_mem (hout h)) using 1
    simp [sub_eq_add_neg]

theorem witt_vector_ring_properties_hold : witt_vector_ring_properties :=
  fun _ _ _ => ⟨fun _ _ _ _ => poly_map_commutes_with_ring_hom, fun _ _ _ _ _ _ _ _ ha hij hi hl =>
    interpolation_product_equals_one ha hij hi hl, fun _ _ _ _ _ _ _ _ _ _ t ha hij hi =>
    aeval_interpolation_polynomial_formula t ha hij hi, fun _ _ _ _ _ F _ _ _ _ _ opaque_X_property_from_group_data hout =>
    interpolation_poly_in_filtration_level F opaque_X_property_from_group_data hout⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
