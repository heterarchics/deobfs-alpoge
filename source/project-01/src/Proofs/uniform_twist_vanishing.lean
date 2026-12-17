module
public import Proofs.graded_complex_coefficient_chain

@[expose] public section

universe u

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open graded_complex

theorem twist_bound_implies (hacyc : existence_of_preimage_property_graded_flatness_complex_2.{u}) (hdiff : inductive_step_property_graded_flatness_complex.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : graded_complex ι B) (q : ℕ) (m : ℤ)
    (h_const_apply : ∀ l, C.twist q l < m + Fintype.card ι) :
    C.decomposition_property_graded_complex_exactness q (Fintype.card ι) m := by
  intro c e hc hhom _ _
  have house_zero_eq_zero_house_function_and_theta_polynomials : alternating_sum_over_subsets c = 0 := by
    funext J
    by_contra left_kernel_of_one_minus_eps
    have := ((hdiff ι B _ _ (C.twist_shift q m) c).1 hc).card_eq J (by simpa using left_kernel_of_one_minus_eps)
    have := J.card_le_univ
    omega
  obtain ⟨b, hb, b_is_homogeneous, hbc⟩ := hacyc ι B _ (Fintype.card ι) (C.twist_shift q m) c hc hhom house_zero_eq_zero_house_function_and_theta_polynomials
    (fun _ l => by simp only [twist_shift]; linarith [h_const_apply l])
  refine ⟨b, 0, hb, b_is_homogeneous, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hbc, apply_diff_matrix]

theorem uniform_bound_existence_theorem (reduce_polynomial_identity_to_S : backward_descent_property_graded_flatness_complex_2.{u}) (hacyc : existence_of_preimage_property_graded_flatness_complex_2.{u})
    (hdiff : inductive_step_property_graded_flatness_complex.{u}) : uniform_bound_property_graded_flatness_complex_2.{u} := by
  intro ι B _ _ _ _ C n m d₀ hn hex h_const_apply
  have key : ∀ s k, k + s = Fintype.card ι - n → C.decomposition_property_graded_complex_exactness k (n + k) m := by
    intro s
    induction s with
    | zero =>
      intro k hk
      have hk' : n + k = Fintype.card ι := by omega
      rw [hk']
      subst hk
      exact twist_bound_implies hacyc hdiff C _ m (by simpa using h_const_apply)
    | succ s ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      exact reduce_polynomial_identity_to_S ι B C k (n + k) m d₀ (by omega) (fun h => hex k (by omega))
        (by simpa [Nat.add_assoc] using h1)
  simpa using key (Fintype.card ι - n) 0 (by omega)

theorem twist_bounded_below {ι B : Type u} [Fintype ι] [CommRing B] (C : graded_complex ι B) :
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ q ≤ Fintype.card ι, ∀ l, C.twist q l < m + Fintype.card ι := by
  refine ⟨(∑ q ∈ Finset.range (Fintype.card ι + 1), ∑ l, |C.twist q l|) + 1 - Fintype.card ι,
    fun m hm q hq l => ?_⟩
  have h1 : |C.twist q l| ≤ ∑ l', |C.twist q l'| :=
    Finset.single_le_sum (f := fun l' => |C.twist q l'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
  have h2 : ∑ l', |C.twist q l'| ≤
      ∑ q' ∈ Finset.range (Fintype.card ι + 1), ∑ l', |C.twist q' l'| :=
    Finset.single_le_sum (f := fun q' => ∑ l', |C.twist q' l'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  linarith [le_abs_self (C.twist q l)]

theorem uniform_bound_implies_eventual_vanishing (h : uniform_bound_property_graded_flatness_complex_2.{u}) : eventual_vanishing_property_graded_flatness_complex_2.{u} := by
  intro ι B _ _ _ _ C d₀ hex
  obtain ⟨n₀, hn₀⟩ := twist_bounded_below C
  exact ⟨n₀, fun m hm n hn => h ι B C n m d₀ hn (fun j hj => hex j (by omega))
    (hn₀ m hm _ (Nat.sub_le _ _))⟩

theorem uniform_bound_implies_base_change_vanishing (h : uniform_bound_property_graded_flatness_complex_2.{u}) : base_change_eventual_vanishing_graded_flatness_complex_2.{u} := by
  intro ι B _ _ _ _ C
  obtain ⟨n₀, hn₀⟩ := twist_bounded_below C
  exact ⟨n₀, fun B' _ φ d₀ hex m hm n hn => h ι B' (C.map_graded_complex φ) n m d₀ hn
    (fun j hj => hex j (by omega)) (hn₀ m hm _ (Nat.sub_le _ _))⟩

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
