module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.weighted_homogeneous_decomp_2
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.graded_localization_algebra bounded_height_framework.ring_localization_derivation bounded_height_framework.gaussian_theta_transformations Fintype
open scoped Nat

variable {g : ℕ}

private theorem height_monotone_height_bounds_and_integral_closure {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant b y x := by
  obtain ⟨P, hP, hb, hx⟩ := h
  exact ⟨P, hP, (bounded_poly_closure_properties_holds (Option τ) (Option τ) a b P P).1 hab hb, hx⟩

private theorem growth_function_product_sum_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem iterate_growing_func_geq_id {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : ∀ n, b ≤ G^[n] b
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iterate_growing_func_geq_id hG b n).trans (growth_function_product_sum_bound hG _)

private theorem iterate_growth_function_monotone_simultaneous_vanishing_lift {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (iterate_growing_func_geq_id hG b k)

private theorem aeval_preserves_subring_simultaneous_vanishing_lift {K ι : Type} [CommRing K] (S : Subring K) (v : ι → K) (boolean_component_weight : ∀ l, v l ∈ S)
    (P : MvPolynomial ι ℤ) : aeval v P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (boolean_component_weight l)

theorem valuation_kernel_bound {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hA : group_hypotheses_conjunction G) {s : ℕ}
    (log_height_upper_bound_height_bounds_and_monotonicity : bounded_sized_family s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, main_estimates_and_descent s (H i)) (h_alg_indep_apply : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (valuation_bound_submodule_2 : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hV : flatness_divisibility G) [LinearOrder ι] (hg : ∀ i, algebraically_independent_graded_localization_algebra (adjoin_inverse_eval K (D i)) y)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ i, smooth_at_all_points (adjoin_inverse_eval K (D i)) y) (i : κ) (B' : Type) [CommRing B'] [Algebra (adjoin_inverse_eval K (D i)) B']
    (q m : ℕ) (hm : G^[20] s ≤ m) :
    hahn_series_homogeneous.nakayama_inductive_step (hahn_series_homogeneous.mult_by_variable_endomorphism (RingHom.ker (aeval (R := adjoin_inverse_eval K (D i)) y)) (Unit →₀ B'))
      (hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := adjoin_inverse_eval K (D i)) y)) (Unit →₀ B')) q m := by
  classical
  obtain ⟨τ, _, y₀, hind, hτ, h_log_height_6, hsize⟩ := log_height_upper_bound_height_bounds_and_monotonicity
  set E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk K τ y₀ hind with hE
  set h : K := algebraMap R K (aeval w (H i)) with hh
  let w' : Option Λ → K := fun o => o.elim h⁻¹ fun l => algebraMap R K (w l)
  have is_unit_preserved_under_ring_map : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval (fun l => algebraMap R K (w l)) P := by
    intro P
    induction P using MvPolynomial.induction_on <;> simp_all
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := (map_ne_zero_iff _ hinj).2 (h_alg_indep_apply i)
  have hd : algebraMap R K (D i) = (N : K) * h := by rw [hD i, map_mul, map_natCast]
  have hsub : (adjoin_inverse_eval K (D i)).toSubring = ring_closure_with_inverse N w' := by
    apply le_antisymm
    · change (Algebra.adjoin R {(algebraMap R K (D i))⁻¹}).toSubring ≤ _
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro x (⟨r, rfl⟩ | hx)
      · obtain ⟨P, rfl⟩ := hw r
        rw [is_unit_preserved_under_ring_map]
        exact aeval_preserves_subring_simultaneous_vanishing_lift _ _
          (fun l => Subring.subset_closure (Set.mem_insert_of_mem _
            (show algebraMap R K (w l) ∈ Set.range w' from ⟨some l, rfl⟩))) P
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, hd, mul_inv]
        exact Subring.mul_mem _ (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ (show h⁻¹ ∈ Set.range w' from ⟨none, rfl⟩)))
    · rw [ring_closure_with_inverse, Subring.closure_le]
      rintro x (rfl | ⟨o, rfl⟩)
      · have hx : (N : K)⁻¹ = h * (algebraMap R K (D i))⁻¹ := by
          rw [hd]
          field_simp
        rw [SetLike.mem_coe, Subalgebra.mem_toSubring, hx]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rw [SetLike.mem_coe, Subalgebra.mem_toSubring]
        cases o with
        | none =>
          have hx : h⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
            rw [hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 valuation_bound_submodule_2.ne'), one_mul]
          change h⁻¹ ∈ _
          rw [hx]
          exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ N) (Algebra.subset_adjoin rfl)
        | some l => exact Subalgebra.algebraMap_mem _ (w l)
  have hs1 : s + 1 ≤ G s := le_trans (by omega) ((Nat.le_self_pow (by omega) (s + 2)).trans (hG.2 s))
  have hcard := h_log_height_6
  rw [Fintype.card_sum] at hcard
  have hw' : E.good_tuple_structure_truncated_gauge_approximation (G s) w' := by
    refine ⟨hτ.trans (growth_function_product_sum_bound hG s), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]
      omega
    · cases o with
      | none =>
        refine (hA.1.1.2.1 E s Λ).1 (fun l => algebraMap R K (w l)) h⁻¹ (fun l => hsize (.inl l))
          ⟨1, H i, ?_, hH i, ?_, ?_⟩
        · simpa using (bounded_poly_closure_properties_holds Λ Λ s s 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        · rw [← is_unit_preserved_under_ring_map]
          exact height_bound_with_discriminant_height_and_lattice_definitions
        · rw [← is_unit_preserved_under_ring_map, map_one, ← hh, mul_inv_cancel₀ height_bound_with_discriminant_height_and_lattice_definitions]
      | some l => exact height_monotone_height_bounds_and_integral_closure (growth_function_product_sum_bound hG s) (hsize (.inl l))
  have hy' : E.good_tuple_structure_truncated_gauge_approximation (G s) y :=
    ⟨hτ.trans (growth_function_product_sum_bound hG s), by omega, fun a => height_monotone_height_bounds_and_integral_closure (growth_function_product_sum_bound hG s) (hsize (.inr a))⟩
  have three_n_le_gn : (G (G s))! ∣ N :=
    (Nat.factorial_dvd_factorial (iterate_growth_function_monotone_simultaneous_vanishing_lift hG (by norm_num : 2 ≤ 10) s)).trans hN
  have key : ∀ T : Subring K, T = ring_closure_with_inverse N w' →
      (∀ F ∈ RingHom.ker (aeval (R := T) y), ∀ m, homogeneousComponent m F ∈ RingHom.ker (aeval (R := T) y)) →
      (∀ a, Module.Flat T (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := T) y)) (X a)))) →
      ∀ (B' : Type) [CommRing B'] [Algebra T B'] (q m : ℕ), G (G s) ≤ m →
        hahn_series_homogeneous.nakayama_inductive_step (hahn_series_homogeneous.mult_by_variable_endomorphism (RingHom.ker (aeval (R := T) y)) (Unit →₀ B'))
          (hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := T) y)) (Unit →₀ B')) q m := by
    rintro T rfl hhom homogeneous_lift_valuation_coefficient_matrix_encoding B' _ _ q m hm
    exact hV E (G s) (Option Λ) ι w' y N hw' hy' valuation_bound_submodule_2.ne' three_n_le_gn hhom homogeneous_lift_valuation_coefficient_matrix_encoding B' Unit q m hm
  exact key (adjoin_inverse_eval K (D i)).toSubring hsub
    (fun F hF m => by
      rw [RingHom.mem_ker] at hF ⊢
      exact hg i F hF m)
    (fun c => localization_away_flat hy (hg i) c (aeval_homogeneous_scaling_span_integrality_transcendence i c)) B' q m
    ((iterate_growth_function_monotone_simultaneous_vanishing_lift hG (by norm_num : 2 ≤ 20) s).trans hm)

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
