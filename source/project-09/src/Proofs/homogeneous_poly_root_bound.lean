module

public import Proofs.homogeneous_ideal_membership_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership

open MvPolynomial

private theorem homogeneous_poly_root_bound {K L : Type} [Field K] [Field L] [Algebra K L] {q m : ℕ}
    {F : MvPolynomial (Fin (q + 1)) K} (hF : F.IsHomogeneous m) (spectrum_map_composition_2 : F.coeff (Finsupp.single 0 m) = 1)
    (t : Fin q → L) : ∃ S : Finset L, S.card ≤ m ∧ ∀ T, aeval (Fin.cons T t : Fin (q + 1) → L) F = 0 → T ∈ S := by
  classical
  set G := MvPolynomial.map (algebraMap K L) F
  have h_option_equiv_eq : ∀ x : Fin (q + 1) → L, aeval x F = eval x G := fun x => by rw [eval_map, aeval_def]
  have h_extra_prop_2 : G.IsHomogeneous m := hF.map _
  set P := Polynomial.map (eval t) (finSuccEquiv L q G)
  have hcoeff : (finSuccEquiv L q G).coeff m = 1 := by
    ext d
    rw [finSuccEquiv_coeff_coeff, coeff_map, coeff_one]
    by_cases hd : d = 0
    · subst hd
      rw [Finsupp.cons_zero_eq_single_zero, spectrum_map_composition_2, map_one]
      simp
    · rw [hF.coeff_eq_zero, map_zero]
      · simp [Ne.symm hd]
      intro h
      apply hd
      simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ] at h
      have h0 : ∑ i, d i = 0 := by omega
      ext i
      exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
  have hP : P.coeff m = 1 := by rw [Polynomial.coeff_map, hcoeff, map_one]
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  refine ⟨P.roots.toFinset, ?_, fun T hT => ?_⟩
  · calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ (finSuccEquiv L q G).natDegree := Polynomial.natDegree_map_le
      _ = degreeOf 0 G := natDegree_finSuccEquiv G
      _ ≤ G.totalDegree := degreeOf_le_totalDegree G 0
      _ ≤ m := h_extra_prop_2.totalDegree_le
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, ← eval_eq_eval_mv_eval', ← h_option_equiv_eq, hT]

theorem main_induction_step_instance : main_induction_step_multivariate_ideal_membership := by
  intro h_growth_lower_bound theta_spanning h_homogeneous_in_ideal hRoot h_vanishing_criterion hDiv q m N hm hN h_zero_monomial ι K _ _ _ f hf house_zero_eq_zero_house_function_and_theta_polynomials ⟨a₀, ha₀⟩ g hg
  classical
  set s : Fin (m + 1) ↪ K := Fin.valEmbedding.trans (Infinite.natEmbedding K)
  set G : (ι → Fin (m + 1)) → MvPolynomial (Fin (q + 1)) K := fun u => ∑ a, C (s (u a)) * f a
  set R : (ι → Fin (m + 1)) → MvPolynomial (Fin q) K := fun u => resultant_of_pair m (f a₀) (G u)
  set I := Ideal.span (Set.range f)
  have hG : ∀ u, (G u).IsHomogeneous m := fun u =>
    IsHomogeneous.sum _ _ _ fun a _ => (hf a).C_mul _
  have h_g_in_i : ∀ u, G u ∈ I := fun u =>
    Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)
  have hRI : ∀ u, rename Fin.succ (R u) ∈ I := by
    intro u
    refine (Ideal.span_le.2 ?_) (theta_spanning K q m (f a₀) (G u) hm (hf a₀) (hG u))
    rintro x (rfl | rfl)
    · exact Ideal.subset_span ⟨a₀, rfl⟩
    · exact h_g_in_i u
  have h_split_unit_map_zero : ∀ t : Fin q → AlgebraicClosure K, (∀ u, aeval t (R u) = 0) → t = 0 := by
    intro t ht
    by_contra htne
    obtain ⟨S, hS, map_r_eq_s⟩ := homogeneous_poly_root_bound (L := AlgebraicClosure K) (hf a₀) ha₀ t
    set c := S.image fun T => fun a => aeval (Fin.cons T t : Fin (q + 1) → AlgebraicClosure K) (f a)
    have hc0 : (0 : ι → AlgebraicClosure K) ∉ c := by
      simp only [c, Finset.mem_image, not_exists, not_and]
      intro T _ hT
      have h0 := house_zero_eq_zero_house_function_and_theta_polynomials (Fin.cons T t) fun a => congrFun hT a
      exact htne (funext fun i => by simpa using congrFun h0 i.succ)
    obtain ⟨u, hu⟩ := h_vanishing_criterion K (AlgebraicClosure K) ι m s c (Finset.card_image_le.trans hS) hc0
    obtain ⟨T, analytic_approx, iterated_tower_bounds_2⟩ := hRoot K (AlgebraicClosure K) q m (f a₀) (G u) hm (hf a₀) ha₀ (hG u) t (ht u)
    apply hu _ (Finset.mem_image_of_mem _ (map_r_eq_s T analytic_approx))
    simpa [G, map_sum] using iterated_tower_bounds_2
  have left_kernel_of_one_minus_eps : ∀ r : MvPolynomial (Fin q) K, r.IsHomogeneous N → r ∈ Ideal.span (Set.range R) :=
    h_zero_monomial (ι → Fin (m + 1)) K R (fun u => by rw [sq]; exact h_homogeneous_in_ideal K q m (f a₀) (G u) (hf a₀) (hG u)) h_split_unit_map_zero
  have hJI : ∀ r ∈ Ideal.span (Set.range R), rename Fin.succ r ∈ I := by
    intro r hr
    have hle : Ideal.span (Set.range R) ≤ I.comap (rename Fin.succ) :=
      Ideal.span_le.2 (by rintro _ ⟨u, rfl⟩; exact hRI u)
    exact hle hr
  obtain ⟨h, r, hr, rfl⟩ := hDiv K q m (N + m - 1) (f a₀) g hm (by omega) (hf a₀) ha₀ hg
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a₀, rfl⟩))
    (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hJI _ (h_growth_lower_bound K q N _ _ ?_ left_kernel_of_one_minus_eps _ (hr j))))
  have := j.2
  omega

end bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership
