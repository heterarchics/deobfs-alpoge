import Mathlib
import Background.kahler_differential_basis
import Background.colon_ideal_map_bound
import Background.integral_closure_kahler
import Background.differential_ideal_closure
import Background.derivation_ideal_closure

namespace ideal_sheaf_smooth_resolution
namespace integral_closure_kahler_differential

section Lattice

variable (k : Type*) [CommRing k] (ι : Type*)
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem distributes_over_sup_integral_closure_kahler_differential {κ : Sort*} (h : ι) (F : κ → Ideal S) :
    enlarged_ideal_by_generator_image k ι S h (⨆ j, F j) ≤ ⨆ j, enlarged_ideal_by_generator_image k ι S h (F j) := by
  refine integral_closure_le_of k ι S h (iSup_mono fun j => integral_closure_le_integral_closure_kahler_differential k ι S h (F j)) ?_
  intro g hg
  refine Submodule.iSup_induction (motive := fun x =>
      kaehler_differential_derivation k ι S h x ∈ ⨆ j, enlarged_ideal_by_generator_image k ι S h (F j)) (fun j => F j) hg ?_ ?_ ?_
  · intro j x hx
    exact le_iSup (fun j => enlarged_ideal_by_generator_image k ι S h (F j)) j
      (integral_closure_mem_of_mem k ι S h (F j) hx)
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    simp only [map_add]
    exact Submodule.add_mem _ hx hy

theorem distributes_over_bdd_sup (h : ι) (n : ℕ) (F : ℕ → Ideal S) :
    enlarged_ideal_by_generator_image k ι S h (⨆ i, ⨆ _ : i ≤ n, F i) ≤
      ⨆ i, ⨆ _ : i ≤ n, enlarged_ideal_by_generator_image k ι S h (F i) :=
  (distributes_over_sup_integral_closure_kahler_differential k ι S h (fun i => ⨆ _ : i ≤ n, F i)).trans
    (iSup_mono fun i => distributes_over_sup_integral_closure_kahler_differential k ι S h (fun _ : i ≤ n => F i))

end Lattice

section filtration_data_structure_submodule_filtration_floor_decomposition

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s h : ι)

theorem le_consecutive_join
    (s_in_t : s ∈ T)
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (hnzd : mv_polynomial_var_image k ι S₁ s ∈ nonZeroDivisors S₁)
    (h_mem_t_2 : h ∈ T) (h_total_degree : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {mv_polynomial_var_image k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (jacobic_iterate k i J))
    (i : ℕ) (hi : i < m) :
    enlarged_ideal_by_generator_image k ι S₁ h (L i) ≤ L i ⊔ L (i + 1) := by
  refine integral_closure_le_of k ι S₁ h le_sup_left ?_
  intro g hg
  have hc : m - i = (m - i - 1) + 1 := by omega
  have left_kernel_of_one_minus_eps : Ideal.span {mv_polynomial_var_image k ι S₁ s ^ ((m - i - 1) + 1)} * L i
      = Ideal.map φ (jacobic_iterate k i J) := by
    rw [← hc]
    exact hL i (le_of_lt hi)
  have hD : Ideal.map φ (derivation_closure_ideal k (jacobic_iterate k i J)) ≤
      Ideal.span {mv_polynomial_var_image k ι S₁ s ^ (m - i - 1)} * L (i + 1) := by
    have h2 := hL (i + 1) (by omega)
    have h3 : m - (i + 1) = m - i - 1 := by omega
    rw [h3] at h2
    rw [← jacobic_iterate_succ]
    exact le_of_eq h2.symm
  exact mem_join_of_colon_membership k ι S S₁ φ T s opaque_X_property_from_group_data hs hout hnzd h h_mem_t_2 h_total_degree
    (jacobic_iterate k i J) (L i) (L (i + 1)) (m - i - 1) left_kernel_of_one_minus_eps hD g hg

theorem le_sup_filtration_integral_closure_kahler_differential_2
    (h_mul_le_13 : s ∈ T)
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (hnzd : mv_polynomial_var_image k ι S₁ s ∈ nonZeroDivisors S₁)
    (h_mem_t_2 : h ∈ T) (h_total_degree : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {mv_polynomial_var_image k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (jacobic_iterate k i J))
    (l : ℕ) (hl : l ≤ m) :
    iterate_integral_closure k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i := by
  revert hl
  induction l with
  | zero =>
      intro _
      rw [iterate_integral_closure_zero]
      exact le_iSup₂ (f := fun i (_ : i ≤ 0) => L i) 0 le_rfl
  | succ l ih =>
      intro hl
      rw [iterate_integral_closure_succ]
      have hlm : l ≤ m := Nat.le_of_succ_le hl
      have h1 := ih hlm
      refine le_trans (integral_closure_monotone_integral_closure_kahler_differential k ι S₁ h h1) ?_
      refine le_trans (distributes_over_bdd_sup k ι S₁ h l L) ?_
      refine iSup_le fun i => iSup_le fun hi => ?_
      have hasFDeriv_im_of_hasDerivAt : i < m := lt_of_le_of_lt hi (by omega)
      have reduce_polynomial_identity_to_S := le_consecutive_join k ι S S₁ φ T s h
        h_mul_le_13 opaque_X_property_from_group_data hs hout hnzd h_mem_t_2 h_total_degree J L m hL i hasFDeriv_im_of_hasDerivAt
      refine reduce_polynomial_identity_to_S.trans (sup_le ?_ ?_)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) i (by omega)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) (i + 1) (by omega)

theorem le_sup_filtration_integral_closure_kahler_differential_3 [Fintype ι]
    (h_mul_le_13 : s ∈ T)
    (opaque_X_property_from_group_data : ∀ i ∈ T, i ≠ s → φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i * mv_polynomial_var_image k ι S₁ s)
    (hs : φ (mv_polynomial_var_image k ι S s) = mv_polynomial_var_image k ι S₁ s)
    (hout : ∀ i ∉ T, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι S₁ i)
    (hnzd : mv_polynomial_var_image k ι S₁ s ∈ nonZeroDivisors S₁)
    (h_mem_t_2 : h ∈ T) (h_total_degree : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {mv_polynomial_var_image k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (jacobic_iterate k i J))
    (n : ℕ) (hn : n ≤ m) :
    jacobic_iterate k n (L 0) ≤
      ⨆ i, ⨆ _ : i ≤ n,
        colon_iterate k (Ideal.span ({mv_polynomial_var_image k ι S₁ h} : Set S₁)) (n - i) (L i) := by
  refine (symbolic_power_bounded_by_iterated_colon_diff k ι S₁ h n (L 0)).trans ?_
  refine iSup_le fun l => iSup_le fun hln => ?_
  have hlm : l ≤ m := hln.trans hn
  have h1 : iterate_integral_closure k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i :=
    le_sup_filtration_integral_closure_kahler_differential_2 k ι S S₁ φ T s h
      h_mul_le_13 opaque_X_property_from_group_data hs hout hnzd h_mem_t_2 h_total_degree J L m hL l hlm
  refine (monotone_in_ideal_arg k (Ideal.span ({mv_polynomial_var_image k ι S₁ h} : Set S₁)) (n - l) h1).trans ?_
  refine (distributes_over_sup_ideal_sheaf_smooth_resolution k (Ideal.span ({mv_polynomial_var_image k ι S₁ h} : Set S₁)) (n - l)
    (fun i => ⨆ _ : i ≤ l, L i)).trans ?_
  refine iSup_le fun i => ?_
  refine (distributes_over_sup_ideal_sheaf_smooth_resolution k (Ideal.span ({mv_polynomial_var_image k ι S₁ h} : Set S₁)) (n - l)
    (fun _ : i ≤ l => L i)).trans ?_
  refine iSup_le fun hi => ?_
  have h2 : colon_iterate k (Ideal.span ({mv_polynomial_var_image k ι S₁ h} : Set S₁)) (n - l) (L i) ≤
      colon_iterate k (Ideal.span ({mv_polynomial_var_image k ι S₁ h} : Set S₁)) (n - i) (L i) :=
    monotone_in_exponent_ideal_sheaf_smooth_resolution k (Ideal.span ({mv_polynomial_var_image k ι S₁ h} : Set S₁))
      (by omega : n - l ≤ n - i) (L i)
  exact h2.trans (le_iSup₂
    (f := fun j (_ : j ≤ n) =>
      colon_iterate k (Ideal.span ({mv_polynomial_var_image k ι S₁ h} : Set S₁)) (n - j) (L j))
    i (hi.trans hln))

end filtration_data_structure_submodule_filtration_floor_decomposition

end integral_closure_kahler_differential
end ideal_sheaf_smooth_resolution
