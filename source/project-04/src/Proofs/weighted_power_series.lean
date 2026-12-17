import Proofs.derivations_tau_algebraicity
import Proofs.unit_independent_property_p
set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.weighted_order_power_series
open Module Submodule Set Pointwise MvPowerSeries Filter

section
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] {q : ℕ} (τ : F →ₐ[k] MvPowerSeries (Fin q) F)
  {s s' : MvPowerSeries (Fin q) K}
theorem coeff_map_membership {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : linear_combination_tau τ u c ∈ poly_degree_bound_structure τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem one_in_unit_filtered_set {U : Set K} {u : K} (h : u ∈ U) (c : F) : C u * MvPowerSeries.map (algebraMap F K) (τ c) ∈ poly_degree_bound_structure τ U := by
  have := coeff_map_membership τ (fun _ : Unit => u) (fun _ => c) fun _ => h
  rwa [linear_combination_tau, Fintype.sum_unique] at this
theorem single_element_in_module {U : Set K} {u : K} (h : u ∈ U) : C u ∈ poly_degree_bound_structure τ U := by
  have := one_in_unit_filtered_set τ h 1
  rwa [map_one, map_one, mul_one] at this
variable {τ}
theorem weighted_set_closed_under_addition {U : Set K} (h : s ∈ poly_degree_bound_structure τ U) (h' : s' ∈ poly_degree_bound_structure τ U) : s + s' ∈ poly_degree_bound_structure τ U := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨m, u', c', hu', rfl⟩ := h'
  have := coeff_map_membership τ (U := U) (Sum.elim u u') (Sum.elim c c') fun i => Sum.casesOn i (fun i => hu ⟨i, rfl⟩) fun i => hu' ⟨i, rfl⟩
  rwa [linear_combination_tau, Fintype.sum_sum_type] at this
theorem coeff_in_span_of_weighted_set {U : Set K} (h : s ∈ poly_degree_bound_structure τ U) (γ : Fin q →₀ ℕ) : coeff γ s ∈ span F U := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  rw [linear_combination_tau, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact smul_mem _ _ (subset_span (hu ⟨i, rfl⟩))
variable [Algebra k K] {U : Submodule k K} {n m : ℕ}
theorem power_series_product_module (h : s ∈ poly_degree_bound_structure τ ((U ^ n :) : Set K)) (h' : s' ∈ poly_degree_bound_structure τ ((U ^ m :) : Set K)) : s * s' ∈ poly_degree_bound_structure τ ((U ^ (n + m) :) : Set K) := by
  obtain ⟨a, u, c, hu, rfl⟩ := h
  obtain ⟨b, u', c', hu', rfl⟩ := h'
  have := coeff_map_membership τ (U := ((U ^ (n + m) :) : Set K)) (fun p : Fin a × Fin b => u p.1 * u' p.2) (fun p => c p.1 * c' p.2) fun p => by
    rw [pow_add]
    exact mul_mem_mul (hu ⟨p.1, rfl⟩) (hu' ⟨p.2, rfl⟩)
  have e : linear_combination_tau τ u c * linear_combination_tau τ u' c' = linear_combination_tau τ (fun p : Fin a × Fin b => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [linear_combination_tau, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rwa [e]
variable (τ U) in
def has_weighted_order (n : ℕ) (g : MvPowerSeries (Fin q) K) : Prop := ∃ w : K, w ≠ 0 ∧ C w * g ∈ poly_degree_bound_structure τ ((U ^ n :) : Set K)
theorem has_weighted_order.mul (h : has_weighted_order τ U n s) (h' : has_weighted_order τ U m s') : has_weighted_order τ U (n + m) (s * s') := by
  obtain ⟨w, kronecker_delta_index, h⟩ := h
  obtain ⟨v, v0, h'⟩ := h'
  refine ⟨w * v, mul_ne_zero kronecker_delta_index v0, ?_⟩
  rw [map_mul, mul_mul_mul_comm]
  exact power_series_product_module h h'
theorem one_has_weighted_order_zero (hU : U ≠ ⊥) (n : ℕ) : has_weighted_order τ U n 1 := by
  obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  refine ⟨u ^ n, pow_ne_zero _ u0, ?_⟩
  rw [mul_one]
  exact single_element_in_module τ (Submodule.pow_mem_pow U hu n)
theorem has_weighted_order.mono (hU : U ≠ ⊥) (h : has_weighted_order τ U n s) (l : n ≤ m) : has_weighted_order τ U m s := by
  have := h.mul (one_has_weighted_order_zero hU (m - n))
  rwa [mul_one, Nat.add_sub_cancel' l] at this
theorem weighted_order_of_set_power (hU : U ≠ ⊥) {T : Set (MvPowerSeries (Fin q) K)} (h : ∀ g ∈ T, has_weighted_order τ U n g) (i : ℕ) : ∀ g ∈ T ^ i, has_weighted_order τ U (n * i) g := by
  induction i with
  | zero =>
    intro g hg
    rw [pow_zero] at hg
    rw [Set.mem_one.1 hg]
    exact one_has_weighted_order_zero hU _
  | succ i ih =>
    rw [pow_succ]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (ih a ha).mul (h b hb)
theorem span_fg_finite_dimensional (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (h : U.FG) : FiniteDimensional F (span F (U : Set K)) := by
  obtain ⟨T, rfl⟩ := h
  rw [Submodule.span_span_of_tower]
  exact FiniteDimensional.span_finset F T
theorem variable_has_weighted_order (gen : IntermediateField.adjoin k {a | ∃ g ∈ (U : Set K), ∃ g' ∈ (U : Set K), a = g / g'} = ⊤) {t : F} {i : Fin q}
    (e : τ t = C t + X i) : ∃ c, has_weighted_order τ U c (X i) := by
  obtain ⟨c, w, h1, h2, h3⟩ := ratio_def U (a := algebraMap F K t) (by rw [gen]; exact IntermediateField.mem_top)
  refine ⟨c, w, h2, ?_⟩
  have e' : (C w * X i : MvPowerSeries (Fin q) K) = C w * MvPowerSeries.map (algebraMap F K) (τ t) + C (-(w * algebraMap F K t)) := by
    rw [e, map_add, map_C, map_X, map_neg, map_mul]
    ring
  rw [e']
  exact weighted_set_closed_under_addition (one_in_unit_filtered_set τ h1 t) (single_element_in_module τ ((U ^ c).neg_mem h3))
theorem finite_sum_in_weighted_set_v2 {ι : Type} [Fintype ι] (f : ι → MvPowerSeries (Fin q) K) (h : ∀ i, f i ∈ poly_degree_bound_structure τ (U : Set K)) : ∑ i, f i ∈ poly_degree_bound_structure τ (U : Set K) := by
  refine Finset.sum_induction f (fun x => x ∈ poly_degree_bound_structure τ (U : Set K)) (fun _ _ ha hb => weighted_set_closed_under_addition ha hb) ?_ fun i _ => h i
  have := single_element_in_module τ (U := (U : Set K)) U.zero_mem
  rwa [map_zero] at this
theorem all_elements (kernel_nonzero : U ≠ ⊥) (hq : 0 < q) {c a B j : ℕ} {S : Set (MvPowerSeries (Fin q) K)} (element_of_S_j : S.Finite) (hS : ∀ g ∈ S, has_weighted_order τ U 1 g)
    (ho : ∀ g ∈ S, (a : ℕ∞) ≤ g.order) (hY : ∀ g ∈ range (X : Fin q → MvPowerSeries (Fin q) K), has_weighted_order τ U c g)
    (hB : Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) ^ B ≤ Ideal.span S) (hj : c * B ≤ j) :
    ∃ (n : ℕ) (g : Fin n → MvPowerSeries (Fin q) K), (∀ i, has_weighted_order τ U (2 * j) (g i)) ∧ unit_independent_family g ∧ (a * j + q - 1).choose q ≤ n := by
  have hE : ∀ i < j, ∀ d < B, S ^ i * range (X : Fin q → MvPowerSeries (Fin q) K) ^ d ⊆ {g | has_weighted_order τ U (2 * j) g} := by
    intro i hi d hd z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hz
    have l : c * d ≤ c * B := Nat.mul_le_mul_left c hd.le
    have l' : 1 * i + c * d ≤ 2 * j := by omega
    exact has_weighted_order.mono kernel_nonzero (has_weighted_order.mul (weighted_order_of_set_power kernel_nonzero hS i x hx) (weighted_order_of_set_power kernel_nonzero hY d y hy)) l'
  obtain ⟨n, g, h1, h2, h3⟩ := chain_property (K := K) (m := Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K))) implies_loc element_of_S_j (finite_range _) rfl hB hE
  exact ⟨n, g, fun i => (h1 i).1, h2, low hq (a * j) (Ideal.span S ^ j) (to_fin_conversion ho j) g fun f => h3 f Submodule.mem_top⟩
theorem dimension_bound_via_weighted_order [IsScalarTower k F K] (hU : U.FG) (hτ : ∀ f, constantCoeff (τ f) = f) {j : ℕ} (g : Fin n → MvPowerSeries (Fin q) K)
    (h1 : ∀ i, has_weighted_order τ U (2 * j) (g i)) (h2 : unit_independent_family g) (fin : (minimal_support_exponents τ ((U ^ (3 * j) :) : Set K)).Finite) :
    finrank F (span F ((U ^ j :) : Set K)) * n ≤ (minimal_support_exponents τ ((U ^ (3 * j) :) : Set K)).ncard * finrank F (span F ((U ^ (3 * j) :) : Set K)) := by
  choose w kronecker_delta_index hw using h1
  have f1 := span_fg_finite_dimensional F (hU.pow j)
  have parametric_hypotheses_imply_cardinality_bound := span_fg_finite_dimensional F (hU.pow (3 * j))
  obtain ⟨u, u1, -, primrec_snd_unpair⟩ := Submodule.exists_fun_fin_finrank_span_eq F ((U ^ j :) : Set K)
  obtain ⟨τ', e⟩ : ∃ τ' : F →+* MvPowerSeries (Fin q) K, ∀ f, τ' f = MvPowerSeries.map (algebraMap F K) (τ f) :=
    ⟨(MvPowerSeries.map (algebraMap F K)).comp τ.toRingHom, fun _ => rfl⟩
  refine fiber_card τ' (fun f => by rw [e, constantCoeff_map, hτ]) g h2 w kronecker_delta_index u primrec_snd_unpair (span F ((U ^ (3 * j) :) : Set K))
    (poly_degree_bound_structure τ ((U ^ (3 * j) :) : Set K)) (fun c => finite_sum_in_weighted_set_v2 _ fun p => ?_) (fun s hs γ => coeff_in_span_of_weighted_set hs γ) _ fin fun s hs γ a1 a2 => ⟨s, hs, a1, a2⟩
  rw [e, ← mul_assoc, mul_comm _ (C (u p.2)), show 3 * j = j + 2 * j by omega]
  exact power_series_product_module (one_in_unit_filtered_set τ (u1 p.2) (c p)) (hw p.1)
end

theorem taylor_uniqueness_implies_cardinality_inequality (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) : derivation_approximation_framework.cardinality_inequality_powers := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U ty hU kernel_nonzero gen hq a N S hS hN
  have hX : ∀ i, ∃ c, has_weighted_order τ U c (X i) := fun i => variable_has_weighted_order gen ((binomial_matrix_filtration_bounds_and_binomial_weights.1 k F ty.totangent_space_structure.fg (Fin q) t D ty.totangent_space_structure).2 τ ty i)
  choose c hc using hX
  have hY : ∀ g ∈ range (X : Fin q → MvPowerSeries (Fin q) K), has_weighted_order τ U (Finset.univ.sup c) g := by
    rintro _ ⟨i, rfl⟩
    exact (hc i).mono kernel_nonzero (Finset.le_sup (f := c) (Finset.mem_univ i))
  have hS1 : ∀ g ∈ (S : Set (MvPowerSeries (Fin q) K)), has_weighted_order τ U 1 g := fun g hg => ⟨1, one_ne_zero, by
    rw [map_one, one_mul, pow_one]
    exact (hS g hg).1⟩
  have hr : Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) ≤ (Ideal.span (S : Set (MvPowerSeries (Fin q) K))).radical :=
    Ideal.span_le.2 (range_subset_iff.2 fun i => Ideal.mem_radical_iff.2 ⟨N, hN i⟩)
  obtain ⟨B, hB⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (Submodule.fg_span (finite_range _))
  refine (eventually_ge_atTop (Finset.univ.sup c * B)).mono fun j hj fin => ?_
  obtain ⟨n, g, h1, h2, l1⟩ := all_elements kernel_nonzero hq S.finite_toSet hS1 (fun s hs => (hS s hs).2) hY hB hj
  unfold rank_in_subset
  exact (Nat.mul_le_mul_left _ l1).trans (dimension_bound_via_weighted_order hU ty.const g h1 h2 fin)

end derivation_approximation_framework.weighted_order_power_series
