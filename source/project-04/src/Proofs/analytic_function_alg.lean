import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.smooth_approximation_tools_2.analytic_function_algebra.geometric_data_bundle
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private theorem holomorphic_add {n : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n} {f g : X → ℂ} (hf : U.holomorphic_on_chart f)
    (hg : U.holomorphic_on_chart g) : U.holomorphic_on_chart (fun x => f x + g x) :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private theorem analytic_on_mul {n : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n} {f g : X → ℂ} (hf : U.holomorphic_on_chart f)
    (hg : U.holomorphic_on_chart g) : U.holomorphic_on_chart (fun x => f x * g x) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private theorem analytic_on_const {n : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n} (t : ℂ) :
    U.holomorphic_on_chart (fun _ => t) :=
  fun _ _ _ => differentiableOn_const t

private theorem analytic_finset_sum {n : ℕ} {X ι : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n} (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, U.holomorphic_on_chart (f i)) : U.holomorphic_on_chart (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analytic_on_const (U := U) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact holomorphic_add (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem analytic_coordinate {n : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X (n + 1)} (a : complex_vector_main_multivariable_approximation (n + 1)) :
    U.holomorphic_on_chart (U.submodule_x a) := by
  intro O σ hσ
  have hd : Differentiable ℂ (fun ξ : complex_vector_main_multivariable_approximation (n + 1) => ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) := by
    fun_prop
  refine hd.differentiableOn.congr fun ξ hξ => ?_
  simp only [Function.comp, structure_with_polynomial_data.submodule_x, (hσ.2.2 ξ hξ).2]

private def weighted_sum_of_generators {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) : ℂ := ∑ i, c i * W i x

private theorem analytic_linear_combination_analytic_function_algebra {n r : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.holomorphic_on_chart (W i)) (c : Fin r → ℂ) : U.holomorphic_on_chart (weighted_sum_of_generators W c) :=
  analytic_finset_sum Finset.univ fun i _ => analytic_on_mul (analytic_on_const (c i)) (hW i)

private theorem weighted_sum_linearity {X ι : Type} {r : ℕ} (W : Fin r → X → ℂ) (s : Finset ι) (t : ι → ℂ)
    (v : ι → Fin r → ℂ) (x : X) : weighted_sum_of_generators W (∑ j ∈ s, t j • v j) x = ∑ j ∈ s, t j * weighted_sum_of_generators W (v j) x := by
  simp only [weighted_sum_of_generators, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem weighted_sum_cauchy_schwarz {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) :
    ‖weighted_sum_of_generators W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * le_sq_bound W x := by
  have h1 : ‖weighted_sum_of_generators W c x‖ ≤ ∑ i, ‖c i‖ * ‖W i x‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c i‖) (fun i => ‖W i x‖)
  calc ‖weighted_sum_of_generators W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ * ‖W i x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

private def divisibility_submodule {n r : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (W : Fin r → X → ℂ)
    (a : complex_vector_main_multivariable_approximation (n + 1)) (u : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {y | ∃ g, U.holomorphic_on_chart g ∧ ∀ x ∈ U.Ω, weighted_sum_of_generators W y x = U.submodule_x a x ^ u * g x}
  add_mem' := by
    rintro y y' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    refine ⟨fun x => g x + g' x, holomorphic_add hg hg', fun x hx => ?_⟩
    have e : weighted_sum_of_generators W (y + y') x = weighted_sum_of_generators W y x + weighted_sum_of_generators W y' x := by
      simp [weighted_sum_of_generators, add_mul, Finset.sum_add_distrib]
    rw [e, h x hx, h' x hx]
    ring
  zero_mem' := ⟨fun _ => 0, analytic_on_const 0, fun x _ => by simp [weighted_sum_of_generators]⟩
  smul_mem' := by
    rintro t y ⟨g, hg, h⟩
    refine ⟨fun x => t * g x, analytic_on_mul (analytic_on_const t) hg, fun x hx => ?_⟩
    have e : weighted_sum_of_generators W (t • y) x = t * weighted_sum_of_generators W y x := by simp [weighted_sum_of_generators, Finset.mul_sum, mul_assoc]
    rw [e, h x hx]
    ring

private theorem divisibility_submodule_iff {n r : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X (n + 1)}
    {W : Fin r → X → ℂ} {a : complex_vector_main_multivariable_approximation (n + 1)} {u : ℕ} {y : Fin r → ℂ} :
    y ∈ divisibility_submodule U W a u ↔ ∃ g, U.holomorphic_on_chart g ∧ ∀ x ∈ U.Ω, weighted_sum_of_generators W y x = U.submodule_x a x ^ u * g x :=
  Iff.rfl

private theorem ceil_div_bounds {k : ℕ} (hk : 0 < k) (u : ℕ) :
    u ≤ k * ((u + k - 1) / k) ∧ k * ((u + k - 1) / k) < u + k := by
  have h1 := Nat.div_add_mod (u + k - 1) k
  have h2 := Nat.mod_lt (u + k - 1) hk
  generalize k * ((u + k - 1) / k) = t at *
  generalize (u + k - 1) % k = q at *
  omega

private theorem ceil_div_injective {k u u' : ℕ} (hk : 0 < k) (infimum_related_value : u % k = u' % k)
    (hw : (u + k - 1) / k = (u' + k - 1) / k) : u = u' := by
  have hle : ∀ {x y : ℕ}, x % k = y % k → x < y + k → x / k ≤ y / k := by
    intro x y hxy h
    have ex := Nat.div_add_mod x k
    have eval_mv_poly_map := Nat.div_add_mod y k
    have hlt : k * (x / k) < k * (y / k + 1) := by
      rw [mul_add, mul_one]
      generalize k * (x / k) = s at *
      generalize k * (y / k) = s' at *
      omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left hlt)
  obtain ⟨h1, h2⟩ := ceil_div_bounds hk u
  obtain ⟨h_coeff_eq_10, h2'⟩ := ceil_div_bounds hk u'
  rw [hw] at h1 h2
  have hq : u / k = u' / k := le_antisymm (hle infimum_related_value (by omega)) (hle infimum_related_value.symm (by omega))
  rw [← Nat.div_add_mod u k, ← Nat.div_add_mod u' k, hq, infimum_related_value]

theorem main_divisibility_decomposition (c : full_structural_bundle_height_bound_conjectures_3) {n k r : ℕ} {X : Type} [TopologicalSpace X]
    {U : structure_with_polynomial_data X (n + 1)} {W : Fin r → X → ℂ} {a : complex_vector_main_multivariable_approximation (n + 1)} (hU : U.valid_branch_chart) (ha : (U.slice a).Δ ≠ 0)
    (hk : 0 < k) (hW : ∀ i, U.holomorphic_on_chart (W i)) (hind : LinearIndependent ℂ (fun i => U.Ω.indicator (W i))) :
    ∃ (N : ℕ) (w u m : Fin N → ℕ) (g : ∀ i, Fin (m i) → X → ℂ) (C : ℝ), Function.Injective w ∧
      (∀ i, u i ≤ k * w i ∧ k * w i < u i + k) ∧ (∀ i j, U.holomorphic_on_chart (g i j)) ∧
      (∀ i, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (g i j))) ∧
      (∀ i, ∀ x ∈ U.Ω, ‖U.submodule_x a x‖ ^ (2 * u i) * le_sq_bound (g i) x ≤ C * le_sq_bound W x) ∧ r ≤ k * ∑ i, m i := by
  classical
  set A := divisibility_submodule U W a
  have hmono : ∀ u, A (u + 1) ≤ A u := by
    rintro u y ⟨g, hg, h⟩
    exact ⟨fun x => U.submodule_x a x * g x, analytic_on_mul (analytic_coordinate a) hg, fun x hx => by rw [h x hx]; ring⟩
  have hanti : Antitone A := antitone_nat_of_succ_le hmono
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y : Fin r → ℂ, (∀ x ∈ U.Ω, weighted_sum_of_generators W y x = 0) → y = 0 := by
    intro y hy
    refine funext ((Fintype.linearIndependent_iff.1 hind) y ?_)
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hx : x ∈ U.Ω
    · simpa [Set.indicator_of_mem hx, weighted_sum_of_generators] using hy x hx
    · simp [Set.indicator_of_notMem hx]
  obtain ⟨N, hN⟩ : ∃ N, ∀ u, Module.finrank ℂ (A N) ≤ Module.finrank ℂ (A u) := by
    have hex : ∃ m, ∃ u, Module.finrank ℂ (A u) = m := ⟨_, 0, rfl⟩
    obtain ⟨N, mem_adjoin_inverse_eval⟩ := Nat.find_spec hex
    exact ⟨N, fun u => mem_adjoin_inverse_eval ▸ Nat.find_min' hex ⟨u, rfl⟩⟩
  have hbot : A N = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have cubic_diophantine_bound_for_helper_fn : ∀ u, y ∈ A u := by
      intro u
      rcases le_total u N with h | h
      · exact hanti h hy
      · rw [Submodule.eq_of_le_of_finrank_le (hanti h) (hN u)]
        exact hy
    rw [Submodule.mem_bot]
    exact house_zero_eq_zero_house_function_and_theta_polynomials y ((c.cond_implication_b n X U a (weighted_sum_of_generators W y) hU (analytic_linear_combination_analytic_function_algebra hW y)).2.2 ha fun u => cubic_diophantine_bound_for_helper_fn u)
  have hQ : ∀ u, ∃ Q : Submodule ℂ (Fin r → ℂ), Q ≤ A u ∧ Disjoint Q (A (u + 1)) ∧
      Module.finrank ℂ Q + Module.finrank ℂ (A (u + 1)) = Module.finrank ℂ (A u) := by
    intro u
    obtain ⟨Q₀, prod_monic⟩ := Submodule.exists_isCompl (A (u + 1))
    have hdis : Disjoint (Q₀ ⊓ A u) (A (u + 1)) := Disjoint.mono_left inf_le_left prod_monic.disjoint.symm
    refine ⟨Q₀ ⊓ A u, inf_le_right, hdis, ?_⟩
    have hsup : Q₀ ⊓ A u ⊔ A (u + 1) = A u := by
      rw [sup_comm, ← sup_inf_assoc_of_le Q₀ (hmono u), prod_monic.sup_eq_top, top_inf_eq]
    have := Submodule.finrank_sup_add_finrank_inf_eq (Q₀ ⊓ A u) (A (u + 1))
    rw [hsup, hdis.eq_bot, finrank_bot, add_zero] at this
    exact this.symm
  choose Q prime_le_pb hq_witness choose_witness_2 using hQ
  have hg : ∀ u (j : Fin (Module.finrank ℂ (Q u))), ∃ g, U.holomorphic_on_chart g ∧
      ∀ x ∈ U.Ω, weighted_sum_of_generators W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x = U.submodule_x a x ^ u * g x :=
    fun u j => divisibility_submodule_iff.1 (prime_le_pb u (Module.finBasis ℂ (Q u) j).2)
  choose product_at_index_definition hgf h_product_at_index using hg
  have h_diff_on : ∀ u, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (product_at_index_definition u j)) := by
    intro u
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have hh : ∀ x ∈ (U.slice a).Ω, (fun x => ∑ j, t j * product_at_index_definition u j x) x = 0 := by
      intro x hx
      have := congr_fun ht x
      simpa [Finset.sum_apply, Set.indicator_of_mem hx] using this
    obtain ⟨g', hg', h_deriv_val⟩ := (c.cond_implication_b n X U a _ hU
      (analytic_finset_sum Finset.univ fun j _ => analytic_on_mul (analytic_on_const (t j)) (hgf u j))).2.1 hh
    set y : Fin r → ℂ := ∑ j, t j • (Module.finBasis ℂ (Q u) j : Fin r → ℂ) with hy
    have hyA : y ∈ A (u + 1) := by
      refine ⟨g', hg', fun x hx => ?_⟩
      have e := h_deriv_val x hx
      rw [hy, weighted_sum_linearity]
      simp_rw [h_product_at_index u _ x hx]
      rw [show ∑ j, t j * (U.submodule_x a x ^ u * product_at_index_definition u j x) = U.submodule_x a x ^ u * ∑ j, t j * product_at_index_definition u j x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, e]
      ring
    have ih_witness : y ∈ Q u := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Module.finBasis ℂ (Q u) j).2
    have hy0 : y = 0 := Submodule.disjoint_def.1 (hq_witness u) y ih_witness hyA
    have hsum : ∑ j, t j • Module.finBasis ℂ (Q u) j = 0 := by
      apply Subtype.ext
      simpa [hy] using hy0
    exact Fintype.linearIndependent_iff.1 (Module.finBasis ℂ (Q u)).linearIndependent t hsum
  have hbound : ∀ u, ∀ x ∈ U.Ω, ‖U.submodule_x a x‖ ^ (2 * u) * height_bound_conjectures_2.le_sq_bound (product_at_index_definition u) x ≤
      (∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2) * height_bound_conjectures_2.le_sq_bound W x := by
    intro u x hx
    have e : ‖U.submodule_x a x‖ ^ (2 * u) * height_bound_conjectures_2.le_sq_bound (product_at_index_definition u) x =
        ∑ j, ‖weighted_sum_of_generators W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x‖ ^ 2 := by
      simp only [height_bound_conjectures_2.le_sq_bound, squared_norm_sum_main_multivariable_approximation, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_product_at_index u j x hx, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring
    rw [e, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => weighted_sum_cauchy_schwarz W _ x
  have h_telescope_result : ∀ M, ∑ u ∈ Finset.range M, Module.finrank ℂ (Q u) + Module.finrank ℂ (A M) = r := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have htop : A 0 = ⊤ := by
        rw [eq_top_iff]
        intro y _
        exact ⟨weighted_sum_of_generators W y, analytic_linear_combination_analytic_function_algebra hW y, fun x _ => by simp⟩
      rw [htop, finrank_top, Module.finrank_fin_fun]
    | succ M ih => rw [Finset.sum_range_succ, add_assoc, choose_witness_2 M, ih]
  have h_summable_norm_3 : ∑ u ∈ Finset.range N, Module.finrank ℂ (Q u) = r := by
    have := h_telescope_result N
    rw [hbot, finrank_bot, add_zero] at this
    exact this
  set mm : ℕ → ℕ := fun u => Module.finrank ℂ (Q u)
  have last_component_3 : ∑ ρ ∈ Finset.range k, ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u = r := by
    rw [Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_range.2 (Nat.mod_lt u hk))]
    exact h_summable_norm_3
  obtain ⟨ρ, -, hρr⟩ : ∃ ρ ∈ Finset.range k,
      r ≤ k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u := by
    refine Finset.exists_le_of_sum_le (f := fun _ => r)
      (g := fun ρ => k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u)
      (Finset.nonempty_range_iff.2 hk.ne') ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, last_component_3]
  set T := (Finset.range N).filter (fun u => u % k = ρ)
  set orbit_closure_and_subspace_codimension : ℕ → ℝ := fun u => ∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2
  have h_mod_eq_rho : ∀ i : Fin T.card, (T.equivFin.symm i : ℕ) % k = ρ := fun i =>
    (Finset.mem_filter.1 (T.equivFin.symm i).2).2
  refine ⟨T.card, fun i => ((T.equivFin.symm i : ℕ) + k - 1) / k, fun i => T.equivFin.symm i,
    fun i => mm (T.equivFin.symm i), fun i => product_at_index_definition (T.equivFin.symm i), ∑ u ∈ T, orbit_closure_and_subspace_codimension u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    have := ceil_div_injective hk ((h_mod_eq_rho i).trans (h_mod_eq_rho i').symm) h
    exact T.equivFin.symm.injective (Subtype.ext this)
  · exact fun i => ceil_div_bounds hk _
  · exact fun i j => hgf _ j
  · exact fun i => h_diff_on _
  · intro i x hx
    refine (hbound _ x hx).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact Finset.single_le_sum (f := orbit_closure_and_subspace_codimension) (fun u _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun i _ => sq_nonneg _) (T.equivFin.symm i).2
    · simp only [height_bound_conjectures_2.le_sq_bound, squared_norm_sum_main_multivariable_approximation]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · calc r ≤ k * ∑ u ∈ T, mm u := hρr
      _ = k * ∑ i : Fin T.card, mm (T.equivFin.symm i) := by
        rw [Equiv.sum_comp T.equivFin.symm (fun x : T => mm x), Finset.sum_coe_sort T mm]

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.smooth_approximation_tools_2.analytic_function_algebra.geometric_data_bundle
