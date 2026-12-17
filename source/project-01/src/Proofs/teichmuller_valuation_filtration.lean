module
public import Proofs.witt_vector_polynomials_2
public import Proofs.filtered_submodule_product
public import Proofs.finsupp_weighted_map

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.V.number_field_p_adic_transfer bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem

namespace witt_valuation_ring_filtration

section T_structure_bundle
variable {p : ℕ} {K : Type} [Field K] {ι : Type}

theorem coeff_zero_equals_X (m : ℕ) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
  try rfl

theorem teichmuller_X_pow (m : ℕ) (l : ι) :
    d_minus p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) ^ p ^ m := by
  rw [d_minus, aeval_X, coeff_zero_equals_X, Nat.add_sub_cancel]
  try rfl

variable [Fact p.Prime]

theorem ghost_coeff_scaled_teichmuller (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * adjugate_times_eval (dep := fun _ : ι => m + 1) p (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [adjugate_times_eval, Nat.cast_pow, zero_add]
  rw [pow_succ]
  field_simp
  ring

theorem frobenius_twist_valuation_bound (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    d_minus p (fun _ : ι => m + 1) K F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := weighted_degree_support.support_of_image_bounded
    (f := fun l => (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1)) (e := fun _ => p ^ m)
    (fun l => teichmuller_X_pow m l) hb
  have hw : degree_2 (dep := fun _ : ι => m + 1) p τ (weighted_degree_support.up (fun l => (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    weighted_degree_support.finsupp_weight_up (fun l => ghost_coeff_scaled_teichmuller m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht

theorem variable_in_valuation_ball (m : ℕ) (ω : ι → ℝ) {t₀ : ℝ} (l : ι) (h0 : 0 ≤ ω l) (hl : ω l ≤ t₀) :
    d_minus p (fun _ : ι => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω t₀ := by
  have h := frobenius_twist_valuation_bound (p := p) (K := K) m (X l) ω (ω l) h0 (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rw [totalDegree_X, Nat.cast_one, mul_one] at h
  exact filter_monotone_in_gamma hl h
end T_structure_bundle

section dual_span_set
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem product_in_valuation_ring_witt_valuation_ring_filtration {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → computable_with_exp_bound K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b i)) : ∏ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_in_filtered_module_at_zero le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact norm_set_mul (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem span_mul_valuation_inequality {M : Submodule K (computable_with_exp_bound K dep)} {y : computable_with_exp_bound K dep} {s t : ℝ} (hy : y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 s) :
    Submodule.span K {y} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 t ≤ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (submodule_valuation_mul hy hb)

theorem submodule_valuation_shift {A I S : Submodule K (computable_with_exp_bound K dep)} {x y : computable_with_exp_bound K dep} {k c₁ k' : ℕ} (hk : k + c₁ ≤ k')
    (hy : y ∈ (A ⊔ I ⊔ Submodule.span K {x}) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k) (hx : x ∈ (S ⊔ I) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) :
    y ∈ (A ⊔ I ⊔ S) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k' := by
  rw [Submodule.sup_mul] at hy
  refine (show _ ≤ (A ⊔ I ⊔ S) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k' from sup_le ?_ ?_) hy
  · exact mul_le_mul' le_sup_left (filter_monotone_in_gamma (by exact_mod_cast (by omega : k ≤ k')))
  · refine (span_mul_valuation_inequality hx).trans (mul_le_mul' (sup_le le_sup_right
      ((le_sup_right : I ≤ A ⊔ I).trans le_sup_left)) (filter_monotone_in_gamma ?_))
    exact_mod_cast (by omega : c₁ + k ≤ k')

theorem negative_valuation_coeff_zero {ω : ι → ℝ} {γ : ℝ} (hγ : γ < 0) {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q.coeff 0 = 0 := by
  by_contra h
  have h' := (mem_closed_sublevel_iff.1 hQ) 0 (mem_support_iff.2 h)
  rw [degree_2, map_zero] at h'
  linarith

theorem trivial_filtration_is_zero [IsEmpty (tree_node_tree_pullback_submodule dep)] {ω : ι → ℝ} {P : computable_with_exp_bound K dep} (hP : P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 1) : P = 0 := by
  rw [eq_C_of_isEmpty P]
  by_cases h : P.coeff 0 = 0
  · rw [h, map_zero]
  · have h' := (mem_closed_superlevel_iff.1 hP) 0 (mem_support_iff.2 h)
    rw [degree_2, map_zero] at h'
    linarith
end dual_span_set

section fiber_sum_bound_chart_section_projection

theorem sum_if_leq_range_plus_const {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i : Fin d, (if (i : ℕ) < j then f i else x) ≤ ∑ i ∈ Finset.range j, f i + d * x := by
  calc ∑ i : Fin d, (if (i : ℕ) < j then f i else x) = ∑ i ∈ Finset.range d, (if i < j then f i else x) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else x) d
    _ = ∑ i ∈ (Finset.range d).filter (· < j), f i + ∑ i ∈ (Finset.range d).filter (fun i => ¬ i < j), x :=
        Finset.sum_ite _ _
    _ ≤ ∑ i ∈ Finset.range j, f i + d * x := by
        have h1 : (Finset.range d).filter (· < j) = Finset.range j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range d).le
end fiber_sum_bound_chart_section_projection


section frobenius
variable {p : ℕ} [Fact p.Prime]

def ghost_component_map_witt_valuation_ring_filtration (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem ghost_component_map_eval (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    ghost_component_map_witt_valuation_ring_filtration R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem ghost_component_eval_commute {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    ghost_component_map_witt_valuation_ring_filtration (computable_with_exp_bound K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y l)) P) =
      d_minus p (fun _ : ι => m + 1) K (rename y (map (ghost_component_map_witt_valuation_ring_filtration K m) P)) := by
  have h : (ghost_component_map_witt_valuation_ring_filtration (computable_with_exp_bound K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y l)) =
      (d_minus p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (ghost_component_map_witt_valuation_ring_filtration K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, ghost_component_map_eval, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, d_minus, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', ghost_component_map_eval, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, d_minus, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem map_totalDegree_le_number_field_main_result {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)
end frobenius

section triple_from_pair
variable {K σ μ : Type} [Field K]

theorem homogeneous_poly_expansion_via_mon [Fintype μ] {κ : ℕ} (mon : μ → σ →₀ ℕ) (h_nat_degree_bound_3 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) :
    f = ∑ j, f.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  conv_lhs => rw [as_sum f]
  rw [Finset.sum_subset (s₂ := Finset.univ.image mon) ?_ ?_, Finset.sum_image (fun x _ y _ h => h_nat_degree_bound_3 h)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  · intro x hx
    obtain ⟨j, rfl⟩ := hsurj x (by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.1 hx))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · intro x _ hx
    rw [notMem_support_iff.1 hx, monomial_zero]
end triple_from_pair

def homogeneous_component_lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ} [Fintype μ]
    (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) : local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • d_minus p _ K (X ((.inr (.inr (.inr (b, j, false))) : variable_index_type_number_field_p_adic_transfer α β μ), i))

def mixed_product_polynomial {K : Type} [Field K] {n d : ℕ} {ι : Type} (g : local_chart_data_theta_series_lie_algebra K n ι) (h ℓ w : Fin d → local_chart_data_theta_series_lie_algebra K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) : local_chart_data_theta_series_lie_algebra K n ι :=
  g * ∏ i : Fin d, if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

theorem mixed_product_weight_bound {ι : Type} {n : ℕ} (ω : ι → ℝ) (g : local_chart_data_theta_series_lie_algebra K n ι) (h ℓ w : Fin d → local_chart_data_theta_series_lie_algebra K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) {cg ch cg_ch_bound card_fin_func_bound : ℝ} (hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω cg) (hh : ∀ i, h i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω ch)
    (hℓ : ∀ i, ℓ i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω cg_ch_bound) (hw : ∀ i, w i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω card_fin_func_bound) :
    mixed_product_polynomial g h ℓ w a G j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (cg + ∑ i : Fin d,
      if (i : ℕ) < j then ((a + G i) * cg_ch_bound + G i * (d - 1) * card_fin_func_bound) else a * ch) := by
  unfold mixed_product_polynomial
  refine norm_set_mul hg (product_in_valuation_ring_witt_valuation_ring_filtration _ _ _ fun i _ => ?_)
  split_ifs
  · refine norm_set_mul ?_ ?_
    · have h1 := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hℓ i) (a + G i)
      push_cast at h1
      exact h1
    · have h1 := product_in_valuation_ring_witt_valuation_ring_filtration (Finset.univ.erase i) (fun i' => w i' ^ G i) (fun _ => (G i : ℝ) * card_fin_func_bound)
        fun i' _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hw i') (G i)
      refine filter_monotone_in_gamma (le_of_eq ?_) h1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Fin.pos i)]
      push_cast
      ring
  · exact pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hh i) a
end degrees

section power_two_le_n
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α β σ μ : Type} {d m : ℕ}

theorem ghost_component_in_weighted_ball (ω : variable_index_type_number_field_p_adic_transfer α β μ × Fin d → ℝ) {t₀ : ℝ} (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (j : Fin 4)
    (i : Fin d) : witt_vector_coefficient_power (α := α) (β := β) (μ := μ) p K (m + 1) j i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω t₀ :=
  variable_in_valuation_ball m ω _ (hω _).1 (hω _).2

theorem denominator_weight_bound [CharP K p] (ω : variable_index_type_number_field_p_adic_transfer α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ} (hN : ∀ i, (den i).totalDegree ≤ N) (i : Fin d) :
    denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (t₀ * N) := by
  have h := ghost_component_eval_commute (K := K) m (fun l => (((.inl (.inl l)) : variable_index_type_number_field_p_adic_transfer α β μ), i)) (den i)
  rw [ghost_component_map_eval] at h
  rw [denominator_coefficient_power, Nat.add_sub_cancel, h]
  refine filter_monotone_in_gamma (mul_le_mul_of_nonneg_left ?_ ht) (frobenius_twist_valuation_bound m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans ((map_totalDegree_le_number_field_main_result _ _).trans (hN i))

theorem combined_weight_bound [CharP K p] (ω : variable_index_type_number_field_p_adic_transfer α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀)
    (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ}
    (hN : ∀ i, (den i).totalDegree ≤ N) (E : ℕ) :
    denominator_product_power (β := β) (μ := μ) p K (m + 1) den E ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (d * (E * (t₀ + t₀ * N))) := by
  have h := product_in_valuation_ring_witt_valuation_ring_filtration Finset.univ
    (fun i => (witt_vector_coefficient_power (α := α) (β := β) (μ := μ) p K (m + 1) 1 i * denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i) ^ E)
    (fun _ => E * (t₀ + t₀ * N))
    fun i _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (norm_set_mul (ghost_component_in_weighted_ball ω hω 1 i) (denominator_weight_bound ω ht (fun q => (hω q).2) den hN i)) E
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem homogeneous_weight_bound (ω : variable_index_type_number_field_p_adic_transfer α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (e : σ → α) {κ : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) (i : Fin d) :
    renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (t₀ * κ) := by
  unfold renamed_polynomial_element
  refine filter_monotone_in_gamma (mul_le_mul_of_nonneg_left ?_ ht) (frobenius_twist_valuation_bound m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans hf.totalDegree_le

theorem linear_combination_X_weight_bound [Fintype μ] (ω : variable_index_type_number_field_p_adic_transfer α β μ × Fin d → ℝ) {s' : ℝ} (c : μ → K)
    (y : μ → variable_index_type_number_field_p_adic_transfer α β μ) (i : Fin d) (h : ∀ j, 0 ≤ ω (y j, i) ∧ ω (y j, i) ≤ s') :
    ∑ j, c j • d_minus p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K (X (y j, i)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω s' :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (variable_in_valuation_ball m ω _ (h j).1 (h j).2)

theorem minus_correction_in_ideal [CharP K p] (T_structure_bundle : ideal_membership_conditions) [Fintype α] [Fintype β] [Fintype μ] {k a E κ : ℕ} (hk : 1 ≤ k)
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (h_nat_degree_bound_3 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ)
    (b : μ) (i : Fin d) :
    monomial_expansion_element (α := α) (β := β) p K (m + 1) mon f b i -
        (d_minus p _ K (X ((.inr (.inr (.inl b)) : variable_index_type_number_field_p_adic_transfer α β μ), i)) * renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e f i +
          witt_vector_coefficient_power (α := α) (β := β) (μ := μ) p K (m + 1) 3 i * homogeneous_component_lift p K (m + 1) mon f b i) ∈
      evaluation_submodule_bounded_height_framework p K (m + 1) k (evaluated_witt_polynomial p K (m + 1) den num e u a E mon) := by
  have hrel := (T_structure_bundle p K α β σ μ (m + 1) d k a E den num e u mon (Nat.succ_pos m) hk i).2.2.1 b
  have group_convolution_form : renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e f i =
      ∑ j, f.coeff (mon j) • renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e (monomial (mon j) (1 : K)) i := by
    conv_lhs => rw [homogeneous_poly_expansion_via_mon mon h_nat_degree_bound_3 hsurj hf]
    simp only [renamed_polynomial_element, map_sum, map_smul]
  rw [group_convolution_form]
  simp only [monomial_expansion_element, homogeneous_component_lift, Finset.mul_sum, mul_smul_comm, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hrel j)
end power_two_le_n

section seq_elem
variable {p : ℕ} {K : Type} [Field K] {n : ℕ}

theorem null_space_weight_bound {ι κ φ : Type} {k : ℕ} (r : valuation_ring_structure p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n) : null p K n k r τ γ U 1 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ 0) := by
  show null p K n k r τ γ U (0 + 1) ≤ _
  rw [null, null, bot_sup_eq]
  exact inf_le_left.trans inf_le_right

variable {α β σ μ : Type} {d : ℕ}

theorem product_formula_witt_valuation_ring_filtration (G : ℕ → ℕ) (j : ℕ) :
    var_selector (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) () =
      (∏ i, witt_vector_coefficient_power (α := α) (β := β) (μ := μ) p K n 3 i) ^ G j := by
  simp [var_selector, witt_vector_coefficient_power]

variable [Fact p.Prime]

theorem inductive_step_membership [Fintype μ] {k' a E : ℕ} {den : Fin d → MvPolynomial α (WittVector p K)}
    {num : Fin d → β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α} {mon : μ → σ →₀ ℕ}
    {τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ} {γ : ℕ → ℝ} {G : ℕ → ℕ} {j : ℕ} {y : local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d)}
    (h1 : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k') (h2 : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun q : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => τ q.1) (γ (j + 1)))
    (h3 : y ∈ (Submodule.span K {var_selector (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) ()} ⊔
      evaluation_submodule_bounded_height_framework p K n k' (evaluated_witt_polynomial p K n den num e u a E mon) ⊔ iterate_next p K n k' den num e u a E mon τ γ G (j + 1)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k') :
    y ∈ iterate_next p K n k' den num e u a E mon τ γ G (j + 1 + 1) := by
  unfold iterate_next
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
    Submodule.mem_iInf _ |>.2 fun _ => h3⟩)
end seq_elem

end witt_valuation_ring_filtration

open witt_valuation_ring_filtration in
theorem inductive_ideal_membership_step_witt_vector_teichmuller_main_3 : main_implication_step3_proposition := by
  intro reduce_to_single_pivot T_structure_bundle d N n a' κ E c₁ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (E * (N + 1) + a' * κ), fun G => ?_⟩
  obtain ⟨k, hk⟩ := reduce_to_single_pivot d a' (d * (E * (N + 1)) + κ + 1) (fun i => G i)
  refine ⟨k + c₁ + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u a mon h τ t s γ hden h_nat_degree_bound_3 hsurj hhom hτ hs hγ
    hstart b => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e0 : main_test_polynomial (β := β) p K (m + 1) den mon h a' E G b = 1 := by simp [main_test_polynomial, denominator_product_power]
    have e1 : denominator_product_power (β := β) (μ := μ) p K (m + 1) den E *
        ∏ i, renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' = 1 := by simp [denominator_product_power]
    rw [e0]
    by_cases h_diag_bound_2 : 0 ≤ γ 0
    · unfold iterate_next
      rw [null, null, bot_sup_eq]
      refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨one_in_filtered_module_at_zero (Nat.cast_nonneg _), one_in_filtered_module_at_zero h_diag_bound_2⟩,
        Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
      have hp : var_selector (α := α) (β := β) (μ := μ) (d := 0) p K (m + 1) G 0 () = 1 := by simp [var_selector]
      rw [hp]
      exact submodule_in_filtered_product_nonneg (Nat.cast_nonneg _)
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    · exfalso
      rw [e1] at hstart
      have hS : ∀ y ∈ iterate_next p K (m + 1) k' den num e u a E mon τ γ G 1 ⊔
          evaluation_submodule_bounded_height_framework p K (m + 1) k' (evaluated_witt_polynomial p K (m + 1) den num e u a E mon), constantCoeff y = 0 := by
        intro y hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy₂
        have : IsEmpty (tree_node_tree_pullback_submodule fun _ : (β ⊕ Bool ⊕ μ × μ) × Fin 0 => m + 1) := ⟨fun v => v.1.1.2.elim0⟩
        rw [trivial_filtration_is_zero (Submodule.mem_inf.1 hP).1, map_zero, add_zero, constantCoeff_eq]
        exact negative_valuation_coeff_zero (lt_of_not_ge h_diag_bound_2) (null_space_weight_bound _ _ _ _ hy₁)
      have h1 : constantCoeff (1 : local_chart_data_theta_series_lie_algebra K (m + 1) (variable_index_type_number_field_p_adic_transfer α β μ × Fin 0)) = 0 :=
        Submodule.mul_induction_on hstart (fun y hy z _ => by rw [map_mul, hS y hy, zero_mul])
          (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
      simp at h1
  · have ht : 0 ≤ t := (hτ (.inr (.inl 0))).1.trans (hτ _).2
    have from_membership : 1 ≤ k' := by omega
    have house_one_le_one_house_function_and_theta_polynomials : ∀ q : variable_index_type_number_field_p_adic_transfer α β μ × Fin d,
        0 ≤ (1 : variable_index_type_number_field_p_adic_transfer α β μ × Fin d → ℝ) q ∧ (1 : variable_index_type_number_field_p_adic_transfer α β μ × Fin d → ℝ) q ≤ 1 := fun q => by simp
    have hc : (1 : ℝ) ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ d * (E * (N + 1)) + κ + 1)
    have one_mem_phi : ∀ q : variable_index_type_number_field_p_adic_transfer α β μ × Fin d, 0 ≤ (1 : variable_index_type_number_field_p_adic_transfer α β μ × Fin d → ℝ) q ∧
        (1 : variable_index_type_number_field_p_adic_transfer α β μ × Fin d → ℝ) q ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) :=
      fun q => ⟨(house_one_le_one_house_function_and_theta_polynomials q).1, (house_one_le_one_house_function_and_theta_polynomials q).2.trans hc⟩
    let g := denominator_product_power (β := β) (μ := μ) p K (m + 1) den E
    let hb : Fin d → local_chart_data_theta_series_lie_algebra K (m + 1) (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
      fun i => renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e (h i) i
    let ℓ : Fin d → local_chart_data_theta_series_lie_algebra K (m + 1) (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
      fun i => monomial_expansion_element (β := β) p K (m + 1) mon (h i) (b i) i
    let tb : Fin d → local_chart_data_theta_series_lie_algebra K (m + 1) (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
      fun i => d_minus p _ K (X ((.inr (.inr (.inl (b i))) : variable_index_type_number_field_p_adic_transfer α β μ), i))
    let bound_n_H : Fin d → local_chart_data_theta_series_lie_algebra K (m + 1) (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
      fun i => witt_vector_coefficient_power (α := α) (β := β) (μ := μ) p K (m + 1) 3 i
    let vb : Fin d → local_chart_data_theta_series_lie_algebra K (m + 1) (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
      fun i => homogeneous_component_lift p K (m + 1) mon (h i) (b i) i
    have hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      refine filter_monotone_in_gamma ?_ (combined_weight_bound 1 zero_le_one house_one_le_one_house_function_and_theta_polynomials den hden E)
      push_cast
      nlinarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    have reduce_polynomial_identity_to_S : ∀ j : Fin d, mixed_product_polynomial g hb ℓ bound_n_H a' G (j + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
        mixed_product_polynomial g hb ℓ bound_n_H a' G (j + 1) ∈ (Submodule.span K {(∏ i, bound_n_H i) ^ G j} ⊔
          evaluation_submodule_bounded_height_framework p K (m + 1) k' (evaluated_witt_polynomial p K (m + 1) den num e u a E mon) ⊔
            Submodule.span K {mixed_product_polynomial g hb ℓ bound_n_H a' G j}) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k :=
      hk p K _ (m + 1) (evaluation_submodule_bounded_height_framework p K (m + 1) k' (evaluated_witt_polynomial p K (m + 1) den num e u a E mon)) g hb ℓ tb bound_n_H vb hg
        fun i => ⟨filter_monotone_in_gamma (by
            push_cast
            have : (0 : ℝ) ≤ d * (E * (N + 1)) := by positivity
            linarith)
            (homogeneous_weight_bound 1 zero_le_one (fun q => (house_one_le_one_house_function_and_theta_polynomials q).2) e (hhom i) i),
          linear_combination_X_weight_bound 1 _ _ i fun _ => one_mem_phi _,
          variable_in_valuation_ball m 1 _ (one_mem_phi _).1 (one_mem_phi _).2,
          ghost_component_in_weighted_ball 1 one_mem_phi 3 i,
          linear_combination_X_weight_bound 1 _ _ i fun _ => one_mem_phi _,
          minus_correction_in_ideal T_structure_bundle from_membership den num e u mon h_nat_degree_bound_3 hsurj (hhom i) (b i) i⟩
    have h_recursive_bound : ∀ j, j < d → mixed_product_polynomial g hb ℓ bound_n_H a' G j ∈
        (iterate_next p K (m + 1) k' den num e u a E mon τ γ G (j + 1) ⊔
          evaluation_submodule_bounded_height_framework p K (m + 1) k' (evaluated_witt_polynomial p K (m + 1) den num e u a E mon)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c₁ →
        mixed_product_polynomial g hb ℓ bound_n_H a' G (j + 1) ∈ iterate_next p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j hj hx
      obtain ⟨h1, h2⟩ := reduce_polynomial_identity_to_S ⟨j, hj⟩
      refine inductive_step_membership (filter_monotone_in_gamma (by exact_mod_cast (by omega : k ≤ k')) h1) ?_ ?_
      · have hF := mixed_product_weight_bound (fun q : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => τ q.1) g hb ℓ bound_n_H a' G (j + 1)
          (cg := d * (E * (t + t * N))) (ch := t * κ) (cg_ch_bound := s) (card_fin_func_bound := τ (.inr (.inl 3)))
          (combined_weight_bound _ ht (fun q => hτ q.1) den hden E)
          (fun i => homogeneous_weight_bound _ ht (fun q => (hτ q.1).2) e (hhom i) i)
          (fun i => linear_combination_X_weight_bound _ _ _ i fun j => ⟨(hτ _).1, hs (b i) j⟩)
          (fun i => variable_in_valuation_ball m _ _ (hτ _).1 le_rfl)
        refine filter_monotone_in_gamma ?_ hF
        have hsum := sum_if_leq_range_plus_const (d := d) (j := j + 1) hj
          (fun i => ((a' : ℝ) + G i) * s + G i * ((d : ℝ) - 1) * τ (.inr (.inl 3))) (x := a' * (t * κ))
          (by positivity)
        have h_gamma_applied := hγ j hj
        have hc₀ : ((d * (E * (N + 1) + a' * κ) : ℕ) : ℝ) * t = d * (E * (t + t * N)) + d * (a' * (t * κ)) := by
          push_cast
          ring
        linarith
      · rw [product_formula_witt_valuation_ring_filtration]
        exact submodule_valuation_shift (by omega) h2 hx
    have cubic_diophantine_bound_for_helper_fn : ∀ j, j < d → mixed_product_polynomial g hb ℓ bound_n_H a' G (j + 1) ∈
        iterate_next p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j
      induction j with
      | zero =>
        intro hj
        refine h_recursive_bound 0 hj ?_
        have e0 : mixed_product_polynomial g hb ℓ bound_n_H a' G 0 = g * ∏ i, hb i ^ a' := by simp [mixed_product_polynomial]
        rw [e0]
        exact hstart
      | succ j ih =>
        intro hj
        exact h_recursive_bound (j + 1) hj (submodule_in_filtered_product_nonneg (Nat.cast_nonneg _) (Submodule.mem_sup_left (ih (by omega))))
    have hlast : mixed_product_polynomial g hb ℓ bound_n_H a' G d = main_test_polynomial (β := β) p K (m + 1) den mon h a' E G b := by
      unfold mixed_product_polynomial main_test_polynomial
      exact congrArg (fun x => g * x) (Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true i.isLt))
    have := cubic_diophantine_bound_for_helper_fn (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, hlast] at this
    exact this

end bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
