import Proofs.witt_vector_construction_2
import Auxiliary.witt_teichmuller_twist
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p) in
private def vertex_weight_fn (f : ι → ℤ) (v : tree_node_tree_pullback_submodule dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2

private theorem weight_negation_height_and_lattice_definitions (f : ι → ℤ) (a : grid_index_type dep) :
    Finsupp.weight (vertex_weight_fn p (-f)) a = -Finsupp.weight (vertex_weight_fn p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, vertex_weight_fn, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private theorem finsupp_weight_subset_sum [DecidableEq ι] (T : Finset ι) (a : grid_index_type dep) :
    Finsupp.weight (vertex_weight_fn p fun l => if l ∈ T then (1 : ℤ) else 0) a = ∑ l ∈ T, (level_weight p a l :
        ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [level_weight]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [level_weight, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [level_weight, vertex_weight_fn, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]

private theorem weight_prime_normalization [Fact p.Prime] {n : ℕ} (a : grid_index_type fun _ : ι => n) :
    field_extension_degree p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (vertex_weight_fn p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [field_extension_degree]
  | add a b ha hb => rw [weighted_sum_additive_in_finsupp, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [field_extension_degree, Finsupp.weight_single, Pi.one_apply, one_mul, monomial_weight, vertex_weight_fn, nsmul_eq_mul]
    push_cast
    ring

private theorem support_weight_zero_implies_coeff_zero [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l) {a : grid_index_type
    dep}
    (ha : Finsupp.weight (vertex_weight_fn p f) a ≤ 0) {v : tree_node_tree_pullback_submodule dep} (boolean_component_weight : v ∈
        a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 boolean_component_weight)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (vertex_weight_fn p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • vertex_weight_fn p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) boolean_component_weight
    simpa [nsmul_eq_mul, vertex_weight_fn] using this
  by_contra kernel_nonzero
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm kernel_nonzero)
  have := mul_pos hav (mul_pos hf' hp)
  linarith

private theorem teichmuller_vdw_congruence_single_index [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (vertex_weight_fn (dep := dep) p f)) (f l) m (teichm_ller_lift p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (teichm_ller_lift p dep K l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) := dite_eq_left hj
    rw [h]
    exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (vertex_weight_fn p f) _
  · have h0 : (teichm_ller_lift p dep K l).coeff j = 0 := by simp [teichm_ller_lift, hj]
    rw [h0]
    exact zero_mem _

private theorem wit_vector_teichmuller_lift_property [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (vertex_weight_fn (dep := dep) p f)) 0 m (WittVector.map (C : K →+* computable_with_exp_bound K dep)
        c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _

private theorem wit_vector_coeff_weight_determination [Fact p.Prime] {x : WittVector p (computable_with_exp_bound K dep)} {f : ι → ℤ} {γ :
    ℤ} {m : ℕ}
    (h₁ : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (vertex_weight_fn p f)) γ m x)
    {γ' : ℤ} (h₂ : valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (vertex_weight_fn p (-f))) γ' m x) (hγ : γ' = -γ) {j : ℕ} (hj :
        j ≤ m)
    {a : grid_index_type dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (vertex_weight_fn p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := valuation_weight_filtration.weight_filtration_mem_iff.1 (h₁ j hj) a ha
  have e₂ := valuation_weight_filtration.weight_filtration_mem_iff.1 (h₂ j hj) a ha
  rw [weight_negation_height_and_lattice_definitions] at e₂
  linarith

private theorem vdw_congruence_frobenius_power [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {s : ℤ} {m : ℕ}
    {y : WittVector p S} (hy : valuation_weight_filtration.coeff_in_filter_scaled Φ s m y) (n : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ (s * ((n - 1 : ℕ) : ℤ)) m (teichmuller_geometric_partial_sum p n y) := by
  have ht : valuation_weight_filtration.coeff_in_filter_scaled Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    valuation_weight_filtration.coeff_in_filter_scaled.witt_vector_predicate_teichmuller (by simpa using hy 0 (Nat.zero_le m))
  have boolean_component_weight : valuation_weight_filtration.coeff_in_filter_scaled Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.tag_negate
  unfold teichmuller_geometric_partial_sum
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun i hi => ((ht.pow _).mul (boolean_component_weight.pow _)).approx_eq_gamma ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring

private theorem wit_vector_sum_teichmuller_property [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β] (c : β → WittVector p K)
    (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (vertex_weight_fn p f)) γ m
      (∑ b, WittVector.map (C : K →+* computable_with_exp_bound K fun _ : ι => n) (c b) * teichm_ller_lift p (fun _ : ι => n) K (l b)) :=
  valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun b _ =>
    ((wit_vector_teichmuller_lift_property f (c b) m).mul (teichmuller_vdw_congruence_single_index f (l b) m)).approx_eq_gamma (by
        rw [hf, zero_add])

theorem main_result_27 : witt_coeff_support_property := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v boolean_component_weight
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := wit_vector_sum_teichmuller_property (K := K) (n := n) c l g (γ := 0) (fun b => if_pos ⟨b, rfl⟩) j j le_rfl
    have hw := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
    rw [zero_mul] at hw
    have h0 := support_weight_zero_implies_coeff_zero hg hw boolean_component_weight
    by_contra hn
    simp only [g, if_neg hn] at h0
    exact one_ne_zero h0
  · have h₁ := wit_vector_sum_teichmuller_property (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := wit_vector_sum_teichmuller_property (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := wit_vector_coeff_weight_determination h₁ h₂ rfl le_rfl ha
    rw [weight_prime_normalization, hw]
    push_cast
    ring

private theorem wit_vector_frobenius_weight_identity [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N) (f : Fin (N +
    1) → ℤ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (vertex_weight_fn p f)) (f 0 * m + f i.succ) m (witt_vector_indexed_construction p K m N i) :=
  ((vdw_congruence_frobenius_power (teichmuller_vdw_congruence_single_index (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m) (m +
      1)).mul
    (teichmuller_vdw_congruence_single_index f i.succ m)).approx_eq_gamma (by simp)

theorem main_approximation_theorem_polynomial_system_degree_bounds : witt_coeff_valuation_pattern := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (level_weight p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := wit_vector_frobenius_weight_identity (p := p) (K := K) m N i fun k => if k ∈ ({l} : Finset (Fin (N +
        1))) then 1 else 0
    have h₂ := wit_vector_frobenius_weight_identity (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := wit_vector_coeff_weight_determination h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [finsupp_weight_subset_sum, Finset.sum_singleton] at hw
    exact hw
  have h0 : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h := key 0
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0.symm, one_mul, add_zero] at h
    exact_mod_cast h
  · have h := key i.succ
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0, zero_mul, zero_add, one_mul] at h
    exact_mod_cast h
  · have h := key k.succ
    have h1 : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have h2 : i.succ ≠ k.succ := fun e => hk (Fin.succ_inj.1 e).symm
    simp only [Finset.mem_singleton, if_neg h1, if_neg h2, zero_mul, add_zero] at h
    exact_mod_cast h

private theorem witt_vector_coefficient_identity_polynomial_system_degree_bounds [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι) (y :
    Fin N → ι)
    (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (vertex_weight_fn p f)) (f u) m
      (teichm_ller_lift p (fun _ : ι => n) K u - teichm_ller_lift p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* computable_with_exp_bound K fun _ : ι => n) (c k) * teichm_ller_lift p (fun _ : ι => n) K (y
            k)) := by
  rw [sub_eq_add_neg]
  exact (teichmuller_vdw_congruence_single_index f u m).add (valuation_weight_filtration.coeff_in_filter_scaled.tag_negate (((teichmuller_vdw_congruence_single_index f e m).mul
    (wit_vector_sum_teichmuller_property (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).approx_eq_gamma (by ring)))

theorem witt_vector_coefficient_support : wittr_vector_coefficient_support := by
  intro p _ K _ ι _ n N c u e y h_u_fourth_bound hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (level_weight p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := witt_vector_coefficient_identity_polynomial_system_degree_bounds (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := witt_vector_coefficient_identity_polynomial_system_degree_bounds (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← finsupp_weight_subset_sum]
    exact wit_vector_coeff_weight_determination h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v boolean_component_weight => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_univ _)))
    have h_u_leq_abs_a : u ∈ A := Finset.mem_insert_self _ _
    have h_result_5 : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := witt_vector_coefficient_identity_polynomial_system_degree_bounds (n := n) c u e y g
      (fun k => by simp only [g, if_pos h_u_leq_abs_a, if_pos h_result_5, if_pos (hyA k), add_zero]) j j le_rfl
    have hw := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
    simp only [g, if_pos h_u_leq_abs_a, zero_mul] at hw
    have h0 := support_weight_zero_implies_coeff_zero hg hw boolean_component_weight
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, if_neg hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)),
        if_neg (by simp [(hy k).1, (hy k).2])]
      ring)
    rw [Finset.sum_pair h_u_fourth_bound, if_pos (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h
  · have he : e ∉ insert u (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨h_u_fourth_bound.symm, fun k => (hy k).2⟩
    have h := key (insert u (Finset.univ.image y)) (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_neg he,
        if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      ring)
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab), if_pos
        (Finset.mem_insert_self _ _),
      one_mul] at h
    exact_mod_cast h

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
