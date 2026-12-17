import Proofs.witt_vector_frobenius_2
import Proofs.homogeneous_poly_involution

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (x1_power_division)

namespace bivariate_poly_degree_swap

variable {K : Type} [Field K] {d r : ℕ}

theorem homogeneous_total_degree_le {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem sum_total_degree_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem nat_cast_total_degree_zero_bivariate_poly_degree_swap {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def pair_index_bivariate_poly_degree_swap (r : ℕ) (i : Fin d) : Fin 2 → move_type r × Fin d :=
  ![(move_type.index_one_index_type_constructors_3, i), (move_type.index_zero_index_type_constructors_3, i)]

def swap_variables (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  rename (Equiv.swap (0 : Fin 2) 1) h

theorem swap_preserves_nonzero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : swap_variables h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem swap_preserves_homogeneous {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (swap_variables h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem swap_rename_composition (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (pair_index_bivariate_poly_degree_swap r i) (swap_variables (h i)) = eval_two_variable_substitution K d r h i := by
  have e : (rename (pair_index_bivariate_poly_degree_swap r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (move_type.index_zero_index_type_constructors_3, i), X (move_type.index_one_index_type_constructors_3, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [pair_index_bivariate_poly_degree_swap]
  exact DFunLike.congr_fun e (h i)

def quadratic_form_variable (r : ℕ) (i : Fin d) : MvPolynomial (move_type r × Fin d) K :=
  X (move_type.eta_index, i) * X (move_type.index_zero_index_type_constructors_3, i) + X (move_type.theta_index, i) * X (move_type.index_one_index_type_constructors_3, i)

def binomial_term (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (move_type r × Fin d) K :=
  X (move_type.eta_index, i) ^ k * X (move_type.theta_index, i) ^ (G - k) *
      (G.choose k : MvPolynomial (move_type r × Fin d) K)

def geometric_sum_poly (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (move_type r × Fin d) K :=
  ∑ j ∈ Finset.range G, quadratic_form_variable r i ^ j * C c ^ (G - 1 - j)

theorem poly_f_total_degree_le_two (i : Fin d) :
    (quadratic_form_variable (K := K) r i).totalDegree ≤ 2 := by
  unfold quadratic_form_variable
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem binomial_term_degree_le_G_bivariate_poly_degree_swap (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (binomial_term (K := K) r i G k).totalDegree ≤ G := by
  unfold binomial_term
  have h1 := totalDegree_mul (X (move_type.eta_index, i) ^ k * X (move_type.theta_index, i) ^ (G - k) :
    MvPolynomial (move_type r × Fin d) K) (G.choose k : MvPolynomial (move_type r × Fin d) K)
  have h2 := totalDegree_mul (X (move_type.eta_index, i) ^ k : MvPolynomial (move_type r × Fin d) K)
    (X (move_type.theta_index, i) ^ (G - k))
  rw [nat_cast_total_degree_zero_bivariate_poly_degree_swap] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem geometric_sum_degree_le_2G (i : Fin d) (c : K) (G : ℕ) :
    (geometric_sum_poly r i c G).totalDegree ≤ 2 * G := by
  refine sum_total_degree_le _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (quadratic_form_variable (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (quadratic_form_variable (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (poly_f_total_degree_le_two (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (move_type r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem degree_bound_decomposition (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d)
    (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (move_type r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      eval_two_variable_substitution K d r h i * Q₁ + X (move_type.index_zero_index_type_constructors_3, i) ^ G * Q₂ =
        X (move_type.index_zero_index_type_constructors_3, i) ^ δ * quadratic_form_variable r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = swap_variables (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul
            (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := x1_power_division (swap_preserves_nonzero h0) (swap_preserves_homogeneous hh) hF
          (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), binomial_term r i G k * rename (pair_index_bivariate_poly_degree_swap r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), binomial_term r i G k * rename (pair_index_bivariate_poly_degree_swap r i) (q₂ k), ?_, ?_, ?_⟩
  · refine sum_total_degree_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_term_degree_le_G_bivariate_poly_degree_swap i hk')
      ((totalDegree_rename_le _ _).trans (homogeneous_total_degree_le (h₁ k)))).trans
          (by omega))
  · refine sum_total_degree_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_term_degree_le_G_bivariate_poly_degree_swap i hk')
      ((totalDegree_rename_le _ _).trans (homogeneous_total_degree_le (h₂ k)))).trans
          (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, quadratic_form_variable, add_pow,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have eval2_hom_from_base := congrArg (rename (pair_index_bivariate_poly_degree_swap r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pair_zero_eq_encode_decode_state : pair_index_bivariate_poly_degree_swap r i 0 = (move_type.index_one_index_type_constructors_3, i) := rfl
    have f1 : pair_index_bivariate_poly_degree_swap r i 1 = (move_type.index_zero_index_type_constructors_3, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, swap_rename_composition, pair_zero_eq_encode_decode_state, f1] at eval2_hom_from_base
    unfold binomial_term
    simp only [mul_pow]
    linear_combination (-(X (move_type.eta_index, i) ^ k * X (move_type.theta_index, i) ^ (G - k) *
      (G.choose k : MvPolynomial (move_type r × Fin d) K))) * eval2_hom_from_base

end bivariate_poly_degree_swap

open bivariate_poly_degree_swap in
theorem holds_weighted_homogeneous_ideal_bound_2 : bivariate_poly_degree_swap := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := degree_bound_decomposition (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (move_type.index_zero_index_type_constructors_3, i) ^ δ i * geometric_sum_poly r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (move_type.index_zero_index_type_constructors_3, i) ^ δ i : MvPolynomial (move_type r × Fin d) K)
      (geometric_sum_poly r i c G)
    have := geometric_sum_degree_le_2G (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : geometric_sum_poly r i c G * (quadratic_form_variable r i - C c) = quadratic_form_variable r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : quadratic_relation_polynomial_weighted_homogeneous_ideal_bound K d r c i = quadratic_form_variable r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (move_type r × Fin d) K) * hsum + X
        (move_type.index_zero_index_type_constructors_3, i) ^ δ i * hg

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace ghost_component_weight

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def ghost_component_weight_2 (v : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem ghost_coeff_scaled_monomial (σ : ℤ) (t : Fin 3) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) (if t = 1 then 0 else σ) m
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < const_fin_fun 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K t).coeff j = X w := by
    rw [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * ghost_component_weight_2 p m w := by
    by_cases ht : t = 1 <;> simp [ghost_component_weight_2, w, ht]
  rw [hc, hw]
  exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) (fun v => σ * ghost_component_weight_2 p m v) w

private theorem ghost_coeff_mapped_witt_vector (σ : ℤ) (θ : WittVector p K) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) 0 m
        (WittVector.map (C : K →+* computable_with_exp_bound K (const_fin_fun 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _

private theorem ghost_component_frobenius_property (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v) σ m (witt_vector_pair_construction p K m θ e i) := by
  have h0 := ghost_coeff_scaled_monomial (p := p) (K := K) (m := m) σ 0
  have h1 := ghost_coeff_scaled_monomial (p := p) (K := K) (m := m) σ 1
  have h2 := ghost_coeff_scaled_monomial (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((ghost_coeff_mapped_witt_vector σ θ).mul h0).approx_eq_gamma (zero_add σ)
  have hl := ((h1.pow e).mul h2).approx_eq_gamma (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem weight_of_support_element_ghost_component_weight {θ : WittVector p K} {e : ℕ} {a : grid_index_type (const_fin_fun 2 (m + 1))} {c : K}
    {b : grid_index_type (const_fin_fun 3 (m + 1))} (hb : b ∈ (ev K _ (witt_vector_pair_construction p K m θ e) (monomial a c)).support) :
    Finsupp.weight (ghost_component_weight_2 p m) b = ∑ i, (level_weight p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (ghost_component_weight_2 p m) b ≤ σ * ∑ i, (level_weight p a i : ℤ) := by
    intro σ
    have homogeneous_form_eval_diophantine_approximation_main_2 : ev K _ (witt_vector_pair_construction p K m θ e) (monomial a c) ∈
        (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v).F (σ * ∑ i, (level_weight p a i : ℤ)) := by
      refine filtration_bound_from_coefficients (K := K) (dep := const_fin_fun 2 (m + 1)) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => σ * ghost_component_weight_2 p m v)
          (valuation_weight_filtration.weight_filtration_monotone _)
        (fun c => ?_) (z := witt_vector_pair_construction p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c
      · exact ghost_component_frobenius_property σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := valuation_weight_filtration.weight_filtration_mem_iff.1 homogeneous_form_eval_diophantine_approximation_main_2 b hb
    have hσ : Finsupp.weight (fun v => σ * ghost_component_weight_2 p m v) b = σ * Finsupp.weight (ghost_component_weight_2 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem weight_formula_ghost_weight (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    Finsupp.weight (witt_p_weight p (const_fin_fun 2 (m + 1))) a = ∑ i, level_weight p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [level_weight]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [level_weight]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [level_weight, witt_p_weight, Finsupp.weight_single]
    · intro i _ hi
      simp [level_weight, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem weight_decomposition_in_support {θ : WittVector p K} {e : ℕ} {I : grid_index_type (const_fin_fun 2 (m + 1))}
    {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} {b : grid_index_type (const_fin_fun 3 (m + 1))}
    (hb : b ∈ (ev K _ (witt_vector_pair_construction p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (witt_p_weight p (const_fin_fun 2 (m + 1))) a : ℤ) =
      Finsupp.weight (ghost_component_weight_2 p m) b + Finsupp.weight (witt_p_weight p (const_fin_fun 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, h_const_apply⟩ := hasse_derivative_support_weight_bound ha'
  refine ⟨a, ha, ?_⟩
  rw [weight_of_support_element_ghost_component_weight hb', weight_formula_ghost_weight, weight_formula_ghost_weight, h_const_apply]
  simp [Finset.sum_add_distrib]

private theorem support_weight_split {θ : WittVector p K} {e : ℕ} {g : ℝ}
    {P P' : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (witt_p_weight p (const_fin_fun 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (witt_p_weight p (const_fin_fun 2 (m + 1))) a ≠ N) :
    P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g := by
  simp only [evaluation_submodule_height_bound_framework_4, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (witt_vector_pair_construction p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * degree_2 p 1 I ≤ (b (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (witt_vector_pair_construction p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * degree_2 p 1 I ≤ (b (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (witt_vector_pair_construction p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := weight_decomposition_in_support hb
    obtain ⟨a', ha', hd'⟩ := weight_decomposition_in_support hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end ghost_component_weight

open ghost_component_weight in
theorem holds_weighted_homogeneous_ideal_bound_3 : ghost_component_weight := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (witt_p_weight p (const_fin_fun 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (witt_p_weight p (const_fin_fun 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (witt_p_weight p (const_fin_fun 2 (m + 1))) a = N ∧
      a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have h_prod_bound : ∀ a ∈ (P - P₁).support, Finsupp.weight (witt_p_weight p (const_fin_fun 2 (m + 1))) a ≠ N :=
      fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [submodule_intersection_construction_height_bound_framework_4, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨mem_closed_sublevel_iff.2 fun a ha => mem_closed_sublevel_iff.1 h.1 a (hsupp a ha).2, fun v e he positive_definite_lattice_reduction_holds => ?_⟩
  refine support_weight_split (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) h_prod_bound
  rw [add_sub_cancel]
  exact h.2 v e he positive_definite_lattice_reduction_holds

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end
