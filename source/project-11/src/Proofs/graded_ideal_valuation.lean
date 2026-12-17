import Proofs.witt_vector_construction_2
import Proofs.witt_vector_evaluation_2
import Proofs.valuation_level_sets
import Proofs.witt_verschiebung_coefficients
import Proofs.witt_vector_variables

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

variable {p : ℕ} [Fact p.Prime]
section holds
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem dep_evaluation_formula (ω : ι → ℝ) (a : grid_index_type dep) :
    field_extension_degree p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * monomial_weight p v) := by
  rw [field_extension_degree, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

theorem one_in_dependent_set (ω : ι → ℝ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

theorem valuation_set_monotone_in_gamma {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : computable_with_exp_bound K dep}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans hγ

theorem product_in_valuation_set (ω : ι → ℝ) {σ : Type} (s : Finset σ) (f : σ → computable_with_exp_bound K dep) (e : σ → ℕ)
    (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (β v)) : ∏ v ∈ s,
        f v ^ e v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_dependent_set (p := p) (K := K) (dep := dep) ω
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem evaluation_preserves_valuation_global_witt_vector_filtration_2 {ι' : Type} {h_dep : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ)
    (z : witt_vector_family p ι (computable_with_exp_bound K h_dep))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω
        (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : computable_with_exp_bound K dep} {γ : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K W γ) : ev K dep z Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (valuation_set_monotone_in_gamma ?_ (product_in_valuation_set ω a.support _ a
    (fun v => W v.1.1 * monomial_weight p v) fun v _ => hz v.1.1 v.1.2 v.2))
  rw [← dep_evaluation_formula]
  exact mem_closed_sublevel_iff.1 hQ a ha

theorem evaluation_preserves_valuation_partial_witt_vector_filtration_2 {ι' : Type} {h_dep : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (S : Set ι)
    (z : witt_vector_family p ι (computable_with_exp_bound K h_dep))
    (hz : ∀ l ∈ S, ∀ j < dep l, (z l).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω
        (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : computable_with_exp_bound K dep} {γ : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K W γ)
    (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1 ∈ S) :
    ev K dep z Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (valuation_set_monotone_in_gamma ?_ (product_in_valuation_set ω a.support _ a
    (fun v => W v.1.1 * monomial_weight p v) fun v boolean_component_weight => hz v.1.1 (hS a ha v boolean_component_weight) v.1.2 v.2))
  rw [← dep_evaluation_formula]
  exact mem_closed_sublevel_iff.1 hQ a ha

theorem constant_weight_valuation_sum (ω : ι → ℝ) (W : ℝ) (a : grid_index_type dep) (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    field_extension_degree p ω a = W * field_extension_degree p 1 a := by
  rw [dep_evaluation_formula, dep_evaluation_formula, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v boolean_component_weight => by rw [h v boolean_component_weight, Pi.one_apply]; ring

theorem filter_bound_with_weight {ω : ι → ℝ} {γ : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_eq_submodule p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hQ a ha).le

end holds

section lattice_bounds_conjunction
variable (N q d t u : ℕ)

theorem counting_identity_product_expansion : scaled_product_param N q d t * cubic_expansion_param N q d t = d * ((squared_base_times_linear_param N q t + 1) * triple_product_param N q d t + cubic_expansion_param N q d t) := by
  unfold scaled_product_param triple_product_param; ring

theorem counting_function_at_least_one {d : ℕ} (hd : 1 ≤ d) : 1 ≤ scaled_product_param N q d t := by
  unfold scaled_product_param
  simpa using Nat.mul_le_mul hd (Nat.le_add_left 1 ((squared_base_times_linear_param N q t + 1) * N * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q)))

theorem counting_function_lower_bound_linear : 4 + 4 * d * N ≤ cubic_expansion_param N q d t := by
  have hs : 1 ≤ scaled_offset N q t + offset_bound_height_and_lattice_definitions N q := by unfold offset_bound_height_and_lattice_definitions; omega
  have hN : N ≤ N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold cubic_expansion_param quadratic_form_height_and_lattice_definitions
  nlinarith [Nat.zero_le ((4 * squared_base_times_linear_param N q t + 4) * (squared_base_times_linear_param N q t + 1) * (linear_in_derived_param N q t + 1))]

theorem combined_counting_upper_bound : cubic_expansion_param N q d t * (scaled_product_param N q d t + 1) + triple_product_param N q d t + 1 ≤ degree_bound_exponent_witt_vector_filtration_2 N q d t := by
  unfold degree_bound_exponent_witt_vector_filtration_2
  set S := cubic_expansion_param N q d t * (scaled_product_param N q d t + 1) + triple_product_param N q d t + count_times_N_times_f N q t + q_times_N N q t + 4
  calc cubic_expansion_param N q d t * (scaled_product_param N q d t + 1) + triple_product_param N q d t + 1 ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S

theorem weighted_counting_upper_bound : (squared_base_times_linear_param N q t + 1) * triple_product_param N q d t ≤ grand_bound_to_the_eight N q d t u := by
  have key : ∀ S : ℕ, squared_base_times_linear_param N q t + 1 ≤ S → triple_product_param N q d t ≤ S → (squared_base_times_linear_param N q t + 1) * triple_product_param N q d t ≤ S ^ 8 :=
    fun S h1 h2 => calc (squared_base_times_linear_param N q t + 1) * triple_product_param N q d t ≤ S * S := Nat.mul_le_mul h1 h2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold grand_bound_to_the_eight
  exact key _ (by omega) (by omega)

theorem grand_bound_counting_positive : 1 ≤ grand_bound_to_the_eight N q d t u := by
  unfold grand_bound_to_the_eight
  exact Nat.one_le_pow _ _ (by omega)

theorem division_counting_identity {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    weighted_sum_sequence N q d t u h' 0 / d = (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + quadratic_form_height_and_lattice_definitions N q d t + 1) * cubic_expansion_param N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [weighted_sum_sequence]
  field_simp
end lattice_bounds_conjunction

section h_section_14
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem submodule_product_monotone_witt_vector_filtration_2 {M M' M'' : Submodule K (computable_with_exp_bound K dep)} (h : M' ≤ M'') : M * M' ≤
    M * M'' :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul hm (h hn)

theorem valuation_product_additive_threshold {M : Submodule K (computable_with_exp_bound K dep)} {x y : ℝ} {F G : computable_with_exp_bound K dep}
    (hF : F ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 x)
    (hG : G ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 y) : G * F ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (x + y) := by
  refine Submodule.mul_induction_on hF (fun m hm r hr => ?_) (fun a b ha hb => ?_)
  · rw [show G * (m * r) = m * (r * G) by ring]
    exact Submodule.mul_mem_mul hm (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hr hG)
  · rw [mul_add]; exact add_mem ha hb

theorem submodule_valuation_monotone_in_exponent {M : Submodule K (computable_with_exp_bound K dep)} {x y : ℝ} (hxy : x ≤ y) {F : computable_with_exp_bound K dep}
    (hF : F ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 x) : F ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 y :=
  submodule_product_monotone_witt_vector_filtration_2 (fun _ h => valuation_set_monotone_in_gamma hxy h) hF

theorem diff_pow_mem_submodule_bound {M : Submodule K (computable_with_exp_bound K dep)} {x y F : computable_with_exp_bound K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c')
    (h : x - y ∈ M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine valuation_set_monotone_in_gamma ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx a) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hy (T - 1 - a)))
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) =
        T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith
end h_section_14

section objects
variable (p) (N q d t : ℕ)

abbrev witt_poly_ring_type_witt_vector_filtration_2 : Type := computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1

abbrev witt_poly_ring_type_alt_witt_vector_filtration_2 : Type := computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_type_height_and_lattice_definitions N q d × Fin d => squared_base_times_linear_param N q t + 1

def variable_index_embedding_witt_vector_filtration_2 (l : index_type_injections N q d × Fin d) : tree_node_tree_pullback_submodule fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1 :=
  ⟨(l, 0), Nat.succ_pos _⟩

def witt_vector_construction (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_vector_family p (Fin (N + 1)) (witt_poly_ring_type_witt_vector_filtration_2 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (witt_poly_ring_type_witt_vector_filtration_2 p N q d t))
    (teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.case_2 ρ, i)) fun k =>
      ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* witt_poly_ring_type_witt_vector_filtration_2 p N q d t) (a b) *
        teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.n ρ k b, i)

def witt_vector_construction_b (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_vector_family p (Fin (N + 1)) (witt_poly_ring_type_alt_witt_vector_filtration_2 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (witt_poly_ring_type_alt_witt_vector_filtration_2 p N q d t)) 0 fun k =>
    ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* witt_poly_ring_type_alt_witt_vector_filtration_2 p N q d t) (-a b) *
      teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((.inl (ρ, k, b) : variable_type_height_and_lattice_definitions N q d), i)

variable {R : Type} [CommRing R]

def iterated_evaluation_map (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d) (f : Fin q) (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin (N + 1) => squared_base_times_linear_param N q t + 1 :=
  ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) (witt_vector_indexed_construction p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t) N)
    (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
      (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t) N (inverse_matrix_witt_map p N q d σ B i f)) P)

def mapped_witt_vector (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : witt_vector_family p (Fin (N + 1)) (witt_poly_ring_type_witt_vector_filtration_2 p N q d t) :=
  witt_vector_family.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_type_height_and_lattice_definitions N q d × Fin d => squared_base_times_linear_param N q t + 1)
    (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))).toRingHom (witt_vector_construction_b p N q d t i ρ a)

def define_witt_vector_sum_expression (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1) :
    witt_poly_ring_type_witt_vector_filtration_2 p N q d t :=
  ∑ I ∈ (frobenius_composition p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (iterated_evaluation_map p N q d t σ B i (h_lift_growth_bound ρ) P)).support with field_extension_degree p 1 I < 1,
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_construction p N q d t i ρ a)
        (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I (iterated_evaluation_map p N q d t σ B i (h_lift_growth_bound ρ) P)) *
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (mapped_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ a) (monomial I 1)
end objects

section chain

theorem frobenius_map_commutes {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ)
    (y : WittVector p S) :
    WittVector.map f (teichmuller_geometric_partial_sum p n y) = teichmuller_geometric_partial_sum p n (WittVector.map f y) := by
  simp only [teichmuller_geometric_partial_sum, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem frobenius_power_truncation_congruence {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n)
    {y y' : WittVector p S}
    (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (teichmuller_geometric_partial_sum p k y) = WittVector.truncate n (teichmuller_geometric_partial_sum p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 h) 0 hn
  simp only [teichmuller_geometric_partial_sum, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]

theorem frobenius_times_self_truncate {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (teichmuller_geometric_partial_sum p n y * y) =
        WittVector.truncate n (WittVector.teichmuller p (y.coeff 0 ^ n)) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [mul_comm (teichmuller_geometric_partial_sum p n y) y, map_pow]
  exact teichmuller_power_coefficient_agreement_holds p S n y j hj

theorem ev_map_ghost_component_truncate {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    (z : witt_vector_family p ι S)
    (l : ι) : WittVector.truncate n (WittVector.map
        (ev K (fun _ : ι => n) z : computable_with_exp_bound K (fun _ : ι => n) →+* S)
      (teichm_ller_lift p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) :=
  truncate_map_ev_teichmuller (dep := fun _ : ι => n) (K := K) z l

theorem ev_map_coe_witt_vector {K ι S : Type} [Field K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : witt_vector_family p ι S)
    (c : WittVector p K) : WittVector.map (ev K dep z : computable_with_exp_bound K dep →+* S)
        (WittVector.map (C : K →+* computable_with_exp_bound K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (ev K dep z).commutes (c.coeff j)

theorem teichmuller_coeff_zero_is_variable {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 =
        X (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem evaluation_of_generator_formula {R : Type} [CommRing R] (N q d t : ℕ)
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (i ρ : Fin d)
    (k : Fin N) (b : Fin (N - 1)) :
    eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1) ((.inl (ρ, k, b) : variable_type_height_and_lattice_definitions N q d), i) =
      teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.n ρ k b, i) - teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.case_2 ρ, i) *
        ∑ j, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* witt_poly_ring_type_witt_vector_filtration_2 p N q d t) (σ i (B (h_lift_growth_bound ρ) k j)) *
          teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y b j, i) := by
  simp only [eval_witt_vector_polynomial_map, define_auxiliary_polynomial_witt_vector_filtration_2, constraint_polynomial_system_witt_vector_filtration_2, constant_one_embedding, eval₂_sub, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C,
      RingHom.comp_apply]

end chain

section h_section_19
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem teichmuller_ev_power_identity (hF : wittr_matrix_inversion_evaluation) (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (i ρ : Fin d)
    (det_bound_divisibility : (σ i (B (h_lift_growth_bound ρ)).det).coeff 0 ≠ 0) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1) (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (z : witt_vector_family p (Fin N) S) (x : S),
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) z P) :
    X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ, i)) ^ ((squared_base_times_linear_param N q t + 1) * W) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => squared_base_times_linear_param N q t + 1)
        (witt_vector_construction p N q d t i ρ a + mapped_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ a)
        (iterated_evaluation_map p N q d t σ B i (h_lift_growth_bound ρ) P) := by
  classical
  set z := witt_vector_construction p N q d t i ρ a + mapped_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i ρ a with hz
  set ε : WittVector p (witt_poly_ring_type_witt_vector_filtration_2 p N q d t) := teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.case_2 ρ, i) with hε
  set x := witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a with hx
  set homogeneous_approximation : Matrix (Fin N) (Fin N) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := (B (h_lift_growth_bound ρ)).map (σ i) with b_le_approximation
  have hdet' : homogeneous_approximation.det.coeff 0 ≠ 0 := by
    rw [b_le_approximation, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact det_bound_divisibility
  set w : witt_vector_family p (Fin N) (witt_poly_ring_type_witt_vector_filtration_2 p N q d t) := fun j => teichmuller_geometric_partial_sum p (squared_base_times_linear_param N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ, i)) := teichmuller_coeff_zero_is_variable (squared_base_times_linear_param N q t) _
  have h1 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => (squared_base_times_linear_param N q t + 1)) w P =
      X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ, i)) ^ ((squared_base_times_linear_param N q t + 1) * W) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P := by
    have e1 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => (squared_base_times_linear_param N q t + 1)) w =
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun j => WittVector.teichmuller p
            (X (variable_index_embedding_witt_vector_filtration_2 N q d t (index_type_injections.case_2 ρ, i)) ^ (squared_base_times_linear_param N q t + 1)) * x j) := by
      refine ev_witt_truncation_invariant fun j => ?_
      show WittVector.truncate (squared_base_times_linear_param N q t + 1) (teichmuller_geometric_partial_sum p (squared_base_times_linear_param N q t + 1) ε * ε * x j) =
          WittVector.truncate (squared_base_times_linear_param N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, frobenius_times_self_truncate, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t) N homogeneous_approximation hdet' (witt_poly_ring_type_witt_vector_filtration_2 p N q d t) w P
  have norm_nonneg_z : z 0 = ε := by
    simp [hz, witt_vector_construction, mapped_witt_vector, witt_vector_construction_b, witt_vector_family.map, hε]
  have null_space_span_bound_bounded_integral_element : ∀ k : Fin N, WittVector.truncate (squared_base_times_linear_param N q t + 1) (z k.succ) =
      WittVector.truncate (squared_base_times_linear_param N q t + 1)
      (∑ b, WittVector.map (C : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* witt_poly_ring_type_witt_vector_filtration_2 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* witt_poly_ring_type_witt_vector_filtration_2 p N q d t) (σ i (B (h_lift_growth_bound ρ) k j)) *
          teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y b j, i))) := by
    intro k
    have e2 : ∑ b, WittVector.map (C : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* witt_poly_ring_type_witt_vector_filtration_2 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* witt_poly_ring_type_witt_vector_filtration_2 p N q d t)
            (σ i (B (h_lift_growth_bound ρ) k j)) * teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y b j, i)) =
        ∑ b, WittVector.map (C : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* witt_poly_ring_type_witt_vector_filtration_2 p N q d t) (a b) * teichm_ller_lift p _
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.n ρ k b, i) +
        ∑ b, WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_poly_ring_type_witt_vector_filtration_2 p N q d t)) (-a b) *
          eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)
              ((.inl (ρ, k, b) : variable_type_height_and_lattice_definitions N q d), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [evaluation_of_generator_formula, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, witt_vector_construction, mapped_witt_vector, witt_vector_construction_b, witt_vector_family.map, Fin.cases_succ,
        map_add, map_sum,
      map_mul, AlgHom.toRingHom_eq_coe, ev_map_coe_witt_vector, ev_map_ghost_component_truncate]
  have h3 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => (squared_base_times_linear_param N q t + 1))
      (witt_vector_family.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => (squared_base_times_linear_param N q t + 1)) z :
          (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin (N + 1) => squared_base_times_linear_param N q t + 1) →+* witt_poly_ring_type_witt_vector_filtration_2 p N q d t)
      (witt_vector_indexed_construction p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t) N)) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun k => ∑ j, WittVector.map
          (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_poly_ring_type_witt_vector_filtration_2 p N q d t)) (homogeneous_approximation k j) * w j) := by
    refine ev_witt_truncation_invariant fun k => ?_
    show WittVector.truncate (squared_base_times_linear_param N q t + 1) (WittVector.map
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => (squared_base_times_linear_param N q t + 1)) z :
            (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin (N + 1) => squared_base_times_linear_param N q t + 1) →+* witt_poly_ring_type_witt_vector_filtration_2 p N q d t)
      (teichmuller_geometric_partial_sum p (squared_base_times_linear_param N q t + 1) (teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 0) * teichm_ller_lift p _
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) k.succ)) = _
    rw [map_mul, frobenius_map_commutes, map_mul, frobenius_power_truncation_congruence (Nat.succ_pos _)
        (ev_map_ghost_component_truncate (squared_base_times_linear_param N q t + 1) z 0),
      ev_map_ghost_component_truncate (squared_base_times_linear_param N q t + 1) z k.succ, norm_nonneg_z, null_space_span_bound_bounded_integral_element k, ← map_mul]
    refine congrArg (WittVector.truncate (squared_base_times_linear_param N q t + 1)) ?_
    simp only [hw, hx, witt_vector_linear_combination_witt_vector_filtration_2, b_le_approximation, Matrix.map_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [iterated_evaluation_map, ev_map_commute, h3, show inverse_matrix_witt_map p N q d σ B i (h_lift_growth_bound ρ) = homogeneous_approximation⁻¹ from rfl, h2, h1]
end h_section_19

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
