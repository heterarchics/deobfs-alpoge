import Proofs.witt_frobenius_factorization
import Proofs.witt_poly_transfer

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Weight

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def weight_of_element (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : grid_index_type dep) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) I

omit [Fact p.Prime] in
theorem norm_equals_weight_times_p_ratio {ι : Type} (I : grid_index_type fun _ : ι => n) :
    field_extension_degree p 1 I = (weight_of_element p I : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  simp only [field_extension_degree, weight_of_element, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [monomial_weight, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem weight_bound_by_norm {ι : Type} (hn : 0 < n) {I : grid_index_type fun _ : ι => n} {k : ℕ}
    (h : field_extension_degree p 1 I ≤ k) : weight_of_element p I ≤ p ^ (n - 1) * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_equals_weight_times_p_ratio, pow_succ, div_mul_eq_div_div_swap, div_self hp.ne',
    ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h.trans_eq (mul_comm _ _)

def bounded_weight_finset_witt_vector_filtered_ring (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) :
    Finset (grid_index_type dep) :=
  (sublevel_set_finite_graded_ideal_witt_constructions_3 (p := p) (dep := dep) b).toFinset

def strictly_bounded_weight_finset (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) :
    Finset (grid_index_type dep) :=
  (bounded_weight_finset_witt_vector_filtered_ring p dep t).filter fun I => field_extension_degree p 1 I < t

theorem mem_bounded_weight_iff {ι : Type} [Finite ι] {dep : ι → ℕ} {b : ℝ} {I : grid_index_type dep} :
    I ∈ bounded_weight_finset_witt_vector_filtered_ring p dep b ↔ field_extension_degree p 1 I ≤ b := by
  rw [bounded_weight_finset_witt_vector_filtered_ring, Set.Finite.mem_toFinset]
  rfl

theorem mem_strictly_bounded_weight_iff {ι : Type} [Finite ι] {dep : ι → ℕ} {t : ℝ} {I : grid_index_type dep} :
    I ∈ strictly_bounded_weight_finset p dep t ↔ field_extension_degree p 1 I < t := by
  rw [strictly_bounded_weight_finset, Finset.mem_filter, mem_bounded_weight_iff]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

end Weight

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem constant_polynomial_support {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  exact (ite_ne_right_iff.1 h).1.symm

theorem valuation_of_zero_valuation_filtration_graded_ring (ω : ι → ℝ) : field_extension_degree p ω (0 : grid_index_type dep) = 0 := by
  rw [field_extension_degree, map_zero]

theorem valuation_additive_valuation_filtration_graded_ring (ω : ι → ℝ) (a b : grid_index_type dep) : field_extension_degree p ω (a + b) = field_extension_degree p ω a + field_extension_degree p ω b := by
  rw [field_extension_degree, field_extension_degree, field_extension_degree, map_add]

theorem norm_of_single (v : tree_node_tree_pullback_submodule dep) : field_extension_degree p 1 (Finsupp.single v 1) = monomial_weight p v := by
  simp [field_extension_degree, Finsupp.weight_apply]

variable [Fact p.Prime]

theorem constant_in_valuation_filter {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun a ha => by rwa [constant_polynomial_support ha, valuation_of_zero_valuation_filtration_graded_ring]

theorem constant_in_nonpositive_set_neg {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : computable_with_exp_bound K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_superlevel_iff.2 fun a ha => by rwa [constant_polynomial_support ha, valuation_of_zero_valuation_filtration_graded_ring]

theorem one_in_filtered_module_at_zero {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  simpa using constant_in_valuation_filter (1 : K) hγ

theorem one_in_nonpositive_set_neg {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : computable_with_exp_bound K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  simpa using constant_in_nonpositive_set_neg (1 : K) hγ

theorem monomial_in_weighted_set_height_and_lattice_definitions [Nontrivial K] {γ : ℝ} (v : tree_node_tree_pullback_submodule dep) (h : monomial_weight p v ≤ γ) :
    (X v : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ :=
  mem_closed_sublevel_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, norm_of_single]

theorem ge_val_implies_mem_lower_level_set [Nontrivial K] {γ : ℝ} (v : tree_node_tree_pullback_submodule dep) (h : γ ≤ monomial_weight p v) :
    (X v : computable_with_exp_bound K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ :=
  mem_closed_superlevel_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, norm_of_single]

theorem ball_monotone_inclusion {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem filter_downward_closed {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_superlevel_iff.2 fun a ha => h.trans (mem_closed_superlevel_iff.1 hQ a ha)

end Degrees

section Filtration

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def graded_filter_by_scaled_valuation {ι : Type} (ω : ι → ℝ) (u : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (number_field_height_closure.witt_polynomial_ring K n ι) where
  F x := (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (x * u)).toAddSubgroup
  one := by
    change (1 : number_field_height_closure.witt_polynomial_ring K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact (mem_restrictSupport_iff K).2 fun a ha => by
      rw [constant_polynomial_support ha, Set.mem_ofPred_eq, valuation_of_zero_valuation_filtration_graded_ring]
  mul {x y A B} hA hB := by
    classical
    change A * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((x + y : ℤ) : ℝ) * u)
    refine (mem_restrictSupport_iff K).2 fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hc)
    rw [Set.mem_ofPred_eq, valuation_additive_valuation_filtration_graded_ring, Int.cast_add, add_mul]
    exact add_le_add ((mem_restrictSupport_iff K).1 hA ha) ((mem_restrictSupport_iff K).1 hB hb)

variable {p K n}

omit [Fact p.Prime] in
theorem graded_filter_membership_iff {ι : Type} {ω : ι → ℝ} {u : ℝ} {x : ℤ}
    {A : number_field_height_closure.witt_polynomial_ring K n ι} :
    A ∈ (graded_filter_by_scaled_valuation p K n ω u).F x ↔ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (x * u) := Iff.rfl

theorem graded_filter_monotone {ι : Type} (ω : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (graded_filter_by_scaled_valuation p K n ω u).F :=
  fun _ _ hxy _ hA => ball_monotone_inclusion (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hA

end Filtration

section System

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def witt_frobenius_like_map {ζ : Type} (k : ℕ) (R : number_field_height_closure.witt_polynomial_ring K n ζ) :
    number_field_height_closure.witt_polynomial_ring K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((teichm_ller_lift p (fun _ : Option ζ => n) K none).coeff 0 ^
      (n * (p ^ (n - 1) * k - weight_of_element p a)) *
    ev K _ (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K (some w) *
      witt_frobenius_factor n (teichm_ller_lift p (fun _ : Option ζ => n) K none)) (monomial a 1))

def evaluation_image_submodule {ι κ : Type} (w : ℝ) (r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n ι)) :
    Submodule K (number_field_height_closure.witt_polynomial_ring K n ι) :=
  (weight_eq_submodule p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def witt_vector_of_denominator : WittVector p (number_field_height_closure.witt_polynomial_ring K n (α ⊕ β)) :=
  number_field_height_closure.witt_eval_hom_number_field_height_closure p K (fun a => teichm_ller_lift p _ K (.inl a)) den

def num_den_witt_vector : witt_vector_family p (α ⊕ β) (number_field_height_closure.witt_polynomial_ring K n (α ⊕ β)) :=
  Sum.elim 0 fun l =>
    number_field_height_closure.witt_poly_element p K n den num l * -witt_frobenius_factor n (witt_vector_of_denominator p K n den)

def frobenius_sum_linear_map [Finite α] [Finite β] (t : ℕ) :
    number_field_height_closure.witt_polynomial_ring K n (α ⊕ β) →ₗ[K] number_field_height_closure.witt_polynomial_ring K n (α ⊕ β) :=
  ∑ I ∈ strictly_bounded_weight_finset p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((witt_vector_of_denominator p K n den).coeff 0 ^
        (n * (p ^ (n - 1) * t - weight_of_element p I)) *
      ev K _ (num_den_witt_vector p K n den num) (monomial I 1)) ∘ₗ D p K I

omit [CharP K p] in
theorem frobenius_sum_expansion [Finite α] [Finite β] (t : ℕ)
    (A : number_field_height_closure.witt_polynomial_ring K n (α ⊕ β)) :
    frobenius_sum_linear_map p K n den num t A =
      ∑ I ∈ strictly_bounded_weight_finset p (fun _ : α ⊕ β => n) t, D p K I A *
        ((witt_vector_of_denominator p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - weight_of_element p I)) *
          ev K _ (num_den_witt_vector p K n den num) (monomial I 1)) := by
  simp [frobenius_sum_linear_map, LinearMap.sum_apply, mul_assoc]

def derivative_span_submodule_witt_vector_filtered_ring {ι : Type} (T : number_field_height_closure.witt_polynomial_ring K n ι →ₗ[K] number_field_height_closure.witt_polynomial_ring K n ι)
    (θ a : ℕ) (P : number_field_height_closure.witt_polynomial_ring K n ι) :
    Submodule K (number_field_height_closure.witt_polynomial_ring K n ι) :=
  Submodule.span K
    {x | ∃ I : grid_index_type fun _ : ι => n, field_extension_degree p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

end System

def linear_step_formula (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def bound_n_times_a_plus_theta_times_k_plus_one (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def bound_k_plus_two_times_expansion (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def bound_n_plus_one_times_theta (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def bound_k_plus_two_times_expansion_two (n k θ a : ℕ) : ℕ :=
  (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def aux_arithmetic_expr (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def homogeneous_polynomial_extraction (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : computable_with_exp_bound K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ weight_eq_submodule p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        map_stab p dep K h ∈ ideal_from_degree_bound p (2 * S) Q

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
