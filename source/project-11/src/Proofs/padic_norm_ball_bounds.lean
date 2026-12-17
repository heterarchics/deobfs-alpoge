import Proofs.witt_teichmuller_vanishing
import Proofs.witt_filtered_ring

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section product_ideal_of_degree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem norm_mul_le_norm_add {ι κ : Type} (r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n ι)) (w w' :
    ℝ) :
    evaluation_image_submodule p K n w r * evaluation_image_submodule p K n w' r ≤ evaluation_image_submodule p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mul_mem_valuation_set_graded_ideal_witt_constructions_4 hX hY, (ev K _ r).map_mul X Y⟩

private theorem one_in_zero_norm_ball {ι κ : Type} (r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n ι)) :
    (1 : number_field_height_closure.witt_polynomial_ring K n ι) ∈ evaluation_image_submodule p K n 0 r := by
  refine Submodule.mem_map.2 ⟨1, mem_valuation_set_iff_val_eq.2 fun a ha => ?_, (ev K _ r).map_one⟩
  rw [support_one, Finset.mem_singleton] at ha
  rw [ha, valuation_of_zero_valuation_filtration_graded_ring]

private theorem mul_in_scaled_norm_ball {ι κ : Type} (r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n
    ι)) (a : ℝ)
    {w w' : ℝ} {x y : number_field_height_closure.witt_polynomial_ring K n ι} (hx : x ∈ evaluation_image_submodule p K n w r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1
        (a * w))
    (hy : y ∈ evaluation_image_submodule p K n w' r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * w')) :
    x * y ∈ evaluation_image_submodule p K n (w + w') r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (norm_mul_le_norm_add r w w')
    (Submodule.mul_le.2 fun _ hx _ hy => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hx hy) h

private theorem ev_monomial_in_norm_ball_witt_vector_filtered_ring {ι κ σ : Type} (r : witt_vector_family p κ
    (number_field_height_closure.witt_polynomial_ring K n ι))
    (z : witt_vector_family p σ (number_field_height_closure.witt_polynomial_ring K n ι)) (a : ℝ)
    (hz : ∀ v : tree_node_tree_pullback_submodule fun _ : σ => n,
      (z v.1.1).coeff v.1.2 ∈ evaluation_image_submodule p K n (monomial_weight p v) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * monomial_weight p v))
    (I : grid_index_type fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ evaluation_image_submodule p K n (field_extension_degree p 1 I) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * field_extension_degree p 1 I) := by
  classical
  have h1 : (1 : number_field_height_closure.witt_polynomial_ring K n ι) ∈ evaluation_image_submodule p K n 0 r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * 0) := by
    rw [← mul_one (1 : number_field_height_closure.witt_polynomial_ring K n ι), mul_zero]
    exact Submodule.mul_mem_mul (one_in_zero_norm_ball r) (one_in_filtered_module_at_zero le_rfl)
  have house_pow_le_pow_house (v : tree_node_tree_pullback_submodule fun _ : σ => n) (k : ℕ) : (z v.1.1).coeff v.1.2 ^ k ∈
      evaluation_image_submodule p K n (k * monomial_weight p v) r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * (k * monomial_weight p v)) := by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_one_mul]
      exact mul_in_scaled_norm_ball r a ih (hz v)
  have key (s : Finset (tree_node_tree_pullback_submodule fun _ : σ => n)) : (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      evaluation_image_submodule p K n (∑ v ∈ s, (I v : ℝ) * monomial_weight p v) r *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * monomial_weight p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert v s boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
      exact mul_in_scaled_norm_ball r a (house_pow_le_pow_house v (I v)) ih
  have e : field_extension_degree p 1 I = ∑ v ∈ I.support, (I v : ℝ) * monomial_weight p v := by
    simp [field_extension_degree, Finsupp.weight_apply, Finsupp.sum]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

private theorem power_in_small_ball {ι κ : Type} {a : ℝ} {Q : number_field_height_closure.witt_polynomial_ring K n ι}
    (hn : 0 < n)
    {I : grid_index_type fun _ : κ => n} {x : ℕ} (hI : field_extension_degree p 1 I ≤ x)
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    Q ^ (n * (p ^ (n - 1) * x - weight_of_element p I)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (n * a * (x - field_extension_degree p 1 I)) := by
  have hL := weight_bound_by_norm hn hI
  have hp : (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine ball_monotone_inclusion (le_of_eq ?_) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hQ _)
  push_cast [hL, norm_equals_weight_times_p_ratio, zero_add, pow_one]
  linear_combination (n * a * x : ℝ) * hp

end product_ideal_of_degree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

theorem denominator_clearing_bound_witt_vector_filtered_ring {c t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c)
    (scaled_eval_bound_2 : number_field_height_closure.witt_poly_invertibility_element p K n (β := β) den ≠ 0) {b : ℕ} {A : number_field_height_closure.witt_polynomial_ring K n
        (α ⊕ β)} (product_valuation_bound_relation_valuation_construction : t ≤ b)
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b) (hV : number_field_height_closure.witt_divisibility_property p K n den num A) :
    number_field_height_closure.witt_poly_invertibility_element p K n (β := β) den ^ (n * (b - t)) * frobenius_sum_linear_map p K n den num
        t A ∈
      number_field_height_closure.witt_submodule_construction p K n t b (number_field_height_closure.witt_poly_element p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + n *
          c * b : ℕ) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hd₀ : (witt_vector_of_denominator p K n (β := β) den).coeff 0 ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    simpa only [one_mul] using denominator_coeff_bound (τ := 1) (t₀ := 1) den hden
      zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) hn
  set f : grid_index_type (fun _ : α ⊕ β => n) → number_field_height_closure.witt_polynomial_ring K n (α ⊕ β) := fun I => D p K I A *
    ((witt_vector_of_denominator p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - weight_of_element p I)) *
      ev K _ (num_den_witt_vector p K n den num) (monomial I 1)) with hf
  have ideal_restriction_norm_bound : number_field_height_closure.witt_poly_invertibility_element p K n (β := β) den ^ (n * (b - t)) * frobenius_sum_linear_map p K
      n den num t A =
      ∑ I ∈ strictly_bounded_weight_finset p (fun _ : α ⊕ β => n) t, f I := by
    rw [frobenius_sum_expansion, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := weight_bound_by_norm hn (mem_strictly_bounded_weight_iff.1 hI).le
    have h_good_structure_bound := hL.trans (Nat.mul_le_mul_left (p ^ (n - 1)) product_valuation_bound_relation_valuation_construction)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - weight_of_element p I) =
        n * (p ^ (n - 1) * b - weight_of_element p I) := by
      zify [product_valuation_bound_relation_valuation_construction, hL, h_good_structure_bound]
      ring
    simp only [hf, number_field_height_closure.witt_poly_invertibility_element, witt_vector_of_denominator]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (bounded_weight_finset_witt_vector_filtered_ring p (fun _ : α ⊕ β => n) b)
    (fun I => field_extension_degree p 1 I < t) f
  have weight_filter_eq : (bounded_weight_finset_witt_vector_filtered_ring p (fun _ : α ⊕ β => n) b).filter (fun I => field_extension_degree p 1 I < t) =
      strictly_bounded_weight_finset p _ t := by
    ext I
    rw [Finset.mem_filter, mem_bounded_weight_iff, mem_strictly_bounded_weight_iff]
    exact ⟨And.right, fun h => ⟨h.le.trans (by exact_mod_cast product_valuation_bound_relation_valuation_construction), h⟩⟩
  rw [weight_filter_eq, vanishing_sum_general den num hn scaled_eval_bound_2 hA hV] at hsplit
  rw [ideal_restriction_norm_bound, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter, mem_bounded_weight_iff, not_lt] at hI
  obtain ⟨pairing_le_b, h_index_2⟩ := hI
  have hm := ev_monomial_in_norm_ball_witt_vector_filtered_ring (number_field_height_closure.witt_poly_element p K n den num)
      (num_den_witt_vector p K n den num)
    (((n : ℝ) - 1) * c) (fun v => by
      rcases h : v.1.1 with a | l
      · simp [num_den_witt_vector]
      · simpa [monomial_weight, h, mul_assoc] using
          coeff_rational_function_ideal_bound den num hden hnum l v.2) I
  have h_eval_le_perturbed : evaluation_image_submodule p K n (field_extension_degree p 1 I) (number_field_height_closure.witt_poly_element p K n den num) ≤
      number_field_height_closure.witt_submodule_construction p K n t b (number_field_height_closure.witt_poly_element p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨mem_closed_superlevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hQ a ha).symm ▸ h_index_2,
      mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hQ a ha).symm ▸ pairing_le_b⟩
  have hy := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hA) (power_in_small_ball hn pairing_le_b hd₀)
  have hx := Submodule.mul_mem_mul (mul_le_mul' h_eval_le_perturbed le_rfl hm) hy
  rw [mul_assoc] at hx
  have hd := finsupp_nonneg_degree_nonneg (p := p) (fun _ => zero_le_one) I
  have hle : ((n : ℝ) - 1) * c * field_extension_degree p 1 I + ((b : ℝ) - field_extension_degree p 1 I + n * c * (b - field_extension_degree p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hd]
  have hfI : f I = ev K _ (num_den_witt_vector p K n den num) (monomial I 1) * (D p K I A *
      (witt_vector_of_denominator p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - weight_of_element p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy => ball_monotone_inclusion hle (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hx hy)) hx

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
