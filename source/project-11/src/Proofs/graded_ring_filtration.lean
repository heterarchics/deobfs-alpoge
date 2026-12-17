import Proofs.bounded_weight_finset
import Proofs.witt_vector_evaluation_3
import Proofs.graded_ideal_witt_constructions
import Auxiliary.witt_teichmuller_twist
import Proofs.witt_vector_variables

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section section_name_7
variable {S σ : Type} [CommRing S]

theorem filtration_pow_mem (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem product_preserves_grading (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact Φ.mul (filtration_pow_mem Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem frobenius_product {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ)
    {γ : ℤ} (h : ∀ v ∈ s, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (z v)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (valuation_weight_filtration.coeff_in_filter_scaled.one_2 : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (1 : WittVector p S))
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).approx_eq_gamma (by push_cast; ring)

end section_name_7

section trivial_index_instantiation
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def coeff_filter_add_subgroup (M : ℝ → Submodule K A) : AddSubgroup (computable_with_exp_bound A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (field_extension_degree p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem coeff_filter_mem_iff {M : ℝ → Submodule K A} {P : computable_with_exp_bound A dep} :
    P ∈ coeff_filter_add_subgroup p M ↔ ∀ J, P.coeff J ∈ M (field_extension_degree p 1 J) := Iff.rfl

variable (p dep)

def filtration_from_ball (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound A dep) where
  F γ := coeff_filter_add_subgroup p (M γ)
  one := coeff_filter_mem_iff.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, valuation_of_zero_valuation_filtration_graded_ring]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := coeff_filter_mem_iff.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have left_kernel_of_one_minus_eps : field_extension_degree p 1 x.1 + field_extension_degree p 1 x.2 = field_extension_degree p 1 J := by
      rw [← valuation_additive_valuation_filtration_graded_ring, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (coeff_filter_mem_iff.1 ha x.1) (coeff_filter_mem_iff.1 hb x.2))
    rwa [left_kernel_of_one_minus_eps] at this

end trivial_index_instantiation

section filtration_yields_object
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def p_pow_ratio : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem p_pow_ratio_nonneg : 0 ≤ p_pow_ratio p n := by
  unfold p_pow_ratio; positivity

theorem valuation_eq_scaled_ratio (v : tree_node_tree_pullback_submodule fun _ : ι => n) : monomial_weight p v = (p : ℝ) ^ v.1.2 * p_pow_ratio p n := by
  simp only [monomial_weight, p_pow_ratio]; ring

variable (p K n ι) in
def filtration_submodule_witt_vector_filtered_ring (γ : ℤ) (s : ℝ) : Submodule K (number_field_height_closure.witt_polynomial_ring K n ι) := if (γ : ℝ) * p_pow_ratio p n
    ≤ s then ⊤ else ⊥

theorem filtration_submodule_top_mem {γ : ℤ} {s : ℝ} {x : number_field_height_closure.witt_polynomial_ring K n ι} (h : (γ : ℝ) * p_pow_ratio
    p n ≤ s) :
    x ∈ filtration_submodule_witt_vector_filtered_ring p K n ι γ s := by
  simp [filtration_submodule_witt_vector_filtered_ring, h]

theorem filtration_submodule_bot_eq_zero {γ : ℤ} {s : ℝ} {x : number_field_height_closure.witt_polynomial_ring K n ι} (hx : x ∈ filtration_submodule_witt_vector_filtered_ring
    p K n ι γ s)
    (h : ¬ (γ : ℝ) * p_pow_ratio p n ≤ s) : x = 0 := by
  simpa [filtration_submodule_witt_vector_filtered_ring, h] using hx

variable (p K n ι) in
def filtration_from_threshold : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : ι => n) :=
  filtration_from_ball p _ (filtration_submodule_witt_vector_filtered_ring p K n ι) (filtration_submodule_top_mem (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * p_pow_ratio p n ≤ s
    · by_cases h2 : (δ : ℝ) * p_pow_ratio p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * p_pow_ratio p n ≤ s + t := by linarith
        simp [filtration_submodule_witt_vector_filtered_ring, h1, h2, h3]
      · simp [filtration_submodule_witt_vector_filtered_ring, h2]
    · simp [filtration_submodule_witt_vector_filtered_ring, h1]

theorem filtration_threshold_coeff_char {γ : ℤ} {P : computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : ι => n} :
    P ∈ (filtration_from_threshold p K n ι).F γ ↔ ∀ J, P.coeff J ∈ filtration_submodule_witt_vector_filtered_ring p K n ι γ (field_extension_degree p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def filtration_from_shifted_ideals : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : ι => n) :=
  filtration_from_ball p _ (fun γ s => weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (γ * p_pow_ratio p n - s)) (one_in_filtered_module_at_zero (by simp))
    fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * p_pow_ratio p n - (s + t) =
          (γ * p_pow_ratio p n - s) + (δ * p_pow_ratio p n - t) := by
        push_cast; ring
      change x * y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * p_pow_ratio p n - (s + t))
      rw [e]; exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 hx hy

theorem filtration_shifted_coeff_char {γ : ℤ} {P : computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : ι => n} :
    P ∈ (filtration_from_shifted_ideals p K n ι).F γ ↔
      ∀ J, P.coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (γ * p_pow_ratio p n - field_extension_degree p 1 J) := Iff.rfl

theorem filtration_shifted_monotone : Monotone (filtration_from_shifted_ideals p K n ι).F := by
  intro γ δ h P hP
  refine filtration_shifted_coeff_char.2 fun J => ball_monotone_inclusion ?_ (filtration_shifted_coeff_char.1 hP J)
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  nlinarith [p_pow_ratio_nonneg (p := p) (n := n)]

variable (K) in
def mixed_filtration_submodule_witt_vector_filtered_ring (r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n ι)) (lo hi e : ℝ) : Submodule K
    (number_field_height_closure.witt_polynomial_ring K n ι) :=
  (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 lo ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e

variable {r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n ι)}

private theorem ideal_mul_le_add {dep : ι → ℕ} {a b : ℝ} :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 a * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hx hy

theorem mixed_filtration_mul_le_witt_vector_filtered_ring {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : mixed_filtration_submodule_witt_vector_filtered_ring K r lo₁ hi₁ e₁ * mixed_filtration_submodule_witt_vector_filtered_ring K r lo₂ hi₂ e₂ ≤ mixed_filtration_submodule_witt_vector_filtered_ring K r lo hi e := by
  subst hl hh he
  have hw : (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 lo₁ ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 hi₁).map
        (ev K (fun _ : κ => n) r).toLinearMap *
      (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 lo₂ ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 hi₂).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.map_mono <|
      Submodule.mul_le.2 fun a ha b hb => ⟨mul_mem_valuation_set_graded_ideal_witt_constructions_3 ha.1 hb.1, mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha.2 hb.2⟩
  unfold mixed_filtration_submodule_witt_vector_filtered_ring
  rw [mul_mul_mul_comm]
  exact mul_le_mul' hw ideal_mul_le_add

theorem ghost_component_monotone {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    mixed_filtration_submodule_witt_vector_filtered_ring K r lo hi e ≤ mixed_filtration_submodule_witt_vector_filtered_ring K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (filter_downward_closed hl) (ball_monotone_inclusion hh)) hx) (ball_monotone_inclusion he hy)

theorem mixed_filtration_mul_ideal {lo hi e e' : ℝ} {x y : number_field_height_closure.witt_polynomial_ring K n ι} (hx : x ∈ mixed_filtration_submodule_witt_vector_filtered_ring K r
    lo hi e)
    (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e') : x * y ∈ mixed_filtration_submodule_witt_vector_filtered_ring K r lo hi (e + e') := by
  have h : mixed_filtration_submodule_witt_vector_filtered_ring K r lo hi e * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e' ≤ mixed_filtration_submodule_witt_vector_filtered_ring K r lo hi (e + e') := by
    unfold mixed_filtration_submodule_witt_vector_filtered_ring
    rw [mul_assoc]
    exact mul_le_mul' le_rfl ideal_mul_le_add
  exact h (Submodule.mul_mem_mul hx hy)

theorem ideal_in_mixed_filtration {lo hi e : ℝ} {x : number_field_height_closure.witt_polynomial_ring K n ι} (hl : lo ≤ 0) (hh : 0 ≤
    hi)
    (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e) : x ∈ mixed_filtration_submodule_witt_vector_filtered_ring K r lo hi e := by
  rw [← one_mul x]
  exact Submodule.mul_mem_mul ⟨1, ⟨one_in_nonpositive_set_neg hl, one_in_filtered_module_at_zero hh⟩, by simp⟩ hx

variable (K r) in
def height_constrained_poly_filter (c : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : ι => n) :=
  filtration_from_ball p _
    (fun γ s => mixed_filtration_submodule_witt_vector_filtered_ring K r (γ * p_pow_ratio p n - s) (γ * p_pow_ratio p n) (c * (γ * p_pow_ratio p n) - s))
    (ideal_in_mixed_filtration (by simp) (by simp) (one_in_filtered_module_at_zero (by simp))) fun γ δ s t =>
      mixed_filtration_mul_le_witt_vector_filtered_ring (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem mem_height_constrained_filter_iff {c : ℝ} {γ : ℤ} {P : computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : ι => n} :
    P ∈ (height_constrained_poly_filter K r c).F γ ↔ ∀ J, P.coeff J ∈
      mixed_filtration_submodule_witt_vector_filtered_ring K r (γ * p_pow_ratio p n - field_extension_degree p 1 J) (γ * p_pow_ratio p n)
        (c * (γ * p_pow_ratio p n) - field_extension_degree p 1 J) := Iff.rfl

theorem height_constrained_filter_transfer {c : ℝ} {γ δ : ℤ} {P : computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : ι => n}
    (hI : P ∈ (filtration_from_threshold p K n ι).F γ) (hT : P ∈ (filtration_from_shifted_ideals p K n ι).F δ) (hδ : (δ : ℝ) = c * γ)
    (hγ : 0 ≤ γ) : P ∈ (height_constrained_poly_filter K r c).F γ := by
  refine mem_height_constrained_filter_iff.2 fun J => ?_
  by_cases h : (γ : ℝ) * p_pow_ratio p n ≤ field_extension_degree p 1 J
  · refine ideal_in_mixed_filtration (by linarith) (mul_nonneg (by exact_mod_cast hγ) p_pow_ratio_nonneg) ?_
    have := filtration_shifted_coeff_char.1 hT J
    rwa [hδ, mul_assoc] at this
  · rw [filtration_submodule_bot_eq_zero (filtration_threshold_coeff_char.1 hI J) h]
    exact zero_mem _

end filtration_yields_object

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
