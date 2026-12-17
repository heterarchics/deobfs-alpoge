module
public import Proofs.witt_vector_polynomials_3
public import Proofs.witt_vector_evaluation_2
public import Proofs.weighted_degree_components
public import Auxiliary.witt_teichmuller_twist
public import Proofs.witt_polynomial_variable

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.principal_element_conditions.valuation_filtration_graded_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.rational_point_def

section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem mv_polynomial_constant_support {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h

theorem valuation_of_zero_valuation_filtration_graded_ring (ω : ι → ℝ) : degree_2 p ω (0 : spanning_communicator_condition dep) = 0 := by
  rw [degree_2, map_zero]

theorem valuation_additive_valuation_filtration_graded_ring (ω : ι → ℝ) (a b : spanning_communicator_condition dep) : degree_2 p ω (a + b) = degree_2 p ω a + degree_2 p ω b := by
  rw [degree_2, degree_2, degree_2, map_add]

theorem valuation_of_single_valuation_filtration_graded_ring (v : tree_node_tree_pullback_submodule dep) : degree_2 p 1 (Finsupp.single v 1) = dvd_map p v := by
  rw [degree_2, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

variable [Fact p.Prime]

theorem constant_norm_zero {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun a ha => by rw [mv_polynomial_constant_support ha, valuation_of_zero_valuation_filtration_graded_ring]; exact hγ

theorem constant_in_nonpos_valuation_set {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_superlevel_iff.2 fun a ha => by rw [mv_polynomial_constant_support ha, valuation_of_zero_valuation_filtration_graded_ring]; exact hγ

theorem one_in_filtered_module_at_zero {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  rw [← C_1]; exact constant_norm_zero 1 hγ

theorem one_in_nonpos_valuation_set {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  rw [← C_1]; exact constant_in_nonpos_valuation_set 1 hγ

theorem variable_in_valuation_set [Nontrivial K] {γ : ℝ} (v : tree_node_tree_pullback_submodule dep) (h : dvd_map p v ≤ γ) : (X v : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ :=
  mem_closed_sublevel_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, valuation_of_single_valuation_filtration_graded_ring]; exact h

theorem variable_in_nonpos_valuation_set [Nontrivial K] {γ : ℝ} (v : tree_node_tree_pullback_submodule dep) (h : γ ≤ dvd_map p v) : (X v : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ :=
  mem_closed_superlevel_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, valuation_of_single_valuation_filtration_graded_ring]; exact h

theorem valuation_set_monotone_valuation_set_filtration_properties {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem filter_downward_closed {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_superlevel_iff.2 fun a ha => h.trans (mem_closed_superlevel_iff.1 hQ a ha)

end degrees

section section_name_13
variable {S σ : Type} [CommRing S]

theorem filtered_ring_pow_closed_valuation_filtration_graded_ring (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem filtered_ring_prod_closed (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact Φ.mul (filtered_ring_pow_closed_valuation_filtration_graded_ring Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem witt_vector_product_bound {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (z v)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (valuation_weight_filtration.coeff_in_filter_scaled.one_2 : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (1 : WittVector p S))
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).of_equality (by push_cast; ring)

end section_name_13

section trivial_index_instantiation
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def coeff_filter_add_subgroup (M : ℝ → Submodule K A) : AddSubgroup (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (degree_2 p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem coeff_filter_mem_iff {M : ℝ → Submodule K A} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} :
    P ∈ coeff_filter_add_subgroup p M ↔ ∀ J, P.coeff J ∈ M (degree_2 p 1 J) := Iff.rfl

variable (p dep)

def filter_ideal_mv_poly (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) where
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
    have left_kernel_of_one_minus_eps : degree_2 p 1 x.1 + degree_2 p 1 x.2 = degree_2 p 1 J := by
      rw [← valuation_additive_valuation_filtration_graded_ring, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (coeff_filter_mem_iff.1 ha x.1) (coeff_filter_mem_iff.1 hb x.2))
    rwa [left_kernel_of_one_minus_eps] at this

end trivial_index_instantiation

section dense_module_construction
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def p_pow_ratio : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem p_pow_ratio_nonneg : 0 ≤ p_pow_ratio p n := by
  unfold p_pow_ratio; positivity

theorem weight_pn_formula (v : tree_node_tree_pullback_submodule fun _ : ι => n) : dvd_map p v = (p : ℝ) ^ v.1.2 * p_pow_ratio p n := by
  simp only [dvd_map, p_pow_ratio]; ring

variable (p K n ι) in
def threshold_submodule (γ : ℤ) (s : ℝ) : Submodule K (local_chart_data_theta_series_lie_algebra K n ι) := if (γ : ℝ) * p_pow_ratio p n ≤ s then ⊤ else ⊥

theorem threshold_submodule_top_mem {γ : ℤ} {s : ℝ} {x : local_chart_data_theta_series_lie_algebra K n ι} (h : (γ : ℝ) * p_pow_ratio p n ≤ s) :
    x ∈ threshold_submodule p K n ι γ s := by
  simp [threshold_submodule, h]

theorem threshold_submodule_bot_eq_zero {γ : ℤ} {s : ℝ} {x : local_chart_data_theta_series_lie_algebra K n ι} (hx : x ∈ threshold_submodule p K n ι γ s)
    (h : ¬ (γ : ℝ) * p_pow_ratio p n ≤ s) : x = 0 := by
  simpa [threshold_submodule, h] using hx

variable (p K n ι) in
def graded_ring_threshold : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n) :=
  filter_ideal_mv_poly p _ (threshold_submodule p K n ι) (threshold_submodule_top_mem (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * p_pow_ratio p n ≤ s
    · by_cases h2 : (δ : ℝ) * p_pow_ratio p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * p_pow_ratio p n ≤ s + t := by linarith
        simp [threshold_submodule, h1, h2, h3]
      · simp [threshold_submodule, h2]
    · simp [threshold_submodule, h1]

theorem graded_ring_threshold_mem_iff {γ : ℤ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n} :
    P ∈ (graded_ring_threshold p K n ι).F γ ↔ ∀ J, P.coeff J ∈ threshold_submodule p K n ι γ (degree_2 p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def graded_ring_filtration_shifted : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n) :=
  filter_ideal_mv_poly p _ (fun γ s => weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (γ * p_pow_ratio p n - s)) (one_in_filtered_module_at_zero (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * p_pow_ratio p n - (s + t) = (γ * p_pow_ratio p n - s) + (δ * p_pow_ratio p n - t) := by
        push_cast; ring
      show x * y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * p_pow_ratio p n - (s + t))
      rw [e]; exact mem_set_mul_add_grade hx hy

theorem graded_ring_shifted_mem_iff {γ : ℤ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n} :
    P ∈ (graded_ring_filtration_shifted p K n ι).F γ ↔ ∀ J, P.coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (γ * p_pow_ratio p n - degree_2 p 1 J) := Iff.rfl

theorem shifted_graded_ring_monotone : Monotone (graded_ring_filtration_shifted p K n ι).F := fun γ δ h _ hP => graded_ring_shifted_mem_iff.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine valuation_set_monotone_valuation_set_filtration_properties ?_ (graded_ring_shifted_mem_iff.1 hP J)
  nlinarith [p_pow_ratio_nonneg (p := p) (n := n)]

variable (K) in
def evaluation_filtration_submodule (r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) (lo hi e : ℝ) : Submodule K (local_chart_data_theta_series_lie_algebra K n ι) :=
  (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 lo ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 hi).map (ev K (fun _ : κ => n) r).toLinearMap *
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e

variable {r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)}

theorem ghost_component_mul_le {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : evaluation_filtration_submodule K r lo₁ hi₁ e₁ * evaluation_filtration_submodule K r lo₂ hi₂ e₂ ≤ evaluation_filtration_submodule K r lo hi e := by
  subst hl hh he
  unfold evaluation_filtration_submodule
  rw [mul_mul_mul_comm]
  have h1 : (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 lo₁ ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 hi₁).map (ev K (fun _ : κ => n) r).toLinearMap *
      (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 lo₂ ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 hi₂).map (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨mem_set3_mul_add_grade (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, mem_set_mul_add_grade (Submodule.mem_inf.1 hQ).2 (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e₁ * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e₂ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => mem_set_mul_add_grade ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)

theorem ghost_component_monotone {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    evaluation_filtration_submodule K r lo hi e ≤ evaluation_filtration_submodule K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (filter_downward_closed hl) (valuation_set_monotone_valuation_set_filtration_properties hh)) hx) (valuation_set_monotone_valuation_set_filtration_properties he hy)

theorem ghost_component_mul_element {lo hi e e' : ℝ} {x y : local_chart_data_theta_series_lie_algebra K n ι} (hx : x ∈ evaluation_filtration_submodule K r lo hi e)
    (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e') : x * y ∈ evaluation_filtration_submodule K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold evaluation_filtration_submodule at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => mem_set_mul_add_grade ha hb :
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (e + e')) hw)) h

theorem ghost_component_contains_truncated {lo hi e : ℝ} {x : local_chart_data_theta_series_lie_algebra K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 e) : x ∈ evaluation_filtration_submodule K r lo hi e := by
  have h1 : (1 : local_chart_data_theta_series_lie_algebra K n ι) ∈ (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 lo ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨one_in_nonpos_valuation_set hl, one_in_filtered_module_at_zero hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h

variable (K r) in
def ghost_component_filtration (c : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n) :=
  filter_ideal_mv_poly p _ (fun γ s => evaluation_filtration_submodule K r (γ * p_pow_ratio p n - s) (γ * p_pow_ratio p n) (c * (γ * p_pow_ratio p n) - s))
    (ghost_component_contains_truncated (by simp) (by simp) (one_in_filtered_module_at_zero (by simp))) fun γ δ s t =>
      ghost_component_mul_le (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem ghost_component_filtration_coeff_iff {c : ℝ} {γ : ℤ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n} :
    P ∈ (ghost_component_filtration K r c).F γ ↔ ∀ J, P.coeff J ∈
      evaluation_filtration_submodule K r (γ * p_pow_ratio p n - degree_2 p 1 J) (γ * p_pow_ratio p n) (c * (γ * p_pow_ratio p n) - degree_2 p 1 J) := Iff.rfl

theorem filtration_intersection_in_ghost_filtration {c : ℝ} {γ δ : ℤ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n} (hI : P ∈ (graded_ring_threshold p K n ι).F γ)
    (hT : P ∈ (graded_ring_filtration_shifted p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (ghost_component_filtration K r c).F γ :=
  ghost_component_filtration_coeff_iff.2 fun J => by
    by_cases h : (γ : ℝ) * p_pow_ratio p n ≤ degree_2 p 1 J
    · refine ghost_component_contains_truncated (by linarith) (mul_nonneg (by exact_mod_cast hγ) p_pow_ratio_nonneg) ?_
      have := graded_ring_shifted_mem_iff.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [threshold_submodule_bot_eq_zero (graded_ring_threshold_mem_iff.1 hI J) h]; exact zero_mem _

end dense_module_construction

section teichmuller_lift_valuation_subring_residue_3
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

theorem witt_eval_map_commute {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (witt_eval_hom_witt_vector_polynomial_idioms p K x P) = witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (witt_eval_hom_witt_vector_polynomial_idioms p K x) = witt_eval_hom_witt_vector_polynomial_idioms p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [witt_eval_hom_witt_vector_polynomial_idioms, WittVector.map_coeff, hφ]
    · simp [witt_eval_hom_witt_vector_polynomial_idioms]
  exact RingHom.congr_fun e P

theorem witt_polynomial_truncate_coeff {α S : Type} [CommRing S] [Algebra K S] {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a)) (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (witt_eval_hom_witt_vector_polynomial_idioms p K x P).coeff j = (witt_eval_hom_witt_vector_polynomial_idioms p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (witt_eval_hom_witt_vector_polynomial_idioms p K x) = (WittVector.truncate N).comp (witt_eval_hom_witt_vector_polynomial_idioms p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [witt_eval_hom_witt_vector_polynomial_idioms]) fun i => by simpa [witt_eval_hom_witt_vector_polynomial_idioms] using h i
  exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
def ghost_map_composed_with_C : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n) :=
  triplet_structure.map (C : local_chart_data_theta_series_lie_algebra K n ι →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n) (teichm_ller_lift p (fun _ : ι => n) K)

variable (p K n ι) in
def ghost_plus_frobenius : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n) := ghost_map_composed_with_C p K n ι + teichm_ller_lift p (fun _ : ι => n) (local_chart_data_theta_series_lie_algebra K n ι)

theorem ghost_plus_frobenius_coeff_eq (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => n) K ((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) P).coeff j) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_plus_frobenius p K n ι) P).coeff j := by
  have h1 : distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => n) K ((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (ghost_plus_frobenius p K n ι) : local_chart_data_theta_series_lie_algebra K n ι →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n)
        (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, witt_eval_map_commute _ (fun a => by simp)]
  exact witt_polynomial_truncate_coeff (fun l => truncate_map_ev (ghost_plus_frobenius p K n ι) l) P hj

theorem ghost_map_composed_C_eq (P : MvPolynomial ι (WittVector p K)) :
    witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_map_composed_with_C p K n ι) P =
      WittVector.map (C : local_chart_data_theta_series_lie_algebra K n ι →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n) (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) P) :=
  (witt_eval_map_commute _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

theorem ghost_zero_coefficient {m : ℕ} (a : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n)) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ring_threshold p K n ι) 0 m a := fun j _ => graded_ring_threshold_mem_iff.2 fun J => threshold_submodule_top_mem (by
  have := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)

omit [Fact p.Prime] in
theorem frobenius_coefficient_in_filtration {m : ℕ} (hm : m < n) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ring_threshold p K n ι) 1 m (teichm_ller_lift p (fun _ : ι => n) (local_chart_data_theta_series_lie_algebra K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine graded_ring_threshold_mem_iff.2 fun J => ?_
  classical
  rw [variable_filtration_witt_coefficient.coeff_of_witt_poly_eq_X (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine threshold_submodule_top_mem ?_
    rw [← h, valuation_of_single_valuation_filtration_graded_ring, weight_pn_formula]
    simp [variable_filtration_witt_coefficient.mk_variable]
  · exact zero_mem _

theorem algebra_map_in_zero_filtration_valuation_filtration_graded_ring (a : K) :
    algebraMap K (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n) a ∈ (graded_ring_filtration_shifted p K n ι).F 0 := graded_ring_shifted_mem_iff.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, valuation_of_zero_valuation_filtration_graded_ring, MvPolynomial.algebraMap_eq]; exact constant_norm_zero a (by simp)
  · exact zero_mem _

theorem ghost_component_of_teichmuller_lift_valuation_filtration_graded_ring {m : ℕ} (hm : m < n) (l : ι) : valuation_weight_filtration.coeff_in_filter_scaled (graded_ring_filtration_shifted p K n ι) 1 m (ghost_map_composed_with_C p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine graded_ring_shifted_mem_iff.2 fun J => ?_
    classical
    simp only [ghost_map_composed_with_C, triplet_structure.map, WittVector.map_coeff, variable_filtration_witt_coefficient.coeff_of_witt_poly_eq_X (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, valuation_of_zero_valuation_filtration_graded_ring, sub_zero]
      refine variable_in_valuation_set _ (le_of_eq ?_)
      rw [weight_pn_formula]; simp [variable_filtration_witt_coefficient.mk_variable]
    · exact zero_mem _

theorem ghost_component_of_constant_witt_vector {m : ℕ} (hm : m < n) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ring_filtration_shifted p K n ι) 1 m (teichm_ller_lift p (fun _ : ι => n) (local_chart_data_theta_series_lie_algebra K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine graded_ring_shifted_mem_iff.2 fun J => ?_
  classical
  rw [variable_filtration_witt_coefficient.coeff_of_witt_poly_eq_X (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, valuation_of_single_valuation_filtration_graded_ring, weight_pn_formula]
    exact one_in_filtered_module_at_zero (by simp [variable_filtration_witt_coefficient.mk_variable])
  · exact zero_mem _

theorem ghost_component_of_another_witt_map {m : ℕ} (hm : m < n) (l : ι) : valuation_weight_filtration.coeff_in_filter_scaled (graded_ring_filtration_shifted p K n ι) 1 m (ghost_plus_frobenius p K n ι l) :=
  (ghost_component_of_teichmuller_lift_valuation_filtration_graded_ring hm l).add (ghost_component_of_constant_witt_vector hm l)

theorem ghost_component_of_polynomial_evaluation {m : ℕ} {z : ι → WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n)}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ring_filtration_shifted p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : valuation_weight_filtration.coeff_in_filter_scaled (graded_ring_filtration_shifted p K n ι) c m (witt_eval_hom_witt_vector_polynomial_idioms p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine valuation_weight_filtration.coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 fun a ha => ?_
  rw [witt_eval_hom_witt_vector_polynomial_idioms, eval₂Hom_monomial]
  have h1 : valuation_weight_filtration.coeff_in_filter_scaled (graded_ring_filtration_shifted p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    valuation_weight_filtration.coeff_in_filter_scaled.ring_hom_agreement_on_vanishing_elements (fun w => algebra_map_in_zero_filtration_valuation_filtration_graded_ring w) (P.coeff a)
  have h2 := witt_vector_product_bound (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono shifted_graded_ring_monotone ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith

theorem difference_of_polynomial_evaluations_in_vanishing_ideal {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ring_threshold p K n ι) 1 m (witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_plus_frobenius p K n ι) P - witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_map_composed_with_C p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [witt_eval_hom_witt_vector_polynomial_idioms, eval₂Hom_C, sub_self]; exact valuation_weight_filtration.coeff_in_filter_scaled.integrable_zero_2
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_plus_frobenius p K n ι) (P * X l) - witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_map_composed_with_C p K n ι) (P * X l) =
        witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_plus_frobenius p K n ι) P * teichm_ller_lift p (fun _ : ι => n) (local_chart_data_theta_series_lie_algebra K n ι) l +
          (witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_plus_frobenius p K n ι) P - witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_map_composed_with_C p K n ι) P) * ghost_map_composed_with_C p K n ι l := by
      simp only [map_mul, witt_eval_hom_witt_vector_polynomial_idioms, eval₂Hom_X', ghost_plus_frobenius, Pi.add_apply]
      ring
    rw [e]
    exact (((ghost_zero_coefficient _).mul (frobenius_coefficient_in_filtration hm l)).of_equality (zero_add 1)).add
      ((hP.mul (ghost_zero_coefficient _)).of_equality (add_zero 1))

theorem coeff_in_witt_polynomial_ball {r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * p_pow_ratio p n) (hh : (p : ℝ) ^ j * p_pow_ratio p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ evaluation_filtration_submodule K r lo hi e := by
  have h1 : (r i).coeff j ∈ (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 lo ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (variable_filtration_witt_coefficient.mk_variable i j hj), Submodule.mem_inf.2
      ⟨variable_in_nonpos_valuation_set _ (by rw [weight_pn_formula]; exact hl), variable_in_valuation_set _ (by rw [weight_pn_formula]; exact hh)⟩, by
        exact ev_coeff r _⟩
  have h := Submodule.mul_mem_mul h1 (one_in_filtered_module_at_zero (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rw [mul_one] at h
  exact h

theorem constant_of_coeff_in_filtration {r : triplet_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ} (hj : j < n) :
    (C ((r i).coeff j) : main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n ι) fun _ : ι => n) ∈ (ghost_component_filtration K r c).F (1 * (p : ℤ) ^ j) :=
  ghost_component_filtration_coeff_iff.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, valuation_of_zero_valuation_filtration_graded_ring, sub_zero, sub_zero]
      exact coeff_in_witt_polynomial_ball i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) p_pow_ratio_nonneg))
    · exact zero_mem _

theorem coeff_of_eval_in_filtration (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ) (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => n) K ((witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (ghost_component_filtration K (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [ghost_plus_frobenius_coeff_eq _ hj]
  have hT : valuation_weight_filtration.coeff_in_filter_scaled (graded_ring_filtration_shifted p K n ι) c (n - 1)
      (witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_plus_frobenius p K n ι) (F i) - witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_map_composed_with_C p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (ghost_component_of_polynomial_evaluation (ghost_component_of_another_witt_map hm) c _ (hF i)).add
      (ghost_component_of_polynomial_evaluation (ghost_component_of_teichmuller_lift_valuation_filtration_graded_ring hm) c _ (hF i)).neg_2
  have hG : valuation_weight_filtration.coeff_in_filter_scaled (ghost_component_filtration K (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_plus_frobenius p K n ι) (F i) - witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_map_composed_with_C p K n ι) (F i)) := fun j' hj' =>
    filtration_intersection_in_ghost_filtration (difference_of_polynomial_evaluations_in_vanishing_ideal hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : valuation_weight_filtration.coeff_in_filter_scaled (ghost_component_filtration K (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_map_composed_with_C p K n ι) (F i)) := fun j' hj' => by
    rw [ghost_map_composed_C_eq, WittVector.map_coeff]
    exact constant_of_coeff_in_filtration (r := fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_map_composed_with_C p K n ι) (F i) +
      (witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_plus_frobenius p K n ι) (F i) - witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_map_composed_with_C p K n ι) (F i)) =
      witt_eval_hom_witt_vector_polynomial_idioms p K (ghost_plus_frobenius p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h

theorem monomial_eval_in_filtration_valuation_filtration_graded_ring (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ) (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : spanning_communicator_condition fun _ : κ => n) :
    distance_bound_for_approximants_probabilistic_independence_bounds p (fun _ : ι => n) K
                                                                      (ev K (fun _ : κ => n) (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (ghost_component_filtration K (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact filtered_ring_prod_closed _ a.support _ (fun v => a v) _ fun v _ => coeff_of_eval_in_filtration F c hF v.1.1 v.2

omit [Fact p.Prime] in
theorem norm_of_multi_index_formula (a : spanning_communicator_condition fun _ : κ => n) :
    degree_2 p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * p_pow_ratio p n := by
  rw [degree_2, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [weight_pn_formula]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

theorem product_eval_in_witt_ball [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : spanning_communicator_condition fun _ : ι => n) (a : spanning_communicator_condition fun _ : κ => n) (hypotheses_imply_all_satisfying : t ≤ degree_2 p 1 a)
    (hak : degree_2 p 1 a ≤ k) {B : local_chart_data_theta_series_lie_algebra K n ι} (hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) (monomial a 1) * B) ∈
      evaluation_filtration_submodule K (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : ι => n) K) (F i)) (t - degree_2 p 1 I) k (b + c * k) := by
  classical
  rw [D_mul_eq_sum_antidiagonal]
  refine sum_mem fun x hx => ?_
  have hx' : degree_2 p 1 x.1 + degree_2 p 1 x.2 = degree_2 p 1 I := by
    rw [← valuation_additive_valuation_filtration_graded_ring, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := ghost_component_filtration_coeff_iff.1 (monomial_eval_in_filtration_valuation_filtration_graded_ring F c hF a) x.1
  rw [← norm_of_multi_index_formula] at h1
  have h3 := ghost_component_mul_element h1 (mem_set_div_grade x.2 hB)
  have hx1 : 0 ≤ degree_2 p 1 x.1 := weighted_sum_nonneg_graded_ideal_witt_constructions (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ degree_2 p 1 x.2 := weighted_sum_nonneg_graded_ideal_witt_constructions (ω := 1) (fun _ => zero_le_one) _
  have h_pair_elim : (c : ℝ) * degree_2 p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact ghost_component_monotone (by linarith) hak (by linarith) h3

end teichmuller_lift_valuation_subring_residue_3

end bounded_height_framework.height_bound_implications.principal_element_conditions.valuation_filtration_graded_ring

namespace bounded_height_framework.height_bound_implications.principal_element_conditions
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.rational_point_def valuation_filtration_graded_ring

theorem main_result_witt_approximation : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), witt_derivative_filtration_bound p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (product_eval_in_witt_ball F c k t b hF I a
      (mem_closed_superlevel_iff.1 (Submodule.mem_inf.1 hQ).1 a ha) (mem_closed_sublevel_iff.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end bounded_height_framework.height_bound_implications.principal_element_conditions
