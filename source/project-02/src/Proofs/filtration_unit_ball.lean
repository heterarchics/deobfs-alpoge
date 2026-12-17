import Proofs.witt_vector_coefficient_laws

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality.cone_replacement_property
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

variable {p : ℕ} [Fact p.Prime] {ι σ 𝒲 : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ}
  {o : 𝒲 → σ → ℝ} {D D' E E' : ℝ} {V V' : 𝒲 → ℝ} {x y : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι}

theorem weighted_sublevel_set_monotone {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ' :=
  fun _ hQ a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem homogeneous_polynomial_eval_in_submodule_power {N : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι)} {F : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {δ : ℕ}
    (hF : F.IsHomogeneous δ) (hx : x ∈ N) (hy : y ∈ N) : aeval ![x, y] F ∈ N ^ δ := by
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hδ : d 0 + d 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hF (mem_support_iff.1 hd)
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ← hδ, pow_add]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow N hx _) (Submodule.pow_mem_pow N hy _))

theorem one_in_valuation_ring (ω : ι → ℝ) : (1 : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω 0)) 0

theorem unit_ball_power_bound (ω : ι → ℝ) (c : ℝ) (δ : ℕ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω c ^ δ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (δ * c) := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (one_in_valuation_ring ω)
  | succ δ ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (ih h) h'

variable (p w g m o) in
def filtration_submodule_flat_witt_coefficient_bounds (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ((∑ s, a s : ℕ) : ℝ) ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 D ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))

variable (p w g m o) in
def scaled_filtration_submodule (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) :=
  filtration_submodule_flat_witt_coefficient_bounds p w g m o (D / p) (E / p) fun v => V v / p

theorem filtration_le_target (k : ℕ) : filtration_submodule_flat_witt_coefficient_bounds p w g m o k E V ≤ flat_submodule_sup p w g m o k E V :=
  iSup_le fun a => iSup_le fun ha => iSup_le fun frame_derivative_formula =>
    le_iSup_of_le a (le_iSup_of_le (by exact_mod_cast ha) (le_iSup_of_le frame_derivative_formula le_rfl))

theorem filtration_monotone_flat_witt_coefficient_bounds (hx : x ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o D' E' V' := by
  refine (show filtration_submodule_flat_witt_coefficient_bounds p w g m o D E V ≤ _ from iSup_le fun a => iSup_le fun ha => iSup_le fun frame_derivative_formula => ?_) hx
  refine le_iSup_of_le a (le_iSup_of_le (ha.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg p))) (le_iSup_of_le
    (fun v => (mul_le_mul_of_nonneg_right (hV v) (Nat.cast_nonneg p)).trans (frame_derivative_formula v)) ?_))
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx
    (inf_le_inf (weighted_sublevel_set_monotone hD) (weighted_sublevel_set_monotone (by linarith)) hy)

theorem filtration_mul_flat_witt_coefficient_bounds (hx : x ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o D E V) (hy : y ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o D' E' V') :
    x * y ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o (D + D') (E + E') fun v => V v + V' v := by
  refine (show filtration_submodule_flat_witt_coefficient_bounds p w g m o D E V * filtration_submodule_flat_witt_coefficient_bounds p w g m o D' E' V' ≤ _ from ?_) (Submodule.mul_mem_mul hx hy)
  simp only [filtration_submodule_flat_witt_coefficient_bounds, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun frame_derivative_formula => iSup_le fun a' => iSup_le fun ha' => iSup_le fun hv' => ?_
  refine le_iSup_of_le (a + a') (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
    linarith
  · intro v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith [frame_derivative_formula v, hv' v]
  · rw [mul_mul_mul_comm, Submodule.span_mul_span, Set.singleton_mul_singleton]
    rw [show (∏ s, (symbol p 2 (g s)).coeff 0 ^ a' s) * (∏ s, (symbol p 2 (g s)).coeff 0 ^ a s) =
      ∏ s, (symbol p 2 (g s)).coeff 0 ^ (a + a') s by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm]]
    refine Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx ?_
    refine Submodule.mul_induction_on hy (fun q hq q' hq' => Submodule.mem_inf.2 ⟨mul_mem_valuation_set_graded_ideal_witt_constructions_2 hq.1 hq'.1, ?_⟩)
      (fun _ _ => Submodule.add_mem _)
    refine weighted_sublevel_set_monotone (le_of_eq ?_) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hq.2 hq'.2)
    push_cast [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem unit_ball_intersection_in_filtration (hD : 0 ≤ D) (h : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D) (h' : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (w l : ℝ)) E) :
    x ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o D E fun _ => 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simpa using mul_nonneg (Nat.cast_nonneg p) hD)
    (Submodule.mem_iSup_of_mem (by simp) ?_))
  rw [← one_mul x]
  exact Submodule.mul_mem_mul (Submodule.subset_span (by simp)) ⟨h, by simpa using h'⟩

theorem filtration_power_ideal (δ : ℕ) : filtration_submodule_flat_witt_coefficient_bounds p w g m o D E V ^ δ ≤ filtration_submodule_flat_witt_coefficient_bounds p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (unit_ball_intersection_in_filtration le_rfl (one_in_valuation_ring _) (one_in_valuation_ring _))
  | succ δ ih =>
    simp only [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => filtration_mul_flat_witt_coefficient_bounds (ih h) h'

theorem filtration_element_power (hx : x ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o (δ * D) (δ * E) fun v => δ * V v :=
  filtration_power_ideal δ (Submodule.pow_mem_pow _ hx δ)

theorem scaled_filtration_monotone (hx : x ∈ scaled_filtration_submodule p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ scaled_filtration_submodule p w g m o D' E' V' :=
  filtration_monotone_flat_witt_coefficient_bounds hx (div_le_div_of_nonneg_right hD (Nat.cast_nonneg p)) (div_le_div_of_nonneg_right hE (Nat.cast_nonneg p))
    fun v => div_le_div_of_nonneg_right (hV v) (Nat.cast_nonneg p)

theorem scaled_filtration_mul (hx : x ∈ scaled_filtration_submodule p w g m o D E V) (hy : y ∈ scaled_filtration_submodule p w g m o D' E' V') :
    x * y ∈ scaled_filtration_submodule p w g m o (D + D') (E + E') fun v => V v + V' v := by
  simpa only [scaled_filtration_submodule, add_div] using filtration_mul_flat_witt_coefficient_bounds hx hy

theorem e_root_pow_eq (hx : x ∈ scaled_filtration_submodule p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ scaled_filtration_submodule p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  simpa only [scaled_filtration_submodule, mul_div_assoc] using filtration_element_power hx δ

theorem scaled_filtration_pth_power_le : scaled_filtration_submodule p w g m o D E V ^ p ≤ filtration_submodule_flat_witt_coefficient_bounds p w g m o D E V := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa only [scaled_filtration_submodule, mul_div_cancel₀ _ hp] using
    filtration_power_ideal (p := p) (w := w) (g := g) (m := m) (o := o) (D := D / p) (E := E / p) (V := fun v => V v / p) p

theorem step_mem_chain (hx : x ∈ scaled_filtration_submodule p w g m o D E V) : x ^ p ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o D E V :=
  scaled_filtration_pth_power_le (Submodule.pow_mem_pow _ hx p)

theorem e_i_over_d_xk_in_valuation (s : σ) : (symbol p 2 (g s)).coeff 0 ∈ scaled_filtration_submodule p w g m o 1 (m s) fun v => o v s := by
  classical
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine Submodule.mem_iSup_of_mem (Pi.single s 1) (Submodule.mem_iSup_of_mem (by simp [hp])
    (Submodule.mem_iSup_of_mem (fun v => by simp [hp, Pi.single_apply]) ?_))
  rw [← mul_one ((symbol p 2 (g s)).coeff 0)]
  refine Submodule.mul_mem_mul (Submodule.subset_span ?_)
    ⟨weighted_sublevel_set_monotone (by positivity) (one_in_valuation_ring _), weighted_sublevel_set_monotone (by simp [Pi.single_apply]) (one_in_valuation_ring _)⟩
  simp [Pi.single_apply, pow_ite]

theorem coeff_zero_one_weighted_membership (ω : ι → ℝ) (l : ι) : (symbol p 2 (X l)).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (ω l / p) ∧
    (symbol p 2 (X l)).coeff 1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (ω l) := by
  have hX : ∀ (v : tree_node_tree_pullback_submodule fun _ : ι => 2) {c : ℝ}, monomial_weight p v = c → (X v : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (ω v.1.1 * c) :=
    fun v c h => by simpa using witt_variable_power_in_set (p := p) (ω := ω) (γ := ω v.1.1 * c) v 1 (by rw [h, Nat.cast_one, one_mul])
  have h₀ := hX ⟨(l, 0), by norm_num⟩ (at_level_zero _ rfl)
  have h₁ := hX ⟨(l, 1), by norm_num⟩ (constant_poly_eval_eq_one _ rfl)
  rw [mul_one_div] at h₀
  rw [mul_one] at h₁
  rw [symbol_coeff_zero_X, symbol_coeff_one_X]
  exact ⟨h₀, h₁⟩

theorem in_A (l : ι) : ((symbol p 2 (X l)).coeff 0 ∈ scaled_filtration_submodule p w g m o 1 (w l) fun _ => 0) ∧
    (symbol p 2 (X l)).coeff 1 ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o 1 (w l) fun _ => 0 :=
  ⟨filtration_monotone_flat_witt_coefficient_bounds (unit_ball_intersection_in_filtration (D := 1 / p) (by positivity) (coeff_zero_one_weighted_membership 1 l).1 (coeff_zero_one_weighted_membership (fun l => (w l : ℝ)) l).1)
      le_rfl le_rfl fun _ => (zero_div _).le,
    unit_ball_intersection_in_filtration zero_le_one (coeff_zero_one_weighted_membership 1 l).2 (coeff_zero_one_weighted_membership (fun l => (w l : ℝ)) l).2⟩

theorem coeff_one_power_membership (hs : flat_witt_polynomial_identities) (hp : p ≠ 2) {z : WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι)}
    (h₀ : z.coeff 0 ∈ scaled_filtration_submodule p w g m o 1 E V) (h₁ : z.coeff 1 ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o 1 E fun _ => 0) (k : ℕ) :
    (z ^ k).coeff 1 ∈ filtration_submodule_flat_witt_coefficient_bounds p w g m o k (k * E) fun v => k * V v - V v := by
  cases k with
  | zero =>
    rw [pow_zero, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
    exact zero_mem _
  | succ k =>
    rw [witt_vector_pow_coeff_one hs hp, mul_assoc, ← nsmul_eq_mul (k + 1) ((z.coeff 0 ^ p) ^ k * z.coeff 1)]
    refine nsmul_mem (filtration_monotone_flat_witt_coefficient_bounds (filtration_mul_flat_witt_coefficient_bounds (filtration_element_power (step_mem_chain h₀) k) h₁) ?_ ?_ fun v => ?_) _ <;> push_cast <;> linarith

end bounded_height_framework.Flat.paired_orthogonality.cone_replacement_property
