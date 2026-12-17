import Proofs.nonvanishing_section_chain

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma cover_has_partition_of_unity (U : structure_with_polynomial_data X n) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma continuous_map_is_smooth {d : ℕ} {y : X → lifting_data_valuation_ring_axioms d} (hy : Continuous y) : admits_covering_lift y (id : X → X) := by
  refine ⟨⟨lifting_data_valuation_ring_axioms d, id, 1, one_pos, fun ξ _ => ?_, fun ξ _ => by simp⟩, y, hy, fun _ => rfl,
    fun a b h => (Prod.ext_iff.1 h).1⟩
  have : Subsingleton (id ⁻¹' {ξ} : Set (lifting_data_valuation_ring_axioms d)) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ ξ, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨ξ, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma chart_inverse_continuous_on (U : structure_with_polynomial_data X n) (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => squared_norm_sum_main_multivariable_approximation (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma finite_sum_continuous_on {ι : Type} [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (max_abs_value s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

private lemma norm_one_lower_bound {d : ℕ} (v : lifting_data_valuation_ring_axioms (d + 2)) (frame_derivative_formula : v 1 = 1) : 1 ≤ squared_norm_sum_main_multivariable_approximation v := by
  have h := Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ (1 : Fin (d + 2)))
  show 1 ≤ ∑ i, ‖v i‖ ^ 2
  simpa [frame_derivative_formula] using h

private lemma weight_class_monotone (U : structure_with_polynomial_data X n) {φ φ' : X → ℝ} (hφ : ∀ x ∈ U.Ω, φ x ≤ φ' x) {f : X → ℂ}
    (hf : f ∈ U.bounded_function_subalgebra φ) : f ∈ U.bounded_function_subalgebra φ' := by
  obtain ⟨V_smoothness_transfer, zero, C, hC⟩ := hf
  refine ⟨V_smoothness_transfer, zero, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ max C 0 * Real.exp (φ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (φ' x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hφ x hx)) (le_max_right _ _)

private lemma product_in_sublevel_space (U : structure_with_polynomial_data X n) {φ φ' : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.bounded_function_subalgebra φ) (hg : g ∈ U.bounded_function_subalgebra φ') :
    f * g ∈ U.bounded_function_subalgebra (φ + φ') := by
  obtain ⟨V_smoothness_transfer, zero, C, hC⟩ := hf
  obtain ⟨is_relation_function_transfer, zero', C', hC'⟩ := hg
  refine ⟨fun O σ hσ => (V_smoothness_transfer O σ hσ).mul (is_relation_function_transfer O σ hσ), fun x hx => by simp [zero x hx], C * C', fun x hx => ?_⟩
  have h₁ := hC x hx
  have h₂ := hC' x hx
  calc ‖(f * g) x‖ ^ 2 = ‖f x‖ ^ 2 * ‖g x‖ ^ 2 := by simp [mul_pow]
    _ ≤ (C * Real.exp (φ x)) * (C' * Real.exp (φ' x)) :=
      mul_le_mul h₁ h₂ (by positivity) ((sq_nonneg _).trans h₁)
    _ = C * C' * Real.exp ((φ + φ') x) := by simp only [Pi.add_apply, Real.exp_add]; ring

private lemma power_preserves_weighted_class (U : structure_with_polynomial_data X n) {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.bounded_function_subalgebra φ) :
    ∀ m : ℕ, 0 < m → f ^ m ∈ U.bounded_function_subalgebra ((m : ℝ) • φ) := by
  intro m hm
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simpa using hf
    · rw [pow_succ]
      refine weight_class_monotone U (fun x _ => le_of_eq ?_) (product_in_sublevel_space U (ih hm') hf)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring

theorem main_implication_8 : main_implication_two_lift_preservation_main_theorems := by
  intro f_is_additive adjoint n d e X _ U y κ b hU hy hb hκ hpos hψ j
  have lintegral_tsum_ite_eq_change_of_vars := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1
  have psi_zero_eq : ∀ x, 0 ≤ eval_at_gen_hom y x := fun x => Real.log_nonneg (norm_one_lower_bound (y x) ((hy.2.1 x).2.2))
  have h_compact_support_2 : Continuous (eval_at_gen_hom y) := by
    have : Continuous fun x => squared_norm_sum_main_multivariable_approximation (y x) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2
    exact this.log fun x => (zero_lt_one.trans_le (norm_one_lower_bound (y x) ((hy.2.1 x).2.2))).ne'
  have h_obtained_13 : ContinuousOn κ U.Ω := by
    obtain ⟨c, r, W, hW, hWx⟩ := hκ.free
    have hsq : ContinuousOn (max_abs_value W) U.Ω := finite_sum_continuous_on fun i => lintegral_tsum_ite_eq_change_of_vars.2.2.2.2.2.1 _ (hW i).1
    have h' : ContinuousOn (fun x => Real.log (max_abs_value W x) - (c : ℝ) * U.α x) U.Ω :=
      (hsq.log fun x hx => (hWx x hx).1.ne').sub (continuousOn_const.mul (chart_inverse_continuous_on U lintegral_tsum_ite_eq_change_of_vars.1))
    refine h'.congr fun x hx => ?_
    have := (hWx x hx).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  set M : ℕ := j + n + 2 with hM
  set q : ℕ := M * (e + 1) with hq
  have pos_power_term : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, hh₁, h_left_ne_zero⟩ := hpos (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, hh₂, right_ne_zero⟩ := hψ
  set Λ : X → ℝ := (M : ℝ) • (κ - eval_at_gen_hom y) + eval_at_gen_hom y with hΛ
  have h_mapped_matrix : ContinuousOn Λ U.Ω :=
    (continuousOn_const.smul (h_obtained_13.sub h_compact_support_2.continuousOn)).add h_compact_support_2.continuousOn
  have support : ∀ h : X → ℂ, (∀ x ∉ U.Ω, h x = 0) → h ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 := by
    intro h hz kernel_nonzero
    obtain ⟨x, hx⟩ := Function.ne_iff.1 kernel_nonzero
    exact ⟨x, by_contra fun h_sub_eq => hx (hz x h_sub_eq), hx⟩
  obtain ⟨x₂, hx₂, support_result⟩ := support h₂ hh₂.2.1 right_ne_zero
  have dense := (lintegral_tsum_ite_eq_change_of_vars.2.2.2.2.2.2.1 hU.2.isPreconnected h₁ hh₁.1 (support h₁ hh₁.2.1 h_left_ne_zero)).1 hx₂
  have of_target : ∀ᶠ x in 𝓝[U.Ω] x₂, h₂ x ≠ 0 :=
    (lintegral_tsum_ite_eq_change_of_vars.2.2.2.2.2.1 h₂ hh₂.1 x₂ hx₂).eventually_ne support_result
  have : (𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1 dense
  have ev : ∀ᶠ x in 𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂, h₂ x ≠ 0 ∧ x ∈ {x ∈ U.Ω | h₁ x ≠ 0} :=
    (of_target.filter_mono (nhdsWithin_mono _ fun x (hx : x ∈ {x ∈ U.Ω | h₁ x ≠ 0}) => hx.1)).and self_mem_nhdsWithin
  obtain ⟨x₀, ev_exists_prop, x_property, h_ev_prop⟩ := ev.exists
  have h_primcodable_3 : U.algebraic_independence_bounding Λ := by
    refine ⟨q * k₁ * k₂, by positivity, h₁ ^ (M * q * k₂) * h₂ ^ (M * k₁), ?_, ?_⟩
    · refine weight_class_monotone U (fun x hx => ?_) (product_in_sublevel_space U (power_preserves_weighted_class U hh₁ _ (by positivity))
        (power_preserves_weighted_class U hh₂ _ (by positivity)))
      simp only [hΛ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hP := psi_zero_eq x
      have h_eq_q : (q : ℝ) * (1 / q) = 1 := by field_simp
      have q_in_span_2 : (q : ℝ) = M * (e + 1) := by simp [hq]
      push_cast
      have key : ((q : ℝ) * k₁ * k₂) * (M * (κ x - eval_at_gen_hom y x) + eval_at_gen_hom y x) -
          ((M : ℝ) * q * k₂ * (k₁ * (κ x - eval_at_gen_hom y x + 1 / q * U.α x)) + (M : ℝ) * k₁ * (k₂ * (e * eval_at_gen_hom y x - U.α x))) =
          (k₁ : ℝ) * k₂ * M * eval_at_gen_hom y x := by
        have : (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x := by
          rw [show (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x * (q * (1 / q)) by ring, h_eq_q,
            mul_one]
        linear_combination (-1 : ℝ) * this + (k₁ : ℝ) * k₂ * eval_at_gen_hom y x * q_in_span_2
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k₁ : (0:ℝ) ≤ k₁) (Nat.cast_nonneg k₂)) (Nat.cast_nonneg M)) hP]
    · intro h0
      have := congrFun h0 x₀
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this
      exact mul_ne_zero (pow_ne_zero _ h_ev_prop) (pow_ne_zero _ ev_exists_prop) this
  obtain ⟨g, hg, hg0⟩ := adjoint n d X U y b Λ hU hy hb h_mapped_matrix h_primcodable_3
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : U.submatrix_adjugate_row (U.bounded_hull y κ (0, -(j : ℤ), (M : ℤ))) ⊆ U.bounded_function_subalgebra (κ + U.bounded_hull y κ (0, -(j : ℤ), (M : ℤ))) :=
    hκ.bounded (0, -(j : ℤ), (M : ℤ)) X id 1 (cover_has_partition_of_unity U) (continuous_map_is_smooth hy.1)
  have e₁ : Λ + (n + 1 : ℝ) • eval_at_gen_hom y = U.bounded_hull y κ (0, -(j : ℤ), (M : ℤ)) := by
    funext x
    simp only [hΛ, hM, structure_with_polynomial_data.bounded_hull, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have e₂ : κ + U.bounded_hull y κ (0, -(j : ℤ), (M : ℤ)) = (j + n + 3 : ℝ) • κ - (j : ℝ) • eval_at_gen_hom y := by
    funext x
    simp only [hM, structure_with_polynomial_data.bounded_hull, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [e₁] at hg
  exact ⟨g, e₂ ▸ homogeneous_poly_eval_bound_galois_valuation_analytic_structure hg, hg0⟩

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
