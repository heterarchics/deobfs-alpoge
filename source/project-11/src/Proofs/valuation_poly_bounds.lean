import Proofs.nullspace_degree_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.gauss_norm_height_bounds
open bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {dep : σ → ℕ} {K : Type} [Field K] {ω : σ → ℝ}

theorem ball_monotonicity {Q : computable_with_exp_bound K dep} {a b : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω a) (h : a ≤ b) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b :=
  mem_closed_sublevel_iff.2 fun x hx => (mem_closed_sublevel_iff.1 hQ x hx).trans h

theorem one_in_norm_ball : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), field_extension_degree, map_zero]

theorem norm_ball_power {Q : computable_with_exp_bound K dep} {a : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω a) (n : ℕ) :
    Q ^ n ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_in_norm_ball
  | succ n ih =>
    rw [pow_succ]
    exact ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ih hQ) (le_of_eq (by push_cast; ring))

theorem product_in_valued_set {ι : Type} (s : Finset ι) (f : ι → computable_with_exp_bound K dep) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (a i)) : ∏ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_in_norm_ball
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_in_valued_set {τ : Type} (y : τ → computable_with_exp_bound K dep) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ v, y v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω w) (f : MvPolynomial τ K) :
    aeval y f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (w * f.totalDegree) := by
  have e : aeval y f = ∑ a ∈ f.support, aeval y (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  have hmem : (a.prod fun i k => y i ^ k) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ a.support, (a i : ℝ) * w) :=
    product_in_valued_set _ _ _ fun i _ => norm_ball_power (hy i) (a i)
  refine Submodule.smul_mem _ _ (ball_monotonicity hmem ?_)
  have h1 := le_totalDegree ha
  rw [Finsupp.sum] at h1
  have h_coeff_eq_3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ f.totalDegree := by exact_mod_cast h1
  have h2 : ∑ i ∈ a.support, (a i : ℝ) * w = w * ∑ i ∈ a.support, (a i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact mul_le_mul_of_nonneg_left h_coeff_eq_3 hw

end degrees

section T_structure_bundle
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {K : Type} [Field K]
  {ω : σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
theorem variable_in_valuation_filter_level_one (l : σ) :
    map_stab p (fun _ : σ => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω (ω l) := by
  have e : map_stab p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [map_stab, aeval_X, ← X_pow_eq_monomial]
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
    rfl
  rw [e]
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l := by
    rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
    field_simp
  have hw := Finsupp.weight_single (fun v : tree_node_tree_pullback_submodule (fun _ : σ => m + 1) => ω v.1.1 * monomial_weight p v)
    (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : σ => m + 1) (p ^ m)
  rw [nsmul_eq_mul] at hw
  exact (hw.trans key).le

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem as_aeval_of_X :
    map_stab p (fun _ : σ => m + 1) K = aeval fun l => map_stab p (fun _ : σ => m + 1) K (X l) :=
  algHom_ext fun l => by rw [aeval_X]

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem derivation_constant_zero (c : K) : map_stab p (fun _ : σ => m + 1) K (C c) = algebraMap K _ c := by
  rw [← (map_stab p (fun _ : σ => m + 1) K).commutes c, MvPolynomial.algebraMap_eq]

omit [Fintype σ] [DecidableEq σ] in
theorem total_degree_membership_bound {w : ℝ} (hw : 0 ≤ w) (hω : ∀ l, ω l ≤ w) (f : MvPolynomial σ K) :
    map_stab p (fun _ : σ => m + 1) K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω (w * f.totalDegree) := by
  rw [as_aeval_of_X]
  exact aeval_in_valued_set _ hw (fun v => ball_monotonicity (variable_in_valuation_filter_level_one v) (hω v)) f

omit [Fintype σ] [DecidableEq σ] in
theorem rename_poly_in_valued_set {τ : Type} {w : ℝ} (hw : 0 ≤ w) (f : τ → σ) (hf : ∀ v, ω (f v) ≤ w)
    (P : MvPolynomial τ K) :
    map_stab p (fun _ : σ => m + 1) K (rename f P) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K ω (w * P.totalDegree) := by
  rw [as_aeval_of_X, aeval_rename]
  exact aeval_in_valued_set _ hw (fun v => ball_monotonicity (variable_in_valuation_filter_level_one (f v)) (hf v)) P

omit [Fintype σ] [DecidableEq σ] in
theorem gauss_norm_bound_by_total_degree (f : MvPolynomial σ K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    map_stab p (fun _ : σ => m + 1) K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => m + 1) K 1 (N : ℝ) := by
  refine ball_monotonicity (total_degree_membership_bound zero_le_one (fun _ => le_rfl) f) ?_
  rw [one_mul]
  exact_mod_cast hf

end T_structure_bundle

section chain
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : witt_vector_family p κ (computable_with_exp_bound K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n}

theorem submodule_mul_monotone_liouville_witt_cardinality {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

omit [Fact p.Prime] in
theorem null_step_one {j : ℕ} {x : computable_with_exp_bound K fun _ : ι => n} (h1 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U j) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) :
    x ∈ bounded_height_framework.null p K n k rr τ γ U (j + 1) := by
  rw [bounded_height_framework.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem null_induction {d ceil_t_pow : ℕ} (F : ℕ → computable_with_exp_bound K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * ceil_t_pow ≤ k)
    (h0 : F 0 ∈
      (bounded_height_framework.null p K n k rr τ γ U 1 ⊔ evaluation_submodule_bounded_height_framework p K n k rr) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔
      Submodule.span K {F j}) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ))
    (total_coeff_degree : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ bounded_height_framework.null p K n k rr τ γ U (d + 1) := by
  have degree_le_x : (ceil_t_pow : ℝ) ≤ k := by exact_mod_cast (by omega : ceil_t_pow ≤ k)
  have h2 : (ceil_t_pow : ℝ) + ceil_t_pow ≤ k := by exact_mod_cast (by omega : ceil_t_pow + ceil_t_pow ≤ k)
  have hD : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (k : ℝ) :=
    fun _ hx => ball_monotonicity hx degree_le_x
  have h_d_mul_d_inv : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (k : ℝ) :=
    Submodule.mul_le.2 fun _ hQ _ hR => ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR) h2
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ bounded_height_framework.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ h_j_def
      obtain ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ := total_coeff_degree (j + 1) (by omega) h_j_def
      refine null_step_one moller_column_decomposition modular_difference_expression_derivative fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : evaluation_submodule_bounded_height_framework p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : bounded_height_framework.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U (j + 1)) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (bounded_height_framework.null p K n k rr τ γ U 1 ⊔ evaluation_submodule_bounded_height_framework p K n k rr) *
                weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ)
              ≤ (bounded_height_framework.null p K n k rr τ γ U 1 ⊔ evaluation_submodule_bounded_height_framework p K n k rr) *
                  weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) :=
                submodule_mul_monotone_liouville_witt_cardinality hs0 le_rfl
            _ = (bounded_height_framework.null p K n k rr τ γ U 1 ⊔ evaluation_submodule_bounded_height_framework p K n k rr) *
                  (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ)) :=
                mul_assoc _ _ _
            _ ≤ _ := submodule_mul_monotone_liouville_witt_cardinality (sup_le hC hB) h_d_mul_d_inv
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔
                bounded_height_framework.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact submodule_mul_monotone_liouville_witt_cardinality hs1 hD
      have cubic_diophantine_bound_for_helper_fn : (Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ Submodule.span K {F j}) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U (j + 1)) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (submodule_mul_monotone_liouville_witt_cardinality hA hD) (submodule_mul_monotone_liouville_witt_cardinality hB hD)) hF
      exact cubic_diophantine_bound_for_helper_fn (hs j (by omega) f)
  exact key d hd le_rfl

end chain

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.gauss_norm_height_bounds
