module
public import Proofs.diophantine_approx_bounds_6
public import Proofs.witt_weighted_homogeneous

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_dep : ι' → ℕ} {K : Type} [CommRing K]

theorem valuation_of_sum_expansion (ω : ι → ℝ) (a : grid_index_type dep) :
    field_extension_degree p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * monomial_weight p v) := by
  simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem valuation_monotone_weight {ν ω ω' : ι → ℝ} (hν : ∀ l, 0 ≤ ν l) (h : ∀ l, ν l = 0 → ω l ≤ ω' l)
    {a : grid_index_type dep} (ha : field_extension_degree p ν a = 0) : field_extension_degree p ω a ≤ field_extension_degree p ω' a := by
  rw [valuation_of_sum_expansion] at ha
  rw [valuation_of_sum_expansion, valuation_of_sum_expansion]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg (a v)) (mul_nonneg (hν v.1.1) (weight_positive_graded_ideal_witt_constructions (p := p) v).le)).1 ha
  refine Finset.sum_le_sum fun v boolean_component_weight => ?_
  have hav : (0 : ℝ) < a v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 boolean_component_weight))
  have h0 : ν v.1.1 = 0 := by
    rcases mul_eq_zero.1 (hz v boolean_component_weight) with h1 | h1
    · exact absurd h1 hav.ne'
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (weight_positive_graded_ideal_witt_constructions (p := p) v).ne'
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _ h0) (weight_positive_graded_ideal_witt_constructions (p := p) v).le) hav.le

theorem valuation_scalar_mul_diophantine_approximation_bounds_3 (c : ℝ) (ω : ι → ℝ) (a : grid_index_type dep) : field_extension_degree p (fun l => c * ω l) a = c * field_extension_degree p ω a := by
  rw [valuation_of_sum_expansion, valuation_of_sum_expansion, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem mem_upper_level_set {ω : ι → ℝ} {v : tree_node_tree_pullback_submodule dep} {γ : ℝ} (h : ω v.1.1 * monomial_weight p v ≤ γ) :
    (X v : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, field_extension_degree, Finsupp.weight_single, one_smul]
    exact h

theorem mem_lower_level_set {ω : ι → ℝ} {v : tree_node_tree_pullback_submodule dep} {γ : ℝ} (h : γ ≤ ω v.1.1 * monomial_weight p v) :
    (X v : computable_with_exp_bound K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_superlevel_iff.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, field_extension_degree, Finsupp.weight_single, one_smul]
    exact h

theorem aeval_preserves_norm_bound {ω : ι → ℝ} {ω' : ι' → ℝ} {g : tree_node_tree_pullback_submodule dep → computable_with_exp_bound K h_dep}
    (hg : ∀ v, g v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (ω v.1.1 * monomial_weight p v)) {Q : computable_with_exp_bound K dep} {γ : ℝ}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : aeval g Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' γ := by
  classical
  have H_product_rule : ∀ (a : grid_index_type dep) (s : Finset (tree_node_tree_pullback_submodule dep)),
      ∏ v ∈ s, g v ^ a v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * monomial_weight p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' 0)) 0
    | insert v s boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
      exact norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_closed_sublevel_iff.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (mem_closed_sublevel_iff.1 (H_product_rule a a.support) b hb).trans
    ((valuation_of_sum_expansion ω a).symm.trans_le (mem_closed_sublevel_iff.1 hQ a ha))

theorem aeval_maps_lower_level_set {ω : ι → ℝ} {ω' : ι' → ℝ} {g : tree_node_tree_pullback_submodule dep → computable_with_exp_bound K h_dep}
    (hg : ∀ v, g v ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (ω v.1.1 * monomial_weight p v)) {Q : computable_with_exp_bound K dep} {γ : ℝ}
    (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : aeval g Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' γ := by
  classical
  have H_product_rule : ∀ (a : grid_index_type dep) (s : Finset (tree_node_tree_pullback_submodule dep)),
      ∏ v ∈ s, g v ^ a v ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * monomial_weight p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_3 (Submodule.zero_mem (weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' 0)) 0
    | insert v s boolean_component_weight ih =>
      rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_3 (pow_mem_valuation_set_graded_ideal_witt_constructions_3 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_closed_superlevel_iff.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (mem_closed_superlevel_iff.1 hQ a ha).trans
    ((valuation_of_sum_expansion ω a).trans_le (mem_closed_superlevel_iff.1 (H_product_rule a a.support) b hb))

theorem valuation_expansion_fin3 {n : ℕ} (ω : Option (Fin 3) → ℝ) (a : grid_index_type fun _ : Option (Fin 3) => n) :
    field_extension_degree p ω a = ω none * ((level_weight p a none : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 0) * ((level_weight p a (some 0) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 1) * ((level_weight p a (some 1) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 2) * ((level_weight p a (some 2) : ℝ) * p / (p : ℝ) ^ n) := by
  rw [weight_one_eval_formula, Fintype.sum_option, Fin.sum_univ_three]
  ring

end Degrees

section Relation

def degree_weight_fn (d R : ℕ) : index_type_a_diophantine_approximation_bounds_3 R → ℕ := fun l =>
  if l = Sum.inl 2 then d else if l = Sum.inl 0 ∨ l = Sum.inl 1 then 1 else 0

def complement_weight_fn (R : ℕ) : index_type_a_diophantine_approximation_bounds_3 R → ℕ := fun l =>
  if l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 then 0 else 1

theorem complement_weight_zero_iff {R : ℕ} {l : index_type_a_diophantine_approximation_bounds_3 R} (h : (complement_weight_fn R l : ℝ) = 0) :
    l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 := by
  by_contra hc
  simp only [complement_weight_fn, if_neg hc] at h
  norm_num at h

theorem weighted_homogeneous_rename_diophantine_approximation_bounds_3 {R c e : ℕ} (w : index_type_a_diophantine_approximation_bounds_3 R → ℕ)
    (hxy : ∀ i, w (embed_fin2 R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) : IsWeightedHomogeneous w (rename (embed_fin2 R) F) e := by
  classical
  have hinj : Function.Injective (embed_fin2 R) := fun i j h => by
    simp only [embed_fin2, Sum.inl.injEq, Fin.castSucc_inj] at h
    exact h
  intro b hb
  have hb' : b ∈ (rename (embed_fin2 R) F).support := mem_support_iff.2 hb
  rw [support_rename_of_injective hinj, Finset.mem_image] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun b => zero_smul ℕ (w b)) (fun b m₁ m₂ => add_smul m₁ m₂ (w b)),
    ← hF (mem_support_iff.1 ha), Finsupp.weight_apply]
  exact Finsupp.sum_congr fun i _ => by rw [hxy i]

theorem weighted_homogeneous_substitution_diophantine_approximation_bounds_3 {R c e : ℕ} (w : index_type_a_diophantine_approximation_bounds_3 R → ℕ) (hm : w (Sum.inl 2) = e)
    (hxy : ∀ i, w (embed_fin2 R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) :
    IsWeightedHomogeneous w (constraint_polynomials_diophantine_approximation_bounds_3 F R (Sum.inl 0)) e := by
  have h0 : constraint_polynomials_diophantine_approximation_bounds_3 F R (Sum.inl 0) = X (Sum.inl 2) - rename (embed_fin2 R) F := rfl
  rw [h0]
  have hX : IsWeightedHomogeneous w (X (Sum.inl 2) : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ) e := by
    rw [← hm]
    exact isWeightedHomogeneous_X ℤ w _
  exact hX.sub (weighted_homogeneous_rename_diophantine_approximation_bounds_3 w hxy hF)

theorem valuation_degree_bound_diophantine_approximation_bounds_3 {p : ℕ} [Fact p.Prime] {n d R j : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hj : j < n) {a : grid_index_type fun _ : index_type_a_diophantine_approximation_bounds_3 R => n}
    (ha : a ∈ ((map_homogeneous_poly p n R F (Sum.inl 0)).coeff j).support) :
    field_extension_degree p (fun l => (degree_weight_fn d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
      field_extension_degree p (fun l => (complement_weight_fn R l : ℝ)) a = 0 := by
  have hx : ∀ i, degree_weight_fn d R (embed_fin2 R i) = 1 := by
    intro i
    fin_cases i <;> simp [degree_weight_fn, embed_fin2]
  have hx0 : ∀ i, complement_weight_fn R (embed_fin2 R i) = 0 := by
    intro i
    fin_cases i <;> simp [complement_weight_fn, embed_fin2]
  have hF0 : IsWeightedHomogeneous (fun _ => (0 : ℕ)) F 0 := fun b _ => by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have h1 := weighted_homogeneous_coefficient_bound_diophantine_approximation_bounds_3_2 p (index_type_a_diophantine_approximation_bounds_3 R) (degree_weight_fn d R) n d j (constraint_polynomials_diophantine_approximation_bounds_3 F R (Sum.inl 0))
    (weighted_homogeneous_substitution_diophantine_approximation_bounds_3 (degree_weight_fn d R) (by simp [degree_weight_fn]) hx hF) hj
  have h2 := weighted_homogeneous_coefficient_bound_diophantine_approximation_bounds_3_2 p (index_type_a_diophantine_approximation_bounds_3 R) (complement_weight_fn R) n 0 j (constraint_polynomials_diophantine_approximation_bounds_3 F R (Sum.inl 0))
    (weighted_homogeneous_substitution_diophantine_approximation_bounds_3 (complement_weight_fn R) (by simp [complement_weight_fn]) hx0 hF0) hj
  refine ⟨mem_valuation_set_iff_val_eq.1 h1 a ha, ?_⟩
  have := mem_valuation_set_iff_val_eq.1 h2 a ha
  simpa using this

end Relation

theorem refined_norm_intersection_statement_instance : refined_norm_intersection_statement := by
  classical
  intro p _ n d t R F Q E lam s M τ hd hF is_homogeneous_3 hM h_sum_elim h_tau_ne_zero result_component hQ
  obtain ⟨hb_applied, hg⟩ := Submodule.mem_inf.1 hQ
  obtain ⟨hE, filter_eval_clear_denominator⟩ := Submodule.mem_inf.1 hb_applied
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hw0, hw1, exists_lift_with_decomposition, h_decomp_6⟩ : degree_weight_function_diophantine_approximation_bounds_3 d none = d ∧ degree_weight_function_diophantine_approximation_bounds_3 d (some 0) = 1 ∧ degree_weight_function_diophantine_approximation_bounds_3 d (some 1) = 1 ∧
      degree_weight_function_diophantine_approximation_bounds_3 d (some 2) = d := by simp [degree_weight_function_diophantine_approximation_bounds_3]
  obtain ⟨hm0, hm1, exponential_inverse_for_level_two, m_ge_three⟩ : indicator_some2_or_none none = 1 ∧ indicator_some2_or_none (some 0) = 0 ∧ indicator_some2_or_none (some 1) = 0 ∧
      indicator_some2_or_none (some 2) = 1 := by simp [indicator_some2_or_none]
  obtain ⟨hg0, hg1, hg2, hg3⟩ : indicator_none none = 1 ∧ indicator_none (some 0) = 0 ∧ indicator_none (some 1) = 0 ∧
      indicator_none (some 2) = 0 := by simp [indicator_none]
  have hr0 : (degree_weight_fn d R (Sum.inl 0) : ℝ) = 1 := by simp [degree_weight_fn]
  have hr1 : (degree_weight_fn d R (Sum.inl 1) : ℝ) = 1 := by simp [degree_weight_fn]
  have norm_inv_two_real_le_one : (degree_weight_fn d R (Sum.inl 2) : ℝ) = d := by simp [degree_weight_fn]
  have h_prod_bound_2 : ∀ l, (0 : ℝ) ≤ complement_weight_fn R l := fun l => Nat.cast_nonneg _
  have hx0 : embed_fin3_into_index_type_a R 0 = Sum.inl 0 := rfl
  have hx1 : embed_fin3_into_index_type_a R 1 = Sum.inl 1 := rfl
  have hx2 : embed_fin3_into_index_type_a R 2 = Sum.inl 2 := rfl
  have h_nat_degree_bound_3 : ∀ a ∈ Q.support, ∃ topologically_nilpotent_approx valuation_subring_integral T1 iterated_tower_bounds : ℝ, 0 ≤ topologically_nilpotent_approx ∧ 0 ≤ valuation_subring_integral ∧ 0 ≤ T1 ∧ 0 ≤ iterated_tower_bounds ∧
      E = d * topologically_nilpotent_approx + valuation_subring_integral + T1 + d * iterated_tower_bounds ∧ (t : ℝ) ≤ topologically_nilpotent_approx + iterated_tower_bounds ∧ topologically_nilpotent_approx < 1 ∧
      ∀ ω : Option (Fin 3) → ℝ, field_extension_degree p ω a = ω none * topologically_nilpotent_approx + ω (some 0) * valuation_subring_integral + ω (some 1) * T1 + ω (some 2) * iterated_tower_bounds := by
    intro a ha
    have hT : ∀ ω : Option (Fin 3) → ℝ, _ := fun ω => valuation_expansion_fin3 (p := p) ω a
    have h1 := mem_valuation_set_iff_val_eq.1 hE a ha
    have h2 := mem_closed_superlevel_iff.1 filter_eval_clear_denominator a ha
    have h3 := mem_open_sublevel_iff.1 hg a ha
    rw [hT, hw0, hw1, exists_lift_with_decomposition, h_decomp_6] at h1
    rw [hT, hm0, hm1, exponential_inverse_for_level_two, m_ge_three] at h2
    rw [hT, hg0, hg1, hg2, hg3] at h3
    refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity, by linarith, by linarith,
      by linarith, hT⟩
  have hrel : ∀ (j : ℕ) (hj : j < n) (a : grid_index_type fun _ : index_type_a_diophantine_approximation_bounds_3 R => n),
      a ∈ ((map_homogeneous_poly p n R F (Sum.inl 0)).coeff j).support →
      field_extension_degree p (fun l => (degree_weight_fn d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
        field_extension_degree p (fun l => (complement_weight_fn R l : ℝ)) a = 0 :=
    fun j hj a ha => valuation_degree_bound_diophantine_approximation_bounds_3 hF hj ha
  rw [lift_homogeneous_polynomial_map]
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  ·
    refine aeval_preserves_norm_bound (ω := degree_weight_function_diophantine_approximation_bounds_3 d) ?_ (mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hE a ha).le)
    rintro ⟨⟨_ | i, j⟩, hj⟩
    · refine mem_closed_sublevel_iff.2 fun a ha => ?_
      obtain ⟨h1, h2⟩ := hrel j hj a ha
      have hle := valuation_monotone_weight (ω := 1) (ω' := fun l => (degree_weight_fn d R l : ℝ)) h_prod_bound_2
        (fun l hl => by
          rcases complement_weight_zero_iff hl with rfl | rfl | rfl
          · rw [hr0]; rfl
          · rw [hr1]; rfl
          · rw [norm_inv_two_real_le_one]; exact hd') h2
      rw [h1] at hle
      refine hle.trans (le_of_eq ?_)
      show (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = degree_weight_function_diophantine_approximation_bounds_3 d none * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
      rw [hw0]
      ring
    · refine mem_upper_level_set (mul_le_mul_of_nonneg_right ?_ (weight_positive_graded_ideal_witt_constructions _).le)
      show (1 : ℝ) ≤ degree_weight_function_diophantine_approximation_bounds_3 d (some i)
      have a2 : (1 : ℝ) ≤ degree_weight_function_diophantine_approximation_bounds_3 d (some 2) := by rw [h_decomp_6]; exact hd'
      fin_cases i <;> first | exact hw1.ge | exact exists_lift_with_decomposition.ge | exact a2
  ·
    refine aeval_preserves_norm_bound (ω := fun l => (1 + s) * lam * degree_weight_function_diophantine_approximation_bounds_3 d l - lam * ((1 + s) * d - M) * indicator_some2_or_none l +
      lam * ((1 + s) * d - M) * indicator_none l) ?_ (mem_closed_sublevel_iff.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine mem_closed_sublevel_iff.2 fun a ha => ?_
        obtain ⟨h1, h2⟩ := hrel j hj a ha
        have hle := valuation_monotone_weight (ω := τ) (ω' := fun l => (1 + s) * lam * (degree_weight_fn d R l : ℝ)) h_prod_bound_2
          (fun l hl => by
            rcases complement_weight_zero_iff hl with rfl | rfl | rfl
            · rw [hr0, mul_one]; exact h_sum_elim
            · rw [hr1, mul_one]; exact h_tau_ne_zero
            · rw [norm_inv_two_real_le_one]; nlinarith) h2
        rw [valuation_scalar_mul_diophantine_approximation_bounds_3, h1] at hle
        refine hle.trans (le_of_eq ?_)
        show (1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
          ((1 + s) * lam * degree_weight_function_diophantine_approximation_bounds_3 d none - lam * ((1 + s) * d - M) * indicator_some2_or_none none +
            lam * ((1 + s) * d - M) * indicator_none none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        rw [hw0, hm0, hg0]
        ring
      · refine mem_upper_level_set (mul_le_mul_of_nonneg_right ?_ (weight_positive_graded_ideal_witt_constructions _).le)
        show τ (embed_fin3_into_index_type_a R i) ≤ (1 + s) * lam * degree_weight_function_diophantine_approximation_bounds_3 d (some i) - lam * ((1 + s) * d - M) * indicator_some2_or_none (some i) +
            lam * ((1 + s) * d - M) * indicator_none (some i)
        have index_three : τ (embed_fin3_into_index_type_a R 0) ≤ (1 + s) * lam * degree_weight_function_diophantine_approximation_bounds_3 d (some 0) - lam * ((1 + s) * d - M) * indicator_some2_or_none (some 0) +
            lam * ((1 + s) * d - M) * indicator_none (some 0) := by rw [hx0, hw1, hm1, hg1]; linarith
        have exponential_size_bound : τ (embed_fin3_into_index_type_a R 1) ≤ (1 + s) * lam * degree_weight_function_diophantine_approximation_bounds_3 d (some 1) - lam * ((1 + s) * d - M) * indicator_some2_or_none (some 1) +
            lam * ((1 + s) * d - M) * indicator_none (some 1) := by rw [hx1, exists_lift_with_decomposition, exponential_inverse_for_level_two, hg2]; linarith
        have product_le_exponential : τ (embed_fin3_into_index_type_a R 2) ≤ (1 + s) * lam * degree_weight_function_diophantine_approximation_bounds_3 d (some 2) - lam * ((1 + s) * d - M) * indicator_some2_or_none (some 2) +
            lam * ((1 + s) * d - M) * indicator_none (some 2) := by rw [hx2, h_decomp_6, m_ge_three, hg3]; linarith
        fin_cases i <;> first | exact index_three | exact exponential_size_bound | exact product_le_exponential
    · obtain ⟨topologically_nilpotent_approx, valuation_subring_integral, T1, iterated_tower_bounds, nilpotent_approx_bound, valuation_subring_integral_2, analytic_approx, iterated_tower_bounds_2, q_exists, ht, h1, hT⟩ := h_nat_degree_bound_3 a ha
      rw [hT]
      simp only [hw0, hw1, exists_lift_with_decomposition, h_decomp_6, hm0, hm1, exponential_inverse_for_level_two, m_ge_three, hg0, hg1, hg2, hg3]
      have hc : 0 ≤ lam * ((1 + s) * d - M) := mul_nonneg is_homogeneous_3 (by linarith)
      have norm_inv_two_complex_le_one : 0 ≤ iterated_tower_bounds - ((t : ℝ) - 1) := by linarith
      subst q_exists
      nlinarith [mul_nonneg hc norm_inv_two_complex_le_one]
  ·
    refine aeval_maps_lower_level_set (ω := fun l => indicator_some2_or_none l - indicator_none l) ?_ (mem_closed_superlevel_iff.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine mem_closed_superlevel_iff.2 fun a _ => ?_
        show (indicator_some2_or_none none - indicator_none none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ _
        rw [hm0, hg0, sub_self, zero_mul]
        exact finsupp_nonneg_degree_nonneg (fun l => by unfold indicator_at_two; split_ifs <;> norm_num) a
      · refine mem_lower_level_set (mul_le_mul_of_nonneg_right ?_ (weight_positive_graded_ideal_witt_constructions _).le)
        show indicator_some2_or_none (some i) - indicator_none (some i) ≤ indicator_at_two R (embed_fin3_into_index_type_a R i)
        have c0 : indicator_some2_or_none (some 0) - indicator_none (some 0) ≤ indicator_at_two R (embed_fin3_into_index_type_a R 0) := by rw [hx0, hm1, hg1]; simp [indicator_at_two]
        have c1 : indicator_some2_or_none (some 1) - indicator_none (some 1) ≤ indicator_at_two R (embed_fin3_into_index_type_a R 1) := by rw [hx1, exponential_inverse_for_level_two, hg2]; simp [indicator_at_two]
        have c2 : indicator_some2_or_none (some 2) - indicator_none (some 2) ≤ indicator_at_two R (embed_fin3_into_index_type_a R 2) := by rw [hx2, m_ge_three, hg3]; simp [indicator_at_two]
        fin_cases i <;> first | exact c0 | exact c1 | exact c2
    · obtain ⟨topologically_nilpotent_approx, valuation_subring_integral, T1, iterated_tower_bounds, nilpotent_approx_bound, valuation_subring_integral_2, analytic_approx, iterated_tower_bounds_2, q_exists, ht, h1, hT⟩ := h_nat_degree_bound_3 a ha
      rw [hT]
      simp only [hm0, hm1, exponential_inverse_for_level_two, m_ge_three, hg0, hg1, hg2, hg3]
      linarith

end bounded_height_framework.diophantine_approximation_bounds_2
