import Proofs.witt_vector_factorization_2
import Proofs.graded_ideal_witt_constructions
import Proofs.witt_vector_evaluation_3
import Auxiliary.witt_teichmuller_twist

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section ideal_from_witt_vector_evaluation
variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (computable_with_exp_bound K dep)}

omit [Fact p.Prime] in
theorem norm_of_single (v : tree_node_tree_pullback_submodule dep) :
    field_extension_degree p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [field_extension_degree, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, monomial_weight]

theorem one_in_witt_ideal_ball {t : ℝ} (ht : t ≤ 0) : (1 : computable_with_exp_bound K dep) ∈ ideal_from_witt_vector_evaluation p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [mem_closed_superlevel_iff]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h)])
  subst h0
  simpa [field_extension_degree] using ht

theorem all_elements_in_unit_ball_for_nonpositive_t {t : ℝ} (ht : t ≤ 0) (Q : computable_with_exp_bound K dep) : Q ∈ ideal_from_witt_vector_evaluation p K dep n f t := by
  simpa using (ideal_from_witt_vector_evaluation p K dep n f t).mul_mem_left Q (one_in_witt_ideal_ball ht)

theorem unit_ball_antitone {s t : ℝ} (h : s ≤ t) : ideal_from_witt_vector_evaluation p K dep n f t ≤ ideal_from_witt_vector_evaluation p K dep n f s := by
  unfold ideal_from_witt_vector_evaluation
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [mem_closed_superlevel_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)

theorem unit_ball_submultiplicative (s t : ℝ) :
    ideal_from_witt_vector_evaluation p K dep n f s * ideal_from_witt_vector_evaluation p K dep n f t ≤ ideal_from_witt_vector_evaluation p K dep n f (s + t) := by
  unfold ideal_from_witt_vector_evaluation
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, mul_mem_valuation_set_graded_ideal_witt_constructions_3 hA hB, by simp⟩

theorem coeff_in_scaled_ball {j : ℕ} (hj : j < n) :
    f.coeff j ∈ ideal_from_witt_vector_evaluation p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : tree_node_tree_pullback_submodule (fun _ : Unit => n)) : computable_with_exp_bound K (fun _ : Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact ev_witt_X_is_coeff _ _⟩)
  rw [mem_closed_superlevel_iff]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (norm_of_single (p := p) (dep := fun _ : Unit => n)
      (⟨((), j), hj⟩ : tree_node_tree_pullback_submodule (fun _ : Unit => n))).ge

variable (p K dep n f) in
def filtered_subgroup_diophantine_approximation_bounds_3 (t : ℝ) : AddSubgroup (computable_with_exp_bound (computable_with_exp_bound K dep) dep) where
  carrier := {G | ∀ J : grid_index_type dep, G.coeff J ∈ ideal_from_witt_vector_evaluation p K dep n f (t - field_extension_degree p 1 J)}
  zero_mem' := by
    intro J
    rw [show (0 : computable_with_exp_bound (computable_with_exp_bound K dep) dep).coeff J = 0 from map_zero (lcoeff (computable_with_exp_bound K dep) J)]
    exact zero_mem _
  add_mem' := by
    intro G H hG hH J
    rw [show (G + H).coeff J = G.coeff J + H.coeff J from map_add (lcoeff (computable_with_exp_bound K dep) J) G H]
    exact add_mem (hG J) (hH J)
  neg_mem' := by
    intro G hG J
    rw [show (-G).coeff J = -G.coeff J from map_neg (lcoeff (computable_with_exp_bound K dep) J) G]
    exact neg_mem (hG J)

theorem ball_membership_iff_coefficients {t : ℝ} {G : computable_with_exp_bound (computable_with_exp_bound K dep) dep} :
    G ∈ filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f t ↔ ∀ J : grid_index_type dep, G.coeff J ∈ ideal_from_witt_vector_evaluation p K dep n f (t - field_extension_degree p 1 J) :=
        Iff.rfl

theorem nonpositive_t_in_ball {t : ℝ} (ht : t ≤ 0)
    (G : computable_with_exp_bound (computable_with_exp_bound K dep) dep) : G ∈ filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f t :=
  ball_membership_iff_coefficients.2 fun J => all_elements_in_unit_ball_for_nonpositive_t
    (by linarith [finsupp_nonneg_degree_nonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _

theorem filtered_subgroup_antitone {s t : ℝ} (h : s ≤ t) : filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f t ≤ filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f s :=
  fun _ hG => ball_membership_iff_coefficients.2 fun J => unit_ball_antitone (by linarith) (ball_membership_iff_coefficients.1 hG J)

theorem filtered_subgroup_mul {s t : ℝ} {G H : computable_with_exp_bound (computable_with_exp_bound K dep) dep} (hG : G ∈ filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f s)
    (hH : H ∈ filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f t) : G * H ∈ filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f (s + t) := by
  classical
  rw [ball_membership_iff_coefficients]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have left_kernel_of_one_minus_eps : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - field_extension_degree p 1 J = (s - field_extension_degree p 1 x.1) + (t - field_extension_degree p 1 x.2) := by
    rw [← left_kernel_of_one_minus_eps, weighted_sum_additive_in_finsupp]
    ring
  rw [hd]
  exact unit_ball_submultiplicative _ _ (Ideal.mul_mem_mul (ball_membership_iff_coefficients.1 hG x.1) (ball_membership_iff_coefficients.1 hH x.2))

theorem filtered_subgroup_pow {t : ℝ} {G : computable_with_exp_bound (computable_with_exp_bound K dep) dep} (hG : G ∈ filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f t) (k : ℕ) :
    G ^ k ∈ filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f (k * t) := by
  induction k with
  | zero => exact nonpositive_t_in_ball (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := filtered_subgroup_mul ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]

theorem filtered_subgroup_finset_prod {σ : Type} (s : Finset σ) (g : σ → computable_with_exp_bound (computable_with_exp_bound K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ filtered_subgroup_diophantine_approximation_bounds_3 p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact nonpositive_t_in_ball (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact filtered_subgroup_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end ideal_from_witt_vector_evaluation

section linear
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}

variable (p n α β) in
def filtration_from_ball : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n)) where
  F x := filtered_subgroup_diophantine_approximation_bounds_3 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β) (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := nonpositive_t_in_ball (by simp) _
  mul := by
    intro x y a b ha hb
    have h := filtered_subgroup_mul ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n = -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p /
        (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ filtered_subgroup_diophantine_approximation_bounds_3 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β)
        (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h

theorem filtration_at_power_evaluates_to_ball (j : ℕ) : (filtration_from_ball p n α β).F (-1 * (p : ℤ) ^ j) =
    filtered_subgroup_diophantine_approximation_bounds_3 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change filtered_subgroup_diophantine_approximation_bounds_3 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β)
      (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring

theorem ramification_hom_versenius_zero (m : ℕ) (a : WittVector p (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_ball p n α β) 0 m a :=
  fun _ _ => nonpositive_t_in_ball (by simp) _

theorem ramification_hom_vyce_frobenius (m : ℕ) (l : Fin 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_ball p n α β) (-1) m (teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) l) := by
  intro j _
  rw [filtration_at_power_evaluates_to_ball]
  by_cases hj : j < n
  · have hc : (teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) l).coeff j =
        (X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule (const_dep_two n)) : computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n)) := by
      simp [teichm_ller_lift, const_dep_two, hj]
    rw [hc, ball_membership_iff_coefficients]
    intro J
    erw [coeff_X']
    split_ifs with left_kernel_of_one_minus_eps
    · subst left_kernel_of_one_minus_eps
      exact one_in_witt_ideal_ball (sub_nonpos.2
        (norm_of_single (p := p) (dep := const_dep_two n) (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule (const_dep_two n))).ge)
    · exact zero_mem _
  · have hc : (teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) l).coeff j = 0 := by
      simp [teichm_ller_lift, const_dep_two, hj]
    rw [hc]
    exact zero_mem _

theorem ramification_hom_map_teichmuller {m : ℕ} (hm : m < n) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_ball p n α β) (-1) m
      (WittVector.map (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))
        (witt_vector_pair_product p n α β)) := by
  intro j hj
  rw [filtration_at_power_evaluates_to_ball, WittVector.map_coeff, ball_membership_iff_coefficients]
  intro J
  rw [coeff_C]
  split_ifs with left_kernel_of_one_minus_eps
  · subst left_kernel_of_one_minus_eps
    rw [show field_extension_degree p 1 (0 : grid_index_type (const_dep_two n)) = 0 by simp [field_extension_degree], sub_zero]
    exact coeff_in_scaled_ball (hj.trans_lt hm)
  · exact zero_mem _

theorem coeff_in_filtration_ball {j : ℕ} (hj : j < n) :
    frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((witt_vector_pair_product p n α β).coeff j) ∈
      filtered_subgroup_diophantine_approximation_bounds_3 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      WittVector.map (frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
        computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))
        (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))) γ) =
      WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα' : ∀ γ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      WittVector.map (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))
        (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))) γ) =
      WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
        computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))
        (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l)) =
      WittVector.truncate n
        (WittVector.map
            (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))
          (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) + teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) l) :=
    fun l => truncate_map_ev_teichmuller (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := const_dep_two n)
      (witt_vector_family.map (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))
        (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) + teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))) l
  have key : WittVector.truncate n
      (WittVector.map (frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
        computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n)) (witt_vector_pair_product p n α β)) =
      WittVector.truncate n
        (WittVector.map
            (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))
          (witt_vector_pair_product p n α β) +
        (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))) α *
            teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) 0 +
          WittVector.map
              (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))) β *
            teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) 1)) := by
    simp only [witt_vector_pair_product, map_add, map_mul, hα, hα', ht]
    ring
  have hc : frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((witt_vector_pair_product p n α β).coeff j) =
      (WittVector.map (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))
          (witt_vector_pair_product p n α β) +
        (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))) α *
            teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) 0 +
          WittVector.map
              (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))) β *
            teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : valuation_weight_filtration.coeff_in_filter_scaled (filtration_from_ball p n α β) (-1) j
      (WittVector.map (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →+* computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))
          (witt_vector_pair_product p n α β) +
        (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))) α *
            teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) 0 +
          WittVector.map
              (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n))) β *
            teichm_ller_lift p (const_dep_two n) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) 1)) :=
    (ramification_hom_map_teichmuller hj).add ((((ramification_hom_versenius_zero j _).mul (ramification_hom_vyce_frobenius j 0)).add
      ((ramification_hom_versenius_zero j _).mul (ramification_hom_vyce_frobenius j 1))).approx_eq_gamma (by norm_num))
  have h := hI j le_rfl
  rw [filtration_at_power_evaluates_to_ball] at h
  rw [hc]
  exact h

theorem evaluation_preserves_filtration_diophantine_approximation_bounds_3 {ν : ℝ} {A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n)}
    (hA : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Unit => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ν) :
    frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                          (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (fun _ => witt_vector_pair_product p n α β) A) ∈
      filtered_subgroup_diophantine_approximation_bounds_3 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β) ν := by
  rw [mem_closed_superlevel_iff] at hA
  have h_nat_degree_bound : ∀ a ∈ A.support, frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (fun _ => witt_vector_pair_product p n α β) (monomial a (A.coeff a))) ∈
        filtered_subgroup_diophantine_approximation_bounds_3 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β) ν := by
    intro a ha
    have H_product_rule := filtered_subgroup_finset_prod (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := const_dep_two n) (n := n)
      (f := witt_vector_pair_product p n α β) a.support
      (fun v => frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((witt_vector_pair_product p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => filtered_subgroup_pow (coeff_in_filtration_ball v.2) _)
    have total_coeff_degree : field_extension_degree p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, monomial_weight]
    have heq : frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (fun _ => witt_vector_pair_product p n α β) (monomial a (A.coeff a))) =
        algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (const_dep_two n)) (A.coeff a) *
          ∏ v ∈ a.support, frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((witt_vector_pair_product p n α β).coeff v.1.2) ^ a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine filtered_subgroup_antitone ?_ (filtered_subgroup_mul (nonpositive_t_in_ball (t := 0) le_rfl _) H_product_rule)
    rw [zero_add, ← total_coeff_degree]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ h_nat_degree_bound
end linear

theorem derivative_ideal_shift_main : derivative_ideal_shift := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Q ∈
      filtered_subgroup_diophantine_approximation_bounds_3 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β) ν := by
    unfold ideal_from_witt_vector_evaluation at hQ
    refine Submodule.span_induction
      (p := fun x _ => frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x ∈
        filtered_subgroup_diophantine_approximation_bounds_3 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact evaluation_preserves_filtration_diophantine_approximation_bounds_3 hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := filtered_subgroup_mul
          (nonpositive_t_in_ball (t := 0) le_rfl (frobenius_composition p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r)) hx
      rwa [zero_add] at h
  rw [D_eq_coeff]
  exact unit_ball_antitone (by linarith) (ball_membership_iff_coefficients.1 hcop I)

end multivariate_polynomial_homogeneous.liouville_witt_cardinality

end
