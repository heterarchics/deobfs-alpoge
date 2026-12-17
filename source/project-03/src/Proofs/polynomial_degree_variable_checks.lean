module
public import Proofs.polynomial_reduction_system

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

private theorem list_choice_exists_gaussian_theta_transformations {α β : Type} (P : α → β → Prop) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, P a b) →
      ∃ M : List β, M.length = l.length ∧ ∀ x ∈ l.zip M, P x.1 x.2
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨M, hM, hP⟩ := list_choice_exists_gaussian_theta_transformations P l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: M, by simp [hM], ?_⟩
    intro x hx
    rw [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb
    · exact hP x hx

private theorem evaluation_split_additivity {n : ℕ}
    (bound_add_diophantine_approximation_bounds_7 : ∀ p q : sparse_poly_ops, (sparse_poly_ops.add p q).mv_to_poly_equiv n = p.mv_to_poly_equiv n + q.mv_to_poly_equiv n)
    (homogeneous_submodule_as_span : ∀ l : List (sparse_poly_ops × sparse_poly_ops),
      (sparse_poly_ops.sparse_poly_sum_products l).mv_to_poly_equiv n = (l.map fun x => x.1.mv_to_poly_equiv n * x.2.mv_to_poly_equiv n).sum)
    (cs l₁ l₂ : List sparse_poly_ops) (h : cs.length = l₁.length + l₂.length) :
    (sparse_poly_ops.add (sparse_poly_ops.sparse_poly_sum_products ((cs.take l₁.length).zip l₁))
        (sparse_poly_ops.sparse_poly_sum_products ((cs.drop l₁.length).zip l₂))).mv_to_poly_equiv n =
      (sparse_poly_ops.sparse_poly_sum_products (cs.zip (l₁ ++ l₂))).mv_to_poly_equiv n := by
  have hz :
      cs.zip (l₁ ++ l₂) = (cs.take l₁.length).zip l₁ ++ (cs.drop l₁.length).zip l₂ := by
    conv_lhs => rw [← List.take_append_drop l₁.length cs]
    exact List.zip_append (by simp [h])
  rw [bound_add_diophantine_approximation_bounds_7, homogeneous_submodule_as_span, homogeneous_submodule_as_span, homogeneous_submodule_as_span, hz, List.map_append, List.sum_append]

private theorem variable_check_on_support {m : ℕ} {f : MvPolynomial (Fin m) ℤ} {c : sparse_poly_ops}
    (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin m, t.1.getD i 0 = e i) (ok : ℕ → Bool)
    (h_theta_param : ∀ v ∈ f.vars, ok v = true) : sparse_poly_ops.supported_on m ok c = true := by
  simp only [sparse_poly_ops.supported_on, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  intro t ht i hi
  obtain ⟨e, he, hte⟩ := hc t ht
  by_cases h0 : e ⟨i, hi⟩ = 0
  · exact Or.inr ((hte ⟨i, hi⟩).trans h0)
  · exact Or.inl (h_theta_param ⟨i, hi⟩
      ((mem_vars_iff_mem_support _).2 ⟨e, he, Finsupp.mem_support_iff.2 h0⟩))

private theorem degree_bound_from_degree_of {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℤ}
    {c : sparse_poly_ops} (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin (n + 1), t.1.getD i 0 = e i)
    (hd : f.degreeOf (Fin.last n) < d) : ∀ t ∈ c, t.1.getD n 0 < d := by
  intro t ht
  obtain ⟨e, he, hte⟩ := hc t ht
  have h := hte (Fin.last n)
  rw [Fin.val_last] at h
  rw [h]
  exact lt_of_le_of_lt (monomial_le_degreeOf _ he) hd

private theorem membership_check_others {n : ℕ} (s : reduction_data_gaussian_theta_transformations n) (sc : system_state)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (boolean_component_weight : s.is_main_variable_polynomial_reduction_system v) :
    sc.is_extra_variable n v = true := by
  obtain ⟨hl, ho⟩ := boolean_component_weight
  have v_none_eq_x : (v : ℕ) ≠ n := fun h => hl (Fin.ext (by simp [h]))
  have hvo : (v : ℕ) ∉ sc.others := by
    rw [hs]
    simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]
    intro x hx hxv
    exact ho x hx (Fin.ext (by simp [hxv]))
  simp [system_state.is_extra_variable, v_none_eq_x, hvo]

private theorem membership_check_with_last_variable {n : ℕ} (s : reduction_data_gaussian_theta_transformations n) (sc : system_state)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (boolean_component_weight : s.is_secondary_variable v) :
    (sc.is_extra_variable n v || v == n) = true := by
  by_cases v_eval_ratio_eq : v = Fin.last n
  · subst v_eval_ratio_eq
    simp
  · rw [Bool.or_eq_true]
    exact Or.inl (membership_check_others s sc hs v ⟨v_eval_ratio_eq, boolean_component_weight⟩)

theorem implication_chain_four_result : implication_chain_four_gaussian_theta_transformations := by
  intro h_hom_props bounded_integer_matrix_span h_analytic_at_6 n ρ opaque_composition_as_main_hypothesis hI
  obtain ⟨h_entropy_bound, derivation_comb_zero⟩ := bounded_integer_matrix_span h_hom_props
  obtain ⟨bound_add_diophantine_approximation_bounds_7, hsub, hmul, house_pow_le_pow_house, -, h_homogeneous_2, hpd, diophantine_last, h_diag_approx, homogeneous_submodule_as_span, h_sum_bound_17, -, -, -⟩ := h_hom_props
  rw [List.map_append] at hI
  obtain ⟨s, Δ, hF, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨q₃, hq3_2⟩, ⟨nonvanishing_coeff, pair_component⟩, hmem, ⟨N, hcov⟩,
      hnot⟩ :=
    h_analytic_at_6 n (ρ.map (sparse_poly_ops.mv_to_poly_equiv n)) (opaque_composition_as_main_hypothesis.map (sparse_poly_ops.mv_to_poly_equiv n)) hI
  obtain ⟨total_coeff_degree, hlv, hrv, hrd, h_forall_k_j, norm_sq_le_bound, h_etale_chart, h_bezout⟩ := hF
  choose code h_code_2 h_code using h_entropy_bound
  have hls : ∀ p : sparse_poly_ops, (sparse_poly_ops.expand_truncated n (List.ofFn s.linear_form_to_mv_polynomial) p).mv_to_poly_equiv n =
      aeval_substitution s.linear_form_to_mv_polynomial (p.mv_to_poly_equiv (n + 1)) := by
    intro p
    rw [diophantine_last n _ p (List.length_ofFn ..)]
    simp [aeval_substitution]
  have hG : (sparse_poly_ops.add (sparse_poly_ops.mul (code (n + 1) s.leading)
      (sparse_poly_ops.pow (sparse_poly_ops.block_to_move n) s.degree)) (code (n + 1) s.remainder)).mv_to_poly_equiv (n + 1) =
      s.evaluate_polynomial := by
    rw [bound_add_diophantine_approximation_bounds_7, hmul, house_pow_le_pow_house, h_homogeneous_2 (n + 1) n n.lt_succ_self, h_code_2, h_code_2]
    rfl
  obtain ⟨E, hE⟩ : ∃ E : List sparse_poly_ops,
      E = sparse_poly_ops.add (sparse_poly_ops.mul (code (n + 1) s.leading)
        (sparse_poly_ops.pow (sparse_poly_ops.block_to_move n) s.degree)) (code (n + 1) s.remainder) ::
        ((s.others.toList.map Fin.val).zip
          (s.others.toList.map fun x => code (n + 1) (s.cramer_vector x))).map
          fun x => sparse_poly_ops.sub_2 (sparse_poly_ops.mul (code (n + 1) s.denominator) (sparse_poly_ops.block_to_move x.1))
            x.2 := ⟨_, rfl⟩
  have h_field_range : E.map (sparse_poly_ops.mv_to_poly_equiv (n + 1)) =
      s.evaluate_polynomial :: s.others.toList.map s.side_polynomial := by
    rw [hE, List.map_cons, hG, List.zip_map', List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, hsub, hmul, h_homogeneous_2 (n + 1) x (Nat.lt_succ_of_lt x.isLt), h_code_2,
      reduction_data_gaussian_theta_transformations.side_polynomial]
    rfl
  have h_deformation : Ideal.span s.equations = Ideal.ofList (E.map (sparse_poly_ops.mv_to_poly_equiv (n + 1))) := by
    rw [h_field_range]
    congr 1
    ext p
    simp [reduction_data_gaussian_theta_transformations.equations]
  have h_eval_in_a_2 : ∀ e ∈ E, e.mv_to_poly_equiv (n + 1) ∈ s.equations := by
    intro e he
    have h : e.mv_to_poly_equiv (n + 1) ∈ E.map (sparse_poly_ops.mv_to_poly_equiv (n + 1)) := List.mem_map_of_mem he
    rw [h_field_range] at h
    simpa [reduction_data_gaussian_theta_transformations.equations] using h
  obtain ⟨M, rho_edge_bound, hM⟩ := list_choice_exists_gaussian_theta_transformations (fun (f : sparse_poly_ops) (cs : List sparse_poly_ops) =>
      cs.length = E.length ∧
        (sparse_poly_ops.sparse_poly_sum_products (cs.zip E)).mv_to_poly_equiv (n + 1) =
          (sparse_poly_ops.mul (code (n + 1) Δ) f).mv_to_poly_equiv (n + 1))
      (ρ.map (sparse_poly_ops.trunc n)) (by
        intro f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        refine derivation_comb_zero (n + 1) E _ ?_
        rw [← h_deformation, hmul, h_code_2, h_diag_approx]
        exact hmem _ (List.mem_map_of_mem hg))
  obtain ⟨type_c, h_span_ideal, hC⟩ := list_choice_exists_gaussian_theta_transformations
      (fun (e : sparse_poly_ops) (cf : List sparse_poly_ops × List sparse_poly_ops) =>
        cf.1.length = ρ.length ∧ cf.2.length = opaque_composition_as_main_hypothesis.length ∧
          (sparse_poly_ops.mul (sparse_poly_ops.pow (sparse_poly_ops.expand_truncated n (List.ofFn s.linear_form_to_mv_polynomial)
              (code (n + 1) Δ)) N)
            (sparse_poly_ops.pow (sparse_poly_ops.expand_truncated n (List.ofFn s.linear_form_to_mv_polynomial) e) N)).mv_to_poly_equiv n =
          (sparse_poly_ops.add (sparse_poly_ops.sparse_poly_sum_products (cf.1.zip ρ))
            (sparse_poly_ops.sparse_poly_sum_products (cf.2.zip opaque_composition_as_main_hypothesis))).mv_to_poly_equiv n)
      E (by
        intro e he
        obtain ⟨cs, hcs, h_composition_result⟩ := derivation_comb_zero n (ρ ++ opaque_composition_as_main_hypothesis)
          ((sparse_poly_ops.mul (sparse_poly_ops.pow (sparse_poly_ops.expand_truncated n (List.ofFn s.linear_form_to_mv_polynomial)
              (code (n + 1) Δ)) N)
            (sparse_poly_ops.pow (sparse_poly_ops.expand_truncated n (List.ofFn s.linear_form_to_mv_polynomial) e) N)).mv_to_poly_equiv n) (by
            rw [hmul, house_pow_le_pow_house, house_pow_le_pow_house, hls, hls, h_code_2, List.map_append]
            exact hcov _ (h_eval_in_a_2 e he))
        rw [List.length_append] at hcs
        refine ⟨(cs.take ρ.length, cs.drop ρ.length), by simp [hcs], by simp [hcs], ?_⟩
        rw [evaluation_split_additivity (bound_add_diophantine_approximation_bounds_7 n) (homogeneous_submodule_as_span n) cs ρ opaque_composition_as_main_hypothesis hcs, h_composition_result])
  obtain ⟨sc, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ : ∃ sc : system_state, sc = ⟨List.ofFn s.linear_form_to_mv_polynomial,
      s.others.toList.map Fin.val, s.degree, code (n + 1) s.leading, code (n + 1) s.remainder,
      code (n + 1) s.denominator, s.others.toList.map fun x => code (n + 1) (s.cramer_vector x),
      code (n + 1) Δ, code (n + 1) s.discriminant,
      (code (n + 1) s.bezout_coeff_a_bezout_coefficients_and_padic_valuation, code (n + 1) s.bezout_coeff_b_bezout_coefficients_and_padic_valuation),
      (code (n + 1) q₁, code (n + 1) q₂, code (n + 1) q₃, code (n + 1) nonvanishing_coeff), M, N, type_c⟩ :=
    ⟨_, rfl⟩
  have equations_eq_e : sc.equations n = E := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hE]
    rfl
  have h_eval_poly_equiv : (sc.evaluate_polynomial n).mv_to_poly_equiv (n + 1) = s.evaluate_polynomial := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    exact hG
  refine ⟨sc, ?_, ?_⟩
  swap
  · rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    change (sparse_poly_ops.expand_truncated n (List.ofFn s.linear_form_to_mv_polynomial) (code (n + 1) Δ)).mv_to_poly_equiv n ∉ _
    rw [hls, h_code_2, List.map_append]
    exact hnot
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at equations_eq_e h_eval_poly_equiv ⊢
  simp only [system_state.check, equations_eq_e, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  refine ⟨List.length_ofFn .., List.Nodup.map Fin.val_injective (Finset.nodup_toList _), ?_,
    total_coeff_degree, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [rho_edge_bound, List.length_map], ?_,
    h_span_ideal, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_true y.isLt
  · exact variable_check_on_support (h_code _ _) _ fun v boolean_component_weight =>
      membership_check_others s _ rfl v (hlv v boolean_component_weight)
  · exact variable_check_on_support (h_code _ _) _ fun v boolean_component_weight =>
      membership_check_with_last_variable s _ rfl v (hrv v boolean_component_weight)
  · rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true (degree_bound_from_degree_of (h_code _ _) hrd t ht)
  · exact variable_check_on_support (h_code _ _) _ fun v boolean_component_weight =>
      membership_check_others s _ rfl v (h_forall_k_j v boolean_component_weight)
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact variable_check_on_support (h_code _ _) _ fun v boolean_component_weight =>
      membership_check_with_last_variable s _ rfl v (norm_sq_le_bound x (Finset.mem_toList.1 hx) v boolean_component_weight)
  · exact variable_check_on_support (h_code _ _) _ fun v boolean_component_weight =>
      membership_check_others s _ rfl v (h_etale_chart v boolean_component_weight)
  · rw [h_sum_bound_17, bound_add_diophantine_approximation_bounds_7, hmul, hmul, hpd (n + 1) n n.lt_succ_self, h_eval_poly_equiv, h_code_2, h_code_2, h_code_2]
    exact h_bezout
  · rw [h_sum_bound_17, hmul, h_code_2, h_code_2, h_code_2]
    exact hq₁.symm
  · rw [h_sum_bound_17, hmul, h_code_2, h_code_2, h_code_2]
    exact hq₂.symm
  · rw [h_sum_bound_17, hmul, h_code_2, h_code_2, h_code_2]
    exact hq3_2.symm
  · rw [h_sum_bound_17, hmul, hmul, house_pow_le_pow_house, hpd (n + 1) n n.lt_succ_self, h_eval_poly_equiv, h_code_2, h_code_2, h_code_2,
      List.length_map, Finset.length_toList]
    exact pair_component.symm
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2⟩ := hM x hx
    rw [Bool.and_eq_true, beq_iff_eq, h_sum_bound_17]
    exact ⟨h1, h2.symm⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hC x hx
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨h1, h2⟩, (h_sum_bound_17 _ _ _).2 h3⟩

end bounded_height_framework.gaussian_theta_transformations
