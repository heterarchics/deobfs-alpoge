module
public import Proofs.sparse_poly_ops
public import Proofs.computable_list_operations

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open sparse_poly_ops computable_list_operations

private theorem primrec_witt_component : Primrec system_state.system_state_equiv_tuple :=
  Primrec.of_equiv (e := system_state.system_state_equiv_tuple)

private theorem primrec_snd_snd_projection : Primrec fun s : system_state => (system_state.system_state_equiv_tuple s).2.2 :=
  Primrec.snd.comp (Primrec.snd.comp primrec_witt_component)

private theorem primrec_gaussian_theta_transformations_4 : Primrec system_state.quadratic_form_variable :=
  (Primrec.fst.comp primrec_witt_component).of_eq fun _ => rfl

private theorem primrec_others : Primrec system_state.others :=
  (Primrec.fst.comp (Primrec.snd.comp primrec_witt_component)).of_eq fun _ => rfl

private theorem primrec_degree : Primrec system_state.degree :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_snd_snd_projection))).of_eq fun _ => rfl

private theorem primrec_quadratic_leading_coeff : Primrec system_state.leading :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_prod_snd.comp (primrec_snd_snd_projection)))).of_eq fun _ => rfl

private theorem primrec_quadratic_remainder : Primrec system_state.remainder :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_snd_snd_projection))))).of_eq fun _ => rfl

private theorem primrec_quadratic_denominator : Primrec system_state.denominator :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_snd_snd_projection)))))).of_eq fun _ => rfl

private theorem primrec_quadratic_opaque_field : Primrec system_state.simple_implication_b :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_snd_snd_projection))))))).of_eq fun _ => rfl

private theorem primrec_quadratic_delta : Primrec system_state.delta :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_snd_snd_projection)))))))).of_eq fun _ => rfl

private theorem primrec_quadratic_discriminant : Primrec system_state.discriminant :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_snd_snd_projection))))))))).of_eq fun _ => rfl

private theorem primrec_quadratic_opaque_field2 : Primrec system_state.bezout_identity_for_norm_derivative :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_snd_snd_projection)))))))))).of_eq fun _ => rfl

private theorem primrec_quadratic_opaque_field3 : Primrec system_state.intermediate_field_of_rat_func :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_snd_snd_projection))))))))))).of_eq fun _ => rfl

private theorem primrec_quadratic_membership : Primrec system_state.membership :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_snd_snd_projection)))))))))))).of_eq fun _ => rfl

private theorem primrec_quadratic_opaque_field4 : Primrec system_state.n_state :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_fst.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_snd_snd_projection))))))))))))).of_eq fun _ => rfl

private theorem primrec_quadratic_cover : Primrec system_state.cover :=
  ((primrec_id_same_encoding _ _ fun _ => rfl).comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_prod_snd.comp (primrec_prod_snd.comp
    (primrec_prod_snd.comp (primrec_snd_snd_projection))))))))))))).of_eq fun _ => rfl

private theorem quadratic_eq_contains (n : ℕ) (s : system_state) :
    s.is_extra_variable n = fun i => !((n :: s.others).contains i) := by
  funext i
  by_cases hi : i = n <;> simp [system_state.is_extra_variable, hi]

private theorem quadratic_or_eq_filter (n : ℕ) (s : system_state) :
    (fun i => s.is_extra_variable n i || i == n) =
      fun i => !((s.others.filter fun a => decide (¬ a = n)).contains i) := by
  funext i
  rw [Bool.eq_iff_iff]
  by_cases hi : i = n
  · subst hi
    simp [system_state.is_extra_variable]
  · simp [system_state.is_extra_variable, hi]

private theorem computable_with (h : polynomial_computability) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → system_state} {F : α → sparse_poly_ops} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => supported_on (N a + 1) ((S a).is_extra_variable (N a)) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    ((Primrec.list_cons.to_comp.comp hN
    (primrec_others.to_comp.comp hS)).pair hF))).of_eq fun a => ?_
  simp only [quadratic_eq_contains]

private theorem computable_with_or (h : polynomial_computability) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → system_state} {F : α → sparse_poly_ops} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => supported_on (N a + 1) (fun i => (S a).is_extra_variable (N a) i || i == N a) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  have h_filter_eq : Computable fun a => (S a).others.filter fun b => decide (¬ b = N a) :=
    (PrimrecRel.listFilter Primrec.eq.not).to_comp.comp (primrec_others.to_comp.comp hS) hN
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    (h_filter_eq.pair hF))).of_eq fun a => ?_
  simp only [quadratic_or_eq_filter]

private theorem computable_quadratic (h : polynomial_computability) :
    Computable fun p : ℕ × system_state => p.2.evaluate_polynomial p.1 := by
  obtain ⟨height_sum_bound_root_of_unity_height, -, hmul, house_pow_le_pow_house, -, h_homogeneous_2, -⟩ := h
  exact height_sum_bound_root_of_unity_height.comp (hmul.comp (primrec_quadratic_leading_coeff.to_comp.comp Computable.snd)
    (house_pow_le_pow_house.comp (h_homogeneous_2.comp Computable.fst) (primrec_degree.to_comp.comp Computable.snd)))
    (primrec_quadratic_remainder.to_comp.comp Computable.snd)

private theorem computable_equations (h : polynomial_computability) :
    Computable fun p : ℕ × system_state => p.2.equations p.1 := by
  have hG := computable_quadratic h
  obtain ⟨height_sum_bound_root_of_unity_height, hneg, hmul, -, -, h_homogeneous_2, -⟩ := h
  have hg : Computable₂ fun (p : ℕ × system_state) (x : ℕ × sparse_poly_ops) =>
      sub_2 (mul p.2.denominator (G_base_variable x.1)) x.2 :=
    height_sum_bound_root_of_unity_height.comp (hmul.comp (primrec_quadratic_denominator.to_comp.comp (Computable.snd.comp Computable.fst))
      (h_homogeneous_2.comp (Computable.fst.comp Computable.snd)))
      (hneg.comp (Computable.snd.comp Computable.snd))
  exact Primrec.list_cons.to_comp.comp hG (computable_list_map_computable_list_operations
    (primrec_list_zip_computable_list_operations.to_comp.comp (primrec_others.to_comp.comp Computable.snd)
      (primrec_quadratic_opaque_field.to_comp.comp Computable.snd)) hg)

private theorem computable_polynomial_validity_check (h : polynomial_computability) :
    Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops =>
      (x.2.1.quadratic_form_variable.length == x.1 && decide x.2.1.others.Nodup &&
        x.2.1.others.all (· < x.1) && decide (0 < x.2.1.degree) &&
        x.2.1.simple_implication_b.length == x.2.1.others.length &&
        supported_on (x.1 + 1) (x.2.1.is_extra_variable x.1) x.2.1.leading &&
        supported_on (x.1 + 1) (fun i => x.2.1.is_extra_variable x.1 i || i == x.1) x.2.1.remainder &&
        x.2.1.remainder.all (fun t => t.1.getD x.1 0 < x.2.1.degree) &&
        supported_on (x.1 + 1) (x.2.1.is_extra_variable x.1) x.2.1.denominator &&
        x.2.1.simple_implication_b.all (supported_on (x.1 + 1) fun i => x.2.1.is_extra_variable x.1 i || i == x.1) &&
        supported_on (x.1 + 1) (x.2.1.is_extra_variable x.1) x.2.1.discriminant) := by
  have hn : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.2.1 :=
    Computable.fst.comp Computable.snd
  refine computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and
    (computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_gaussian_theta_transformations_4.to_comp.comp hs)) hn
  · exact computable_nodup_decide.comp (primrec_others.to_comp.comp hs)
  · exact computable_list_all_computable_list_operations
      (p := fun (x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops) (i : ℕ) => decide (i < x.1))
      (primrec_others.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp Computable.snd (hn.comp Computable.fst))
  · exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (primrec_degree.to_comp.comp hs)
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_quadratic_opaque_field.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp (primrec_others.to_comp.comp hs))
  · exact computable_with h hn hs (primrec_quadratic_leading_coeff.to_comp.comp hs)
  · exact computable_with_or h hn hs (primrec_quadratic_remainder.to_comp.comp hs)
  · exact computable_list_all_computable_list_operations (p := fun (x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops)
        (t : List ℕ × ℤ) => decide (t.1.getD x.1 0 < x.2.1.degree))
      (primrec_quadratic_remainder.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp
        (Computable.fst.comp Computable.snd) (hn.comp Computable.fst))
        (primrec_degree.to_comp.comp (hs.comp Computable.fst)))
  · exact computable_with h hn hs (primrec_quadratic_denominator.to_comp.comp hs)
  · exact computable_list_all_computable_list_operations (primrec_quadratic_opaque_field.to_comp.comp hs)
      (computable_with_or h (hn.comp Computable.fst) (hs.comp Computable.fst)
        Computable.snd)
  · exact computable_with h hn hs (primrec_quadratic_discriminant.to_comp.comp hs)

private theorem computable_delta_relations (h : polynomial_computability) :
    Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops =>
      (equal_on_prefix (x.1 + 1) (add (mul x.2.1.bezout_identity_for_norm_derivative.1 (x.2.1.evaluate_polynomial x.1))
          (mul x.2.1.bezout_identity_for_norm_derivative.2 (sparse_poly_formal_derivative x.1 (x.2.1.evaluate_polynomial x.1)))) x.2.1.discriminant &&
        equal_on_prefix (x.1 + 1) (mul x.2.1.leading x.2.1.intermediate_field_of_rat_func.1) x.2.1.delta &&
        equal_on_prefix (x.1 + 1) (mul x.2.1.denominator x.2.1.intermediate_field_of_rat_func.2.1) x.2.1.delta &&
        equal_on_prefix (x.1 + 1) (mul x.2.1.discriminant x.2.1.intermediate_field_of_rat_func.2.2.1) x.2.1.delta &&
        equal_on_prefix (x.1 + 1) (mul (mul (sparse_poly_formal_derivative x.1 (x.2.1.evaluate_polynomial x.1))
          (pow x.2.1.denominator x.2.1.others.length)) x.2.1.intermediate_field_of_rat_func.2.2.2) x.2.1.delta) := by
  have hn : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hG := (computable_quadratic h).comp (hn.pair hs)
  obtain ⟨height_sum_bound_root_of_unity_height, -, hmul, house_pow_le_pow_house, -, -, hpd, -, -, -, heq, -⟩ := h
  have hm := Primrec.nat_add.to_comp.comp hn (Computable.const 1)
  have primrec_comp := primrec_quadratic_delta.to_comp.comp hs
  have hq := primrec_quadratic_opaque_field3.to_comp.comp hs
  have d_hyp := hpd.comp hn hG
  refine computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and ?_ ?_) ?_) ?_) ?_
  · exact (heq.comp (hm.pair ((height_sum_bound_root_of_unity_height.comp
      (hmul.comp (Computable.fst.comp (primrec_quadratic_opaque_field2.to_comp.comp hs)) hG)
      (hmul.comp (Computable.snd.comp (primrec_quadratic_opaque_field2.to_comp.comp hs)) d_hyp)).pair
      (primrec_quadratic_discriminant.to_comp.comp hs)))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrec_quadratic_leading_coeff.to_comp.comp hs)
      (Computable.fst.comp hq)).pair primrec_comp))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrec_quadratic_denominator.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp hq))).pair primrec_comp))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (primrec_quadratic_discriminant.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair primrec_comp))).of_eq
      fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (hmul.comp d_hyp
      (house_pow_le_pow_house.comp (primrec_quadratic_denominator.to_comp.comp hs)
        (Primrec.list_length.to_comp.comp (primrec_others.to_comp.comp hs))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair primrec_comp))).of_eq
      fun _ => rfl

private theorem computable_membership_check (h : polynomial_computability) :
    Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops =>
      (x.2.1.membership.length == x.2.2.1.length &&
        ((x.2.2.1.map (trunc x.1)).zip x.2.1.membership).all (fun y =>
          y.2.length == (x.2.1.equations x.1).length &&
            equal_on_prefix (x.1 + 1) (mul x.2.1.delta y.1) (sparse_poly_sum_products (y.2.zip (x.2.1.equations x.1))))) := by
  have hn : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have heqs := (computable_equations h).comp (hn.pair hs)
  obtain ⟨-, -, hmul, -, -, -, -, pred_trace, homogeneous_submodule_as_span, -, heq, -⟩ := h
  have h_trace_eq_rank : Computable₂ fun (x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops)
      (p : sparse_poly_ops) => trunc x.1 p := by
    have hT := pred_trace.comp (hn.comp Computable.fst) Computable.snd
    exact hT
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := computable_list_map_computable_list_operations hρ h_trace_eq_rank
  have h_node_preimage : Computable₂ fun (x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops)
      (y : sparse_poly_ops × List sparse_poly_ops) =>
      (y.2.length == (x.2.1.equations x.1).length &&
        equal_on_prefix (x.1 + 1) (mul x.2.1.delta y.1) (sparse_poly_sum_products (y.2.zip (x.2.1.equations x.1)))) := by
    have hT := computable_bool_and (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
        (Primrec.list_length.to_comp.comp (heqs.comp Computable.fst)))
      (heq.comp ((Primrec.nat_add.to_comp.comp (hn.comp Computable.fst) (Computable.const 1)).pair
        ((hmul.comp (primrec_quadratic_delta.to_comp.comp (hs.comp Computable.fst))
          (Computable.fst.comp Computable.snd)).pair
        (homogeneous_submodule_as_span.comp (primrec_list_zip_computable_list_operations.to_comp.comp (Computable.snd.comp Computable.snd)
          (heqs.comp Computable.fst))))))
    exact hT
  refine computable_bool_and ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_quadratic_membership.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
  · exact (computable_list_all_computable_list_operations
      (primrec_list_zip_computable_list_operations.to_comp.comp map_commutes_homogeneous_component_linear_forms_and_integrality_conditions (primrec_quadratic_membership.to_comp.comp hs)) h_node_preimage).of_eq
      fun _ => rfl

private theorem computable_cover_check (h : polynomial_computability) :
    Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops =>
      (x.2.1.cover.length == (x.2.1.equations x.1).length &&
        ((x.2.1.equations x.1).zip x.2.1.cover).all (fun y =>
          y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
            equal_on_prefix x.1 (mul (pow (expand_truncated x.1 x.2.1.quadratic_form_variable x.2.1.delta) x.2.1.n_state)
                            (pow (expand_truncated x.1 x.2.1.quadratic_form_variable y.1) x.2.1.n_state))
              (add (sparse_poly_sum_products (y.2.1.zip x.2.2.1)) (sparse_poly_sum_products (y.2.2.zip x.2.2.2))))) := by
  have hn : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have he : Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have heqs := (computable_equations h).comp (hn.pair hs)
  obtain ⟨height_sum_bound_root_of_unity_height, -, hmul, house_pow_le_pow_house, -, -, -, -, homogeneous_submodule_as_span, hsub, heq, -⟩ := h
  have hx : Computable fun q : (ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops) ×
      (sparse_poly_ops × (List sparse_poly_ops × List sparse_poly_ops)) => q.1 := Computable.fst
  have hy : Computable fun q : (ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops) ×
      (sparse_poly_ops × (List sparse_poly_ops × List sparse_poly_ops)) => q.2 := Computable.snd
  have diophantine_last : ∀ {F : (ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops) ×
      (sparse_poly_ops × (List sparse_poly_ops × List sparse_poly_ops)) → sparse_poly_ops}, Computable F →
      Computable fun q => expand_truncated q.1.1 q.1.2.1.quadratic_form_variable (F q) := fun hF =>
    (hsub.comp ((hn.comp hx).pair ((primrec_gaussian_theta_transformations_4.to_comp.comp (hs.comp hx)).pair hF))).of_eq
      fun _ => rfl
  have hce := primrec_quadratic_opaque_field4.to_comp.comp (hs.comp hx)
  have h_node_preimage : Computable₂ fun (x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops)
      (y : sparse_poly_ops × (List sparse_poly_ops × List sparse_poly_ops)) =>
      (y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
        equal_on_prefix x.1 (mul (pow (expand_truncated x.1 x.2.1.quadratic_form_variable x.2.1.delta) x.2.1.n_state)
                        (pow (expand_truncated x.1 x.2.1.quadratic_form_variable y.1) x.2.1.n_state))
          (add (sparse_poly_sum_products (y.2.1.zip x.2.2.1)) (sparse_poly_sum_products (y.2.2.zip x.2.2.2)))) := by
    have hT := computable_bool_and (computable_bool_and
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (hρ.comp hx)))
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (he.comp hx))))
      (heq.comp ((hn.comp hx).pair ((hmul.comp
          (house_pow_le_pow_house.comp (diophantine_last (primrec_quadratic_delta.to_comp.comp (hs.comp hx))) hce)
          (house_pow_le_pow_house.comp (diophantine_last (Computable.fst.comp hy)) hce)).pair
        (height_sum_bound_root_of_unity_height.comp
          (homogeneous_submodule_as_span.comp (primrec_list_zip_computable_list_operations.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy))
            (hρ.comp hx)))
          (homogeneous_submodule_as_span.comp (primrec_list_zip_computable_list_operations.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy))
            (he.comp hx)))))))
    exact hT
  refine computable_bool_and ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (primrec_quadratic_cover.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp heqs)).of_eq fun _ => rfl
  · exact (computable_list_all_computable_list_operations
      (primrec_list_zip_computable_list_operations.to_comp.comp heqs (primrec_quadratic_cover.to_comp.comp hs)) h_node_preimage).of_eq
      fun _ => rfl

private theorem computable_check_gaussian_theta_transformations (h : polynomial_computability) :
    Computable fun x : ℕ × system_state × List sparse_poly_ops × List sparse_poly_ops =>
      x.2.1.check x.1 x.2.2.1 x.2.2.2 := by
  have hA := computable_polynomial_validity_check h
  have hB := computable_delta_relations h
  have hC := computable_membership_check h
  have hD := computable_cover_check h
  refine (computable_bool_and (computable_bool_and (computable_bool_and hA hB) hC) hD).of_eq fun x => ?_
  simp only [system_state.check, Bool.and_assoc]

private theorem computable_size_gaussian_theta_transformations_3 (h : polynomial_computability) :
    Computable fun p : ℕ × system_state => p.2.size p.1 := by
  have heqs := computable_equations h
  have hsize := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hl := computable_list_sum_computable_list_operations (computable_list_map_computable_list_operations (g := fun (_ : ℕ × system_state) (z : ℤ) =>
    z.natAbs) (primrec_gaussian_theta_transformations_4.to_comp.comp Computable.snd)
    (primrec_int_nat_abs_computable_list_operations.to_comp.comp Computable.snd))
  have hp := computable_list_sum_computable_list_operations (computable_list_map_computable_list_operations
    (g := fun (p : ℕ × system_state) (q : sparse_poly_ops) => sparse_poly_ops.size (p.1 + 1) q)
    (Primrec.list_cons.to_comp.comp (primrec_quadratic_delta.to_comp.comp Computable.snd) heqs)
    (hsize.comp (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.const 1)) Computable.snd))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 1)) hl) hp

theorem main_computability_result_gaussian_theta_transformations : computability_implication := by
  intro h
  have h_ne_zero_17 := computable_check_gaussian_theta_transformations h
  have theorem_aux := computable_size_gaussian_theta_transformations_3 h
  obtain ⟨height_sum_bound_root_of_unity_height, -, -, -, hconst, -, -, -, homogeneous_submodule_as_span, hsub, heq, -⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [config_valid_gaussian_theta_transformations]
    have hn : Computable fun y : ℕ × List sparse_poly_ops × config_type_gaussian_theta_transformations => y.1 := Computable.fst
    have hρ : Computable fun y : ℕ × List sparse_poly_ops × config_type_gaussian_theta_transformations => y.2.1 :=
      Computable.fst.comp Computable.snd
    have hS : Computable fun y : ℕ × List sparse_poly_ops × config_type_gaussian_theta_transformations => y.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hA : Computable fun y : ℕ × List sparse_poly_ops × config_type_gaussian_theta_transformations => y.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hB : Computable fun y : ℕ × List sparse_poly_ops × config_type_gaussian_theta_transformations => y.2.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hz : Computable fun y : ℕ × List sparse_poly_ops × config_type_gaussian_theta_transformations => y.2.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hg : Computable₂ fun (y : ℕ × List sparse_poly_ops × config_type_gaussian_theta_transformations) (s : system_state) =>
        s.delta_expansion y.1 := by
      have hT := hsub.comp ((hn.comp Computable.fst).pair
        ((primrec_gaussian_theta_transformations_4.to_comp.comp Computable.snd).pair
          (primrec_quadratic_delta.to_comp.comp Computable.snd)))
      exact hT
    have h_deriv_formula := computable_list_map_computable_list_operations hS hg
    have h_node_preimage : Computable₂ fun (y : ℕ × List sparse_poly_ops × config_type_gaussian_theta_transformations) (t : ℕ) =>
        (y.2.2.1.getD t default).check y.1 y.2.1
          ((y.2.2.1.map (system_state.delta_expansion y.1)).take t) := by
      have hT := h_ne_zero_17.comp ((hn.comp Computable.fst).pair
        (((Primrec.list_getD default).to_comp.comp (hS.comp Computable.fst) Computable.snd).pair
          ((hρ.comp Computable.fst).pair
            (Primrec.list_take.to_comp.comp Computable.snd (h_deriv_formula.comp Computable.fst)))))
      exact hT
    refine computable_bool_and (computable_bool_and (computable_bool_and (computable_bool_and ?_ ?_) ?_) ?_) ?_
    · exact (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hz (Computable.const 0))).of_eq
        fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hA)
        (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hB)
        (Primrec.list_length.to_comp.comp hS)).of_eq fun _ => rfl
    · exact (heq.comp (hn.pair ((height_sum_bound_root_of_unity_height.comp (homogeneous_submodule_as_span.comp (primrec_list_zip_computable_list_operations.to_comp.comp hA hρ))
        (homogeneous_submodule_as_span.comp (primrec_list_zip_computable_list_operations.to_comp.comp hB h_deriv_formula))).pair (hconst.comp hz)))).of_eq
        fun _ => rfl
    · exact (computable_list_all_computable_list_operations (Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp hS)) h_node_preimage).of_eq fun _ => rfl
  · have hS : Computable fun y : ℕ × config_type_gaussian_theta_transformations => y.2.1 := Computable.fst.comp Computable.snd
    have hg : Computable₂ fun (y : ℕ × config_type_gaussian_theta_transformations) (s : system_state) => s.size y.1 := by
      have hp : Computable fun p : (ℕ × config_type_gaussian_theta_transformations) × system_state => (p.1.1, p.2) :=
        (Computable.fst.comp Computable.fst).pair Computable.snd
      have hT := theorem_aux.comp hp
      exact hT
    have hsum := computable_list_sum_computable_list_operations (computable_list_map_computable_list_operations hS hg)
    exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hsum Computable.fst)
      (Computable.const 1)).of_eq fun y => rfl

end bounded_height_framework_2.gaussian_theta_transformations
