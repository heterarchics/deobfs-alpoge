module
public import Proofs.subspace_theorem_composite
public import Proofs.computable_height_framework

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

section Calculus
variable {α : Type} [Primcodable α]

theorem computable_nat_sub_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_nat_div {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

theorem factorial_as_nat_rec_height_and_lattice_definitions (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

theorem computable_factorial_height_and_lattice_definitions_2 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial :=
  (Computable.nat_rec (σ := ℕ) (h := fun _ p => (p.1 + 1) * p.2) hf (Computable.const 1)
    (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (Computable.fst.comp Computable.snd) (computable_const_bound_expression_positivity 1))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => (factorial_as_nat_rec_height_and_lattice_definitions (f a)).symm

theorem finsum_range_as_nat_rec (F : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, F k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + F y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem computable_range_sum {m : α → ℕ} {F : α → ℕ → ℕ} (hm : Computable m) (hF : Computable₂ F) :
    Computable fun a => ∑ k ∈ Finset.range (m a), F a k :=
  (Computable.nat_rec (σ := ℕ) (h := fun a p => p.2 + F a p.1) hm (Computable.const 0)
    (computable_add_bounded_height_framework (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a => (finsum_range_as_nat_rec (F a) (m a)).symm

theorem computable_triple_apply_height_and_lattice_definitions {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2)
    {a b c : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => C (a x) (b x) (c x) :=
  hC.comp (ha.pair (hb.pair hc))

theorem computable_compose4 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c e : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) : Computable fun x => C (a x) (b x) (c x) (e x) :=
  hC.comp (ha.pair (hb.pair (hc.pair he)))

theorem computable_compose5 {C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a b c e f : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) (hf : Computable f) : Computable fun x => C (a x) (b x) (c x) (e x) (f x) :=
  hC.comp (ha.pair (hb.pair (hc.pair (he.pair hf))))

end Calculus

variable {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w_complexity h_aux_map : ℕ → ℕ}

theorem computable_composite_five_argument {α : Type} [Primcodable α]
    (h_subgroup_le : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_20 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    {n R d s u : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (hs : Computable s) (hu : Computable u) :
    Computable fun a => subspace_theorem_parameter good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn (n a) (R a) (d a) (s a) (u a) := by
  have hsum : Computable fun a => ∑ k ∈ Finset.range (n a),
      good_element_condition_valuation_integrality_spectral_2 ((n a).choose k) (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a) := by
    have hF : Computable fun p : α × ℕ =>
        good_element_condition_valuation_integrality_spectral_2 ((n p.1).factorial / (p.2.factorial * (n p.1 - p.2).factorial)) (R p.1 ^ n p.1) (d p.1)
          (2 * (n p.1 + R p.1 + 1) * (s p.1 + 1) - 1) (u p.1) :=
      computable_compose5 h_subgroup_le
        (computable_nat_div (computable_factorial_height_and_lattice_definitions_2 (hn.comp Computable.fst))
          (computable_mul_bounded_height_framework (computable_factorial_height_and_lattice_definitions_2 Computable.snd)
            (computable_factorial_height_and_lattice_definitions_2 (computable_nat_sub_height_and_lattice_definitions (hn.comp Computable.fst) Computable.snd))))
        (computable_pow_bounded_height_framework (hR.comp Computable.fst) (hn.comp Computable.fst)) (hd.comp Computable.fst)
        (computable_nat_sub_height_and_lattice_definitions (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (hn.comp Computable.fst) (hR.comp Computable.fst))
          (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework (hs.comp Computable.fst) (computable_const_bound_expression_positivity 1))) (computable_const_bound_expression_positivity 1))
        (hu.comp Computable.fst)
    refine (computable_range_sum (F := fun a k => good_element_condition_valuation_integrality_spectral_2 ((n a).factorial / (k.factorial * (n a - k).factorial))
      (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a)) hn hF).of_eq fun a => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt (Finset.mem_range.1 hk))]
  unfold subspace_theorem_parameter
  exact computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_triple_apply_height_and_lattice_definitions h₃ hn hR hd) (computable_triple_apply_height_and_lattice_definitions h_computable_20 hn hR hd))
    (computable_const_bound_expression_positivity 1)) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hn hR) (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 2))) (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 1)))
    (computable_add_bounded_height_framework (computable_factorial_height_and_lattice_definitions_2 hn) (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework hs (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework (computable_const_bound_expression_positivity 1) hsum)

theorem computable_composite_seven_argument {α : Type} [Primcodable α]
    (h_subgroup_le : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_20 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_computable : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_7 : Computable w_complexity)
    {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (ht : Computable t) :
    Computable fun a => composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity (n a) (R a) (d a) (t a) := by
  unfold composite_function_stage1 iteration_complexity_parameter
  have hG := computable_composite_five_argument h_subgroup_le h₃ h_computable_20 hn hR hd
    (computable_nat_sub_height_and_lattice_definitions (computable_mul_bounded_height_framework (computable_pow_bounded_height_framework hn (computable_const_bound_expression_positivity 2)) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1))) (computable_const_bound_expression_positivity 1))
    (computable_nat_sub_height_and_lattice_definitions (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_pow_bounded_height_framework hR hn)) (computable_pow_bounded_height_framework hn (computable_const_bound_expression_positivity 2)))
      (computable_add_bounded_height_framework (computable_add_bounded_height_framework hn hR) (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1))) (computable_const_bound_expression_positivity 1))
  exact computable_add_bounded_height_framework
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) (computable_pow_bounded_height_framework hn (computable_const_bound_expression_positivity 2))) (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1)))
      (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_triple_apply_height_and_lattice_definitions h₃ hn hR hd) (computable_triple_apply_height_and_lattice_definitions h₇ hn hR hd))
        (h_computable_7.comp hd)) (computable_const_bound_expression_positivity 1)) (computable_add_bounded_height_framework (computable_triple_apply_height_and_lattice_definitions h_computable hn hR hd) (computable_const_bound_expression_positivity 1)))
        (computable_add_bounded_height_framework (computable_add_bounded_height_framework hn hR) (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 1))) (computable_add_bounded_height_framework (computable_pow_bounded_height_framework hR hn) (computable_const_bound_expression_positivity 1))))
      (computable_add_bounded_height_framework hG (computable_const_bound_expression_positivity 1)))
    (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 4) hn) hn) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_triple_apply_height_and_lattice_definitions h_computable hn hR hd)) hn) (computable_const_bound_expression_positivity 1)))

theorem computable_composite_eight_argument {α : Type} [Primcodable α]
    (h_subgroup_le : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_20 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_computable : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_7 : Computable w_complexity)
    (computable_hyp : Computable h_aux_map) {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => composite_function_stage2 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity h_aux_map (n a) (R a) (d a) (t a) := by
  unfold composite_function_stage2 bounding_function_computation_height_and_lattice_definitions
  have hsum : Computable fun a => ∑ e ∈ Finset.range ((d a).factorial + 1),
      composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity (n a) (R a * e) e (t a) := by
    have hF : Computable fun p : α × ℕ => composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity (n p.1) (R p.1 * p.2) p.2 (t p.1) :=
      computable_composite_seven_argument h_subgroup_le h₃ h_computable_20 h₇ h_computable h_computable_7 (hn.comp Computable.fst)
        (computable_mul_bounded_height_framework (hR.comp Computable.fst) Computable.snd) Computable.snd (ht.comp Computable.fst)
    exact computable_range_sum (F := fun a e => composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity (n a) (R a * e) e (t a))
      (computable_add_bounded_height_framework (computable_factorial_height_and_lattice_definitions_2 hd) (computable_const_bound_expression_positivity 1)) hF
  exact computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_factorial_height_and_lattice_definitions_2 hd) (computable_add_bounded_height_framework (computable_hyp.comp hd) (computable_const_bound_expression_positivity 1))) hsum)
    (computable_factorial_height_and_lattice_definitions_2 hd)) (computable_const_bound_expression_positivity 1)

theorem computable_composite_full_with_structural_hypotheses
    (h_good_element : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_6 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (c7_nonneg : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (computable_cs : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_10 : Computable w_complexity)
    (hH : main_height_bound_statement_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (h_step_bound : subspace_theorem_main) (h_param_16 : main_bounding_claim) (h₁ : generalized_approximation_property_height_and_lattice_definitions) (h₃ : schwarz_lemma_type_I C₃)
    (h₄ : schwarz_lemma_type_II aux_param_fn) (hCB : determinant_map_multiplicative) (h_mult_jacobian : determinant_bound_with_weights_height_and_lattice_definitions_2) (h_mul_le_10 : ultrametric_determinant_bound_height_and_lattice_definitions_2)
    (log_height_bound_5 : exterior_power_orthogonality) (h₇ : gap_principle_span C₇) (h_poly_identity : successive_minimum_bound) (hN : orthogonal_vector_existence_height_and_lattice_definitions) (hS : denominator_clearing_height_and_lattice_definitions Cₛ)
    (hP : integral_scaling_bound_height_and_lattice_definitions_2 w_complexity) : computable_orthogonal_constant :=
  ⟨fun p => composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_composite_seven_argument h_good_element c₃ h_computable_6 c7_nonneg computable_cs h_computable_10 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    stage1_satisfies_property hH h_step_bound h_param_16 h₁ h₃ h₄ hCB h_mult_jacobian h_mul_le_10 log_height_bound_5 h₇ h_poly_identity hN hS hP⟩

theorem computable_composite_full_extended_with_structural_hypotheses
    (h_good_element : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_6 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (c7_nonneg : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (computable_cs : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_10 : Computable w_complexity)
    (h_computable_2 : Computable h_aux_map)
    (hH : main_height_bound_statement_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (h_step_bound : subspace_theorem_main) (h_param_16 : main_bounding_claim) (h₁ : generalized_approximation_property_height_and_lattice_definitions) (h₃ : schwarz_lemma_type_I C₃)
    (h₄ : schwarz_lemma_type_II aux_param_fn) (hCB : determinant_map_multiplicative) (h_mult_jacobian : determinant_bound_with_weights_height_and_lattice_definitions_2) (h_mul_le_10 : ultrametric_determinant_bound_height_and_lattice_definitions_2)
    (log_height_bound_5 : exterior_power_orthogonality) (h₇ : gap_principle_span C₇) (h_poly_identity : successive_minimum_bound) (hN : orthogonal_vector_existence_height_and_lattice_definitions) (hS : denominator_clearing_height_and_lattice_definitions Cₛ)
    (hP : integral_scaling_bound_height_and_lattice_definitions_2 w_complexity) (hQ : main_theorem_hypotheses_height_and_lattice_definitions) (hG : galois_extension_discriminant_bound_height_and_lattice_definitions h_aux_map) (hB : height_preserved_under_embedding_height_and_lattice_definitions_3)
    (hGH : height_preserved_under_automorphism) (hT : integer_relation_height_bound_height_and_lattice_definitions) : computable_function_exists :=
  ⟨fun p => composite_function_stage2 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity h_aux_map p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_composite_eight_argument h_good_element c₃ h_computable_6 c7_nonneg computable_cs h_computable_10 h_computable_2 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    stage2_satisfies_property hH h_step_bound h_param_16 h₁ h₃ h₄ hCB h_mult_jacobian h_mul_le_10 log_height_bound_5 h₇ h_poly_identity hN hS hP hQ hG hB hGH hT⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
