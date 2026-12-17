import Proofs.field_extension_height_bounds
import Proofs.arithmetic_function_properties
import Proofs.lipschitz_approximation
import Proofs.field_extension_approximation
set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework.algebraic_closure_coefficient_map
def extract_witness_from_existential_bounded_field_degree_framework {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def extract_witness_from_exists_bounded_complexity_and_field_extension {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.approximation_integrality almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.matrix_constraint_torus almost_complex_lattice_automorphic.lie_adjugation_intertwining.contraction_like_map tower_exp_and_integral_bounds Finset Matrix
open Module (finrank)

open NumberField Height IntermediateField in
theorem r_plus_two_bound (r : ℕ) : extract_witness_from_existential_bounded_field_degree_framework (fun h : lie_adjugation_intertwining.common_denominator_bound_lie_adjugation_intertwining => h r) (r + 2) := fun k x B f e_base_sequence h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact weight_entry_bound (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have zero_pos_def : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg zero_pos_def e_base_sequence]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (norm_le_mulHeight_one (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))

theorem bound_quadratic_index (n : ℕ) : extract_witness_from_existential_bounded_field_degree_framework (fun h : discriminant_and_approximation_bound => h n) (n * n + n + 4 + (2 * (n + 2) + 3)) := fun k X b fd hX hb => by
  obtain ⟨s, s0, s1, s2⟩ := r_plus_two_bound n k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, product_sum_eval, height_zero_real, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := valuation_subring.main_height_and_denominator_result (fun L _ _ => ring_hom_extension_exists) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, product_sum_eval, height_zero_real, r1, r2, fun p v => minimum_exponential_sum_implies_zero_derivative p v.ν v.σ v.le_add_dup v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩

theorem bound_double_exponential (d J : ℕ) : extract_witness_from_existential_bounded_field_degree_framework (fun h : coefficient_integrality_bound => h d J) ((2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1)) := fun X τ φ P a b e g i j => by
  let m : MonomialOrder (Fin d) := .degLex
  have dg : ∀ {μ ν}, m.toSyn μ < m.toSyn ν → μ.degree ≤ ν.degree := fun k => Finsupp.DegLex.monotone_degree (MonomialOrder.degLex_lt_iff.1 k).le
  have f : ∀ ν, {μ | m.toSyn μ < m.toSyn ν}.Finite := fun ν => (Finsupp.finite_of_degree_le ν.degree).subset fun μ => dg
  have c : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → (f ν).toFinset.card ≤ (J + 1) ^ d := fun ν l => (card_le_card_of_injOn
    (t := Fintype.piFinset fun _ => range (J + 1)) (fun μ i => μ i) (fun μ k => mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2
      ((Finsupp.le_degree i μ).trans ((dg ((f ν).mem_toFinset.1 k)).trans l)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
  have u : ∀ {x : ℂ} {k l : ℕ}, k ≤ l → denominable_element (X ^ k).exp x → denominable_element (X ^ l).exp x := fun l h =>
    h.mono (Real.exp_le_exp.2 (pow_le_pow_right₀ (by linarith) l))
  have lt : ∀ μ ν, m.toSyn μ < m.toSyn ν → (f μ).toFinset.card + 1 ≤ (f ν).toFinset.card := fun μ ν k => card_lt_card
    (Set.Finite.toFinset_ssubset_toFinset.2 ⟨fun _ z => lt_trans z k, fun z => lt_irrefl (m.toSyn μ) (z k)⟩)
  generalize (J + 1) ^ d = M at c ⊢
  have all : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → denominable_element (X ^ ((2 * d + 2 * M + 6) * ((f ν).toFinset.card + 1))).exp (φ.coeff ν) := fun ν => by
    induction ν using (InvImage.wf m.toSyn wellFounded_lt).induction with
    | _ ν ih =>
      intro l
      obtain ⟨F, ackermann_13, solve_linear_system, zmod_two⟩ := approximate_function (B := (X ^ ((2 * d + 2 * M + 6) * (f ν).toFinset.card + 1)).exp) m ν _ (fun _ => (f ν).mem_toFinset) b g
        (fun l => u (k := 1) (Nat.le_add_left 1 _) (by rw [pow_one]; exact i l)) (fun μ k => have k := (f ν).mem_toFinset.1 k
          u (Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (lt μ ν k))) (ih μ k ((dg k).trans l))) j
      refine u ?_ ((approximation_integrality.lead _ F _ ackermann_13 solve_linear_system zmod_two).mono (rational_num_bound a e (support_card_le_bound le_rfl)))
      have := c ν l
      rw [Fintype.card_option, Fintype.card_fin, mul_add_one]
      omega
  exact fun ν l => u (Nat.mul_le_mul_left _ (Nat.succ_le_succ (c ν l))) (all ν l)

section
variable {σ : Type} [Fintype σ] {R n a : ℕ} {P Q : MvPolynomial σ ℚ} (b : growth_param_conditions R) (c : Fintype.card σ ≤ R)
include b
omit [Fintype σ] in
theorem sum_le_pow_succ (h : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[a] R) P) (k : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[a] R) Q) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[4 + a] R) (P + Q) := by
  have := valuation_finsum (s := univ) (f := ![P, Q]) ((K.P.iterate_R_ge_two b (k := 2)).trans (R_le_iterated_F a R)) fun i _ => by fin_cases i; exacts [h, k]
  rwa [Fin.sum_univ_two, ← Function.iterate_add_apply] at this
include c
theorem product_le_pow_sum (h : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[a] R) P) (k : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[a] R) Q) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[8 + a] R) (P * Q) := by
  rw [Function.iterate_add_apply]; exact mv_poly_height_bound_mul (c.trans (R_le_iterated_F a R)) h k ((K.P.iterate_R_ge_two b).trans (R_le_iterated_F a R))
theorem complexity_bound_finite_sum_products {ι : Type} [Fintype ι] (l : Fintype.card ι ≤ R) {f g : ι → MvPolynomial σ ℚ} (h : ∀ i, analytic_path_structure (nat_poly_bound_growth_bound_predicates^[a] R) (f i))
    (k : ∀ i, analytic_path_structure (nat_poly_bound_growth_bound_predicates^[a] R) (g i)) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[4 + (8 + a)] R) (∑ i, f i * g i) := by
  rw [Function.iterate_add_apply]; exact valuation_finsum (l.trans (R_le_iterated_F _ R)) fun i _ => product_le_pow_sum b c (h i) (k i)
theorem complexity_bound_matrix_entry {l r : ℕ} (H : frobenius_lift_framework.graded_structure n l) (s : choice_admissibility H.L R) (z : Fin r → σ) (w : List (Fin n × Fin r)) (i j : Fin n) :
    analytic_path_structure (nat_poly_bound_growth_bound_predicates^[12 * w.length + 28] R) (log_ratio_expr H w (fun r => MvPolynomial.X (R := ℚ) (z r)) i j) := by
  have o := K.P.iterate_R_ge_two b (k := 1)
  have n1 := (Fintype.card_fin n).trans_le s.1
  have u : ∀ {P : MvPolynomial σ ℚ} (k) {l}, analytic_path_structure (nat_poly_bound_growth_bound_predicates^[k] R) P → k ≤ l → analytic_path_structure (nat_poly_bound_growth_bound_predicates^[l] R) P := fun _ _ h l => mv_poly_height_bound_mono h (subring_monotonicity l R)
  have e : ∀ i j, analytic_path_structure R ((1 : sq_matrix n (MvPolynomial σ ℚ)) i j) := fun i j => by
    rw [one_apply]
    split_ifs
    exacts [constant_polynomial_valuation (alpha_k_is_integer (c := 1) (by simpa using o) o), by simpa using constant_polynomial_valuation (σ := σ) (zero_bounded_tower_exp_and_integral_bounds (K := ℚ) o)]
  induction w generalizing i j with
  | nil => exact u 0 (e i j) (by omega)
  | cons p w ih =>
    have E : ∀ i j, analytic_path_structure R (ad H.L (MvPolynomial σ ℚ) (Pi.single p.1 1) i j) := fun i j => by
      simpa [filtration_structure_filtration_weight_decomposition.ad_formula_weight_support_and_adic_conditions, Pi.single_apply] using constant_polynomial_valuation (σ := σ) (alpha_k_is_integer (K := ℚ) (s.2 p.1 i j) o)
    have t : Ring.inverse (2 : MvPolynomial σ ℚ) = MvPolynomial.C (((2 : ℤ) : ℚ)⁻¹) := Ring.inverse_unit
      (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero))
    refine u _ (complexity_bound_finite_sum_products (a := 12 * w.length + 28) b c n1 (fun j => u 28 ?_ (by omega)) fun i => ih i j) (by rw [List.length_cons]; omega)
    have x := variable_satisfies (K := ℚ) o (z p.2)
    show analytic_path_structure _ (almost_complex_lattice_automorphic.algebraic_group_decomposition.x H p.1 (MvPolynomial.X (z p.2)) i j)
    rw [almost_complex_lattice_automorphic.algebraic_group_decomposition.x, t, sq, sq]
    exact sum_le_pow_succ (a := 24) b (u _ (sum_le_pow_succ (a := 8) b (u 0 (e i j) (by omega)) (product_le_pow_sum (a := 0) b c x (E i j))) (by omega)) (product_le_pow_sum (a := 16) b c
      (product_le_pow_sum (a := 8) b c (u 0 (constant_polynomial_valuation (property_preserved_under_inverse (alpha_k_is_integer (by simpa using K.P.iterate_R_ge_two b (k := 2)) o))) (by omega)) (product_le_pow_sum (a := 0) b c x x))
      (u _ (complexity_bound_finite_sum_products (a := 0) b c n1 (E i) fun i => E i j) (by omega)))
end

open MvPolynomial in
theorem existence_bounded_projection_matrix (sl : field_extension_degree_bound_field_extension_approximation) (ι n : Type) [Fintype ι] [Fintype n] {R : ℕ} (b : growth_param_conditions R) (c : Fintype.card ((ι × n × n) ⊕ n) ≤ R)
    (k : IntermediateField ℚ ℂ) (E : ℝ) (L : ι → Matrix n n ℂ) [FiniteDimensional ℚ k] (e : 2 ≤ E) (h : ∀ l i j, denominable_element E.exp (L l i j))
    (g : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) :
    ∃ M : Matrix n n ℂ, (∀ i j, M i j ∈ k ∧ denominable_element (E ^ A 3 (A 1 R)).exp (M i j)) ∧ (∀ l, L l * M = 0) ∧ ∀ z, (∀ l, L l *ᵥ z = 0) → M *ᵥ z = z := by
  classical
  have o := K.P.iterate_R_ge_two b (k := 1)
  have c' := (Fintype.card_sum).ge.trans c
  have l := bound_A_monotone 1 R
  have hc := fun (I : Set n) (j : n) => sl (ι × n × n) n (A 1 R)
    (Set.range (fun q : ι × n => ∑ r, X (.inl (q.1, q.2, r)) * X (.inr r)) ∪ (fun i => X (.inr i) - if i = j then 1 else 0) '' I) (membership_preserved_under_A b 1)
    (by omega) (by omega) (by
      rintro _ (⟨q, rfl⟩ | ⟨i, -, rfl⟩)
      · exact mv_poly_height_bound_mono (complexity_bound_finite_sum_products (a := 0) b c (by omega) (fun _ => variable_satisfies o _) fun _ => variable_satisfies o _) (iterated_map_bound_bounded_k (k := 4 + (8 + 0)) b)
      beta_reduce
      split_ifs
      · rw [sub_eq_add_neg, show (-1 : MvPolynomial ((ι × n × n) ⊕ n) ℚ) = C ((-1 : ℤ) : ℚ) by simp]
        exact mv_poly_height_bound_mono (sum_le_pow_succ (a := 0) b (variable_satisfies o _) (constant_polynomial_valuation (alpha_k_is_integer (by simpa using o) o))) (iterated_map_bound_bounded_k (k := 4 + 0) b)
      · rw [sub_zero]; exact variable_satisfies (o.trans l) _)
  obtain ⟨I, full_sum_bounds_and_degree_inequality, doubled_fin⟩ := submodule_coordinate_projection (⨅ l, LinearMap.ker (L l).mulVecLin)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at full_sum_bounds_and_degree_inequality doubled_fin
  have u : ∀ v v', (∀ l, L l *ᵥ v = 0) → (∀ l, L l *ᵥ v' = 0) → (∀ i ∈ I, v i = v' i) → v = v' := fun v v' a b d =>
    sub_eq_zero.1 (full_sum_bounds_and_degree_inequality _ (fun l => by rw [mulVec_sub, a, b, sub_zero]) fun i m => sub_eq_zero.2 (d i m))
  have : ∀ j, ∃ v : n → ℂ, (∀ i, denominable_element (E ^ A 3 (A 1 R)).exp (v i)) ∧ (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun j => by
    have q : ∀ v : n → ℂ, (∀ f ∈ Set.range (fun q : ι × n => ∑ r, X (R := ℚ) (.inl (q.1, q.2, r)) * X (.inr r)) ∪
        (fun i => X (.inr i) - if i = j then 1 else 0) '' I, aeval (Sum.elim (fun q : ι × n × n => L q.1 q.2.1 q.2.2) v) f = 0) ↔
          (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun v => by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.forall_mem_image]
      simp [funext_iff, mulVec, dotProduct, sub_eq_zero, apply_ite (aeval _)]
    obtain ⟨z, _, -, -, -, integer_matrix_one, total_scale⟩ := hc I j (fun q => L q.1 q.2.1 q.2.2) (.adjoin ℚ (Set.range _)) E
      (IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨q, rfl⟩; exact (h q.1 q.2.1 q.2.2).integrality_transfer_through_injective_map)) e
      (fun q => ⟨IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩, h _ _ _⟩) ((doubled_fin _).imp fun v => (q v).2)
    exact ⟨z, fun i => (integer_matrix_one i).2, (q z).1 total_scale⟩
  choose v v1 v2 v3 using this
  have m : ∀ l, L l * of (fun i j => v j i) = 0 := fun l => Matrix.ext fun i j => congrFun (v2 j l) i
  refine ⟨of fun i j => v j i, fun i j => ⟨galois_descent (fun L _ _ => ring_hom_extension_exists) k (v1 j i).integrality_transfer_through_injective_map fun σ s => congrFun (u _ _ (g σ s _ (v2 j)) (v2 j) fun i m => ?_) i,
    v1 j i⟩, m, fun z a =>
      u _ _ (fun l => by rw [mulVec_mulVec, m, zero_mulVec]) a fun i m => by simp [mulVec, dotProduct, v3 _ i m]⟩
  simp [v3 j i m, apply_ite σ]

theorem existive_bounded_witness_pair (sl : field_extension_degree_bound_field_extension_approximation) (s : approx_condition_A) {R₀ : ℕ} (b₀ : growth_param_conditions R₀) (submatrix_2 : choice_admissibility s.H.L R₀) : ∃ c ≤ A 15 R₀, ∃ r ≤ A 9 R₀, extract_witness_from_exists_bounded_complexity_and_field_extension (fun h : rational_point_approximation_bound => h s) c r := by
  classical
  obtain ⟨c₀, c0, -, semiconj_submodule⟩ := (algebraic_group_decomposition.multilinear_component_sum ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩).dim4_case6_evaluation_extension_holds _ _ s.H s.hH.1 R₀ b₀ submatrix_2
  obtain ⟨c₁, -, nat_literal_bound⟩ := almost_complex_lattice_automorphic.algebraic_group_decomposition.approximate_derivation_structure _ _ s.H s.hH.1
  have ok : ∀ c, almost_complex_lattice_automorphic.algebraic_group_decomposition.base_change_data c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (nat_literal_bound ⊤ ℂ ⊤ (ok _)).2
  have implies_nine_le := membership_preserved_under_A b₀ 9
  have majorant_bound_xkt := membership_preserved_under_A implies_nine_le 1
  have product_bound_cubic := submatrix_2.1.trans (bound_A_monotone 9 R₀)
  have tb : A 9 R₀ * A 9 R₀ * (A 9 R₀ * A 9 R₀) ≤ A 1 (A 9 R₀) := (matrix_mul_span_mem (matrix_mul_span_mem le_rfl le_rfl) (matrix_mul_span_mem le_rfl le_rfl)).trans (iterated_map_bound_bounded_k (k := 2) implies_nine_le)
  have subspace_rank_closure : choice_admissibility s.H.L (A 1 (A 9 R₀)) := ⟨product_bound_cubic.trans (bound_A_monotone _ _), fun i j k => (submatrix_2.2 i j k).trans (Nat.cast_le.2 ((bound_A_monotone 9 _).trans (bound_A_monotone 1 _)))⟩
  have a1 : A 3 (A 1 (A 1 (A 9 R₀))) * A 3 (A 1 (A 1 (A 9 R₀))) ≤ A 15 R₀ :=
    ((matrix_mul_span_mem le_rfl le_rfl).trans (iterated_map_bound_bounded_k (k := 1) (membership_preserved_under_A (membership_preserved_under_A majorant_bound_xkt 1) 3))).trans_eq (by simp only [A_composition_law_bounded_growth_height_transcendence])
  refine ⟨_, a1, c₀, c0, fun k X L Λ q m fd hX hL g f e => ?_⟩
  clear a1
  change c₀ ≤ A 9 R₀ at c0
  generalize A 9 R₀ = S at *
  have t1 : 4 * (S * S) ≤ A 1 S ∧ 99 * S ≤ S * S ∧ s.s.N * s.s.N ≤ S * S ∧ 99 ≤ S := by
    unfold growth_param_conditions at implies_nine_le
    exact ⟨le_trans (Nat.mul_le_mul_right _ (by nlinarith)) tb, Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul product_bound_cubic product_bound_cubic, by omega⟩
  clear tb
  generalize A 1 S = T' at *
  have h_lattice_le_t := bound_A_monotone 1 T'
  have a0 : 0 < A 3 (A 1 T') := K.P.iterate_R_ge_two (membership_preserved_under_A (membership_preserved_under_A majorant_bound_xkt 1) 3)
  have cd : Fintype.card ((Fin s.s.N × Fin s.s.N) ⊕ Fin c₀) ≤ T' := by simp; omega
  have hc := fun (w : List (Fin s.s.N × Fin c₀)) J (l : w.length ≤ c₀) => sl _ _ _ (respects_quadratic_scaling s.H s.μ w J) (membership_preserved_under_A majorant_bound_xkt 1) (by simp; omega) (by simp; omega) (by
    rintro _ ⟨i, j, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact mv_poly_height_bound_mono (complexity_bound_matrix_entry majorant_bound_xkt cd s.H subspace_rank_closure Sum.inr w i j) (iterate_bound_le_A (by omega))
    · exact mv_poly_height_bound_mono (complexity_bound_finite_sum_products majorant_bound_xkt cd (by simp; omega) (complexity_bound_matrix_entry majorant_bound_xkt cd s.H subspace_rank_closure Sum.inr w i) fun i => variable_satisfies ((K.P.iterate_R_ge_two majorant_bound_xkt).trans (R_le_iterated_F _ _)) _) (iterate_bound_le_A (by omega)))
  obtain ⟨M, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := existence_bounded_projection_matrix sl (Fin 2) (Fin s.s.N) majorant_bound_xkt (by simp; omega) k X L hX hL g
  obtain ⟨u, u1, double_submodule_via_product, t, triple_product_of_t_minus_one_is_zero, u4⟩ := semiconj_submodule ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [almost_complex_lattice_automorphic.algebraic_group_decomposition.one_in_span, almost_complex_lattice_automorphic.algebraic_group_decomposition.one_in_span, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) triple_product_of_t_minus_one_is_zero
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (double_submodule_via_product p k).1
  obtain ⟨w, z, rfl⟩ := property_R_monotone_with_params u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have w_is_grade_zero : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have shifted_finsupp_construction : ∀ a, a ∈ weight_support_set s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := hc w {i | s.H.wt i ∉ Λ} (v1.trans_le u1) (fun q => M q.1 q.2) k _ fd
    (hX.trans (le_self_pow₀ (by linarith) a0.ne')) (fun q => m1 _ _) ⟨z, (vanishing_iff_conditions _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * log_ratio_expr s.H w z = q from u4.symm]
          exact (shifted_finsupp_construction _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (double_poly_map l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [vanishing_iff_conditions] at K_difference_in_span
  have make_tuple : ∀ v, (∀ l, L l *ᵥ v = 0) → log_ratio_expr s.H w b *ᵥ v ∈ weight_support_set s Λ := fun v h => (shifted_finsupp_construction _).2 fun i a => by
    rw [← ad_J_is_idempotent_cubed v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (K_difference_in_span.2 i a j) (v j))
  refine ⟨k', b, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma.trans (Nat.mul_le_mul_right _ (Nat.le_mul_self _)),
    fun i => ⟨(pair_four_eq_neg_2 i).1, denominable_element.mono (pair_four_eq_neg_2 i).2 (Real.exp_le_exp.2 (by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg _)) _))⟩,
    _, short_product_in_submodule _ w w_is_grade_zero _ b fun i => Subring.subset_closure ⟨i, rfl⟩, K_difference_in_span.1, fun v => ⟨fun h => (e v).1 ((shifted_finsupp_construction _).2 (unit_matrix_submodule_membership (R.1 q m).1.1
      (R.1 _ (short_product_in_submodule _ w w_is_grade_zero ⊤ b fun _ => trivial)).1.1 _ (fun v a => (shifted_finsupp_construction _).1 (make_tuple v ((e v).1 ((shifted_finsupp_construction _).2 a)))) v ((shifted_finsupp_construction _).1 h))), make_tuple v⟩⟩
end fast_growing_bounds_algebraic.bounded_field_degree_framework.algebraic_closure_coefficient_map
