import Proofs.vanishing_degree_pigeonhole
import Proofs.pairing_height_structure
import Proofs.height_algebra_map
import Proofs.valuation_approximation_2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.X
open MvPolynomial Module Finset
open NumberField Height height_chain_conjectures.K
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal)
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ}

theorem height_of_composed_vector {L : Type} [Field L] [NumberField L] (j : L →+* dual_algebraic_closure_Q) (x : ι → L) : kigami_limit_function (j ∘ x) = logHeight x / finrank ℚ L := by
  have le : IntermediateField.adjoin ℚ (Set.range (j ∘ x)) ≤ j.toRatAlgHom.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := height_comparison_framework.M.make_polynomial_system_proof _ L ι ((AlgEquiv.ofInjectiveField j.toRatAlgHom).symm.toAlgHom.toRingHom.comp
    (IntermediateField.inclusion le).toRingHom) fun i => ⟨(j ∘ x) i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  rw [kigami_limit_function, div_eq_div_iff (by exact_mod_cast finrank_pos.ne') (by exact_mod_cast finrank_pos.ne'), mul_comm, ← this, mul_comm]
  congr 2
  exact funext fun i => (AlgEquiv.ofInjectiveField j.toRatAlgHom).symm_apply_apply (x i)
theorem lifts_to_number_field (x : ι → dual_algebraic_closure_Q) (y : κ → dual_algebraic_closure_Q) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* dual_algebraic_closure_Q)
    (x' : ι → L) (y' : κ → L), x = j ∘ x' ∧ y = j ∘ y' :=
  ⟨IntermediateField.adjoin ℚ (Set.range (Sum.elim x y)), _, reduction_map_nonvanishing_coefficient _, algebraMap _ _,
    fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩⟩, fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩⟩,
    rfl, rfl⟩
theorem height_nonneg_homogeneous_ideal_membership_4 (x : ι → dual_algebraic_closure_Q) : 0 ≤ kigami_limit_function x := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem height_mul_le_add_homogeneous_ideal_membership_4 (x y : ι → dual_algebraic_closure_Q) : kigami_limit_function (x * y) ≤ kigami_limit_function x + kigami_limit_function y := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := lifts_to_number_field x y
  rw [show j ∘ x * j ∘ y = j ∘ (x * y) from funext fun i => (map_mul j _ _).symm, height_of_composed_vector, height_of_composed_vector, height_of_composed_vector, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight_mul_le x y) (Nat.cast_nonneg _)
theorem height_comp_le (f : κ → ι) (x : ι → dual_algebraic_closure_Q) : kigami_limit_function (x ∘ f) ≤ kigami_limit_function x := by
  obtain ⟨L, _, _, j, x, -, rfl, -⟩ := lifts_to_number_field x x
  rw [Function.comp_assoc, height_of_composed_vector, height_of_composed_vector]
  exact div_le_div_of_nonneg_right (logHeight_comp_le f x) (Nat.cast_nonneg _)
theorem height_smul_eq (x : ι → dual_algebraic_closure_Q) {c : dual_algebraic_closure_Q} (h : c ≠ 0) : kigami_limit_function (c • x) = kigami_limit_function x := by
  obtain ⟨L, _, _, j, x, y, rfl, e⟩ := lifts_to_number_field x fun _ : Unit => c
  obtain rfl : c = j (y ()) := congrFun e ()
  rw [show j (y ()) • j ∘ x = j ∘ (y () • x) from funext fun i => (map_mul j _ _).symm, height_of_composed_vector, height_of_composed_vector,
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 h)]
theorem height_eval_monomial_bound_homogeneous_ideal_membership_4 (y : κ → dual_algebraic_closure_Q) (a : ℕ) (α : ι → κ →₀ ℕ) (h : ∀ i, (α i).degree = a) :
    kigami_limit_function (fun i => eval y (monomial (α i) 1)) ≤ a * kigami_limit_function y := by
  obtain ⟨L, _, _, j, y, -, rfl, -⟩ := lifts_to_number_field y y
  rw [show (fun i => eval (j ∘ y) (monomial (α i) 1)) = j ∘ fun i => eval y (monomial (α i) 1) from
    funext fun i => by simp [eval_monomial, map_finsuppProd], height_of_composed_vector, height_of_composed_vector, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (log_height_monomial_bound y a α h) (Nat.cast_nonneg _)
theorem height_one_of_ring_hom {L : Type} [Field L] [NumberField L] (j : L →+* dual_algebraic_closure_Q) (u : L) : pair_height (j u) = logHeight₁ u / finrank ℚ L := by
  rw [logHeight₁_eq_logHeight, ← height_of_composed_vector j, pair_height]
  congr 1
  funext i
  fin_cases i <;> simp
theorem height_pow_eq_mul_homogeneous_ideal_membership_4 (u : dual_algebraic_closure_Q) (m : ℕ) : pair_height (u ^ m) = m * pair_height u := by
  obtain ⟨L, _, _, j, -, y, -, e⟩ := lifts_to_number_field (fun _ : Unit => u) fun _ : Unit => u
  obtain rfl : u = j (y ()) := congrFun e ()
  rw [← map_pow, height_one_of_ring_hom, height_one_of_ring_hom, logHeight₁_pow, mul_div_assoc]
theorem height_le_max_height (a : Fin N → dual_algebraic_closure_Q) (l) : pair_height (a l) ≤ vector_height a :=
  le_of_eq_of_le (congrArg kigami_limit_function (funext fun i => by fin_cases i <;> rfl)) (height_comp_le ![l.succ, 0] (cons_one_prefix a))
theorem max_height_le_n_times (a : Fin N → dual_algebraic_closure_Q) {H : ℝ} (h : ∀ l, pair_height (a l) ≤ H) : vector_height a ≤ N * H := by
  classical
  have key : ∀ s : Finset (Fin N), kigami_limit_function (∏ l ∈ s, ![a l, 1] ∘ fun i : Fin (N + 1) => if i = l.succ then 0 else 1) ≤ s.card * H := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.one_def] using height_eval_monomial_bound_homogeneous_ideal_membership_4 (ι := Fin (N + 1)) a 0 0 fun _ => rfl
    | insert l s hl ih =>
      rw [prod_insert hl, card_insert_of_notMem hl, Nat.cast_succ, add_one_mul, add_comm _ H]
      exact (height_mul_le_add_homogeneous_ideal_membership_4 _ _).trans (add_le_add ((height_comp_le _ _).trans (h l)) ih)
  refine le_of_eq_of_le (congrArg kigami_limit_function (funext fun i => ?_)) ((key univ).trans_eq (by simp))
  simp only [Finset.prod_apply, Function.comp, apply_ite ![_, (1 : dual_algebraic_closure_Q)]]
  refine Fin.cases ?_ (fun l => ?_) i <;> simp [cons_one_prefix, (Fin.succ_ne_zero _).symm]
theorem valuation_axioms_instance : cubic_height_bound := by
  refine ⟨fun L ι _ _ _ => height_of_composed_vector, fun N a => ⟨height_nonneg_homogeneous_ideal_membership_4 _, height_le_max_height a, fun _ => max_height_le_n_times a⟩, fun ι s u t H hu ht => ?_⟩
  have add : ∀ a b c : dual_algebraic_closure_Q, pair_height (a - b + c) ≤ pair_height a + pair_height b + pair_height c + 2 := fun a b c => by
    obtain ⟨L, _, _, j, y, -, e, -⟩ := lifts_to_number_field ![a, b, c] ![a]
    obtain rfl : a = j (y 0) := congrFun e 0
    obtain rfl : b = j (y 1) := congrFun e 1
    obtain rfl : c = j (y 2) := congrFun e 2
    have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    rw [← map_sub, ← map_add, height_one_of_ring_hom, height_one_of_ring_hom, height_one_of_ring_hom, height_one_of_ring_hom, ← add_div, ← add_div, div_add' _ _ _ d.ne']
    have e1 := logHeight₁_add_le (y 0 - y 1) (y 2)
    have e2 := logHeight₁_sub_le (y 0) (y 1)
    rw [totalWeight_eq_finrank] at e1 e2
    exact div_le_div_of_nonneg_right (by nlinarith [Real.log_two_lt_d9]) d.le
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (height_one_of_ring_hom (Rat.castHom dual_algebraic_closure_Q) 0).le
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_succ]
    linarith [add u (t i) (∑ i ∈ s, (u - t i)), ih fun i h => ht i (mem_insert_of_mem h), ht i (mem_insert_self _ _)]

abbrev homogeneous_prime_annihilator (N : ℕ) := (Fin N → dual_algebraic_closure_Q) × (Fin N → dual_algebraic_closure_Q)
def pair_eval_alg_hom : lie_adjoint_and_bilinear_forms N →ₐ[dual_algebraic_closure_Q] homogeneous_prime_annihilator N → dual_algebraic_closure_Q := Pi.algHom _ _ fun z => aeval (Sum.elim z.1 z.2)
def bidegree_submodule (N p q : ℕ) : Submodule dual_algebraic_closure_Q (lie_adjoint_and_bilinear_forms N) := Submodule.span dual_algebraic_closure_Q
  {G | ∃ A B : poly_q N, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ G = rename .inl A * rename .inr B}
abbrev SubmoduleExpression (N p q : ℕ) : Submodule dual_algebraic_closure_Q (homogeneous_prime_annihilator N → dual_algebraic_closure_Q) := (bidegree_submodule N p q).map pair_eval_alg_hom.toLinearMap
variable {p q p' q' : ℕ}
theorem shift_le_iff (h : p ≤ p') (h' : q ≤ q') : bidegree_submodule N p q ≤ bidegree_submodule N p' q' :=
  Submodule.span_mono fun _ ⟨A, B, a, b, e⟩ => ⟨A, B, a.trans h, b.trans h', e⟩
theorem bivariate_poly_total_degree_bound {G} (h : G ∈ bidegree_submodule N p q) : G.totalDegree ≤ p + q :=
  (mem_restrictTotalDegree _ _ _).1 ((Submodule.span_le.2 (by
    rintro _ ⟨A, B, a, b, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans a)
      ((totalDegree_rename_le _ _).trans b)))) : _ ≤ restrictTotalDegree _ _ (p + q)) h)
instance : FiniteDimensional dual_algebraic_closure_Q (bidegree_submodule N p q) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree _ _ (p + q)) fun _ h => (mem_restrictTotalDegree _ _ _).2 (bivariate_poly_total_degree_bound h)
theorem bivariate_poly_mul_bound {φ ψ} (h : φ ∈ SubmoduleExpression N p q) (h' : ψ ∈ SubmoduleExpression N p' q') : φ * ψ ∈ SubmoduleExpression N (p + p') (q + q') := by
  obtain ⟨G, h, rfl⟩ := h
  obtain ⟨G', h', rfl⟩ := h'
  refine ⟨_, (?_ : _ ≤ bidegree_submodule N _ _) (Submodule.mul_mem_mul h h'), map_mul pair_eval_alg_hom _ _⟩
  rw [bidegree_submodule, bidegree_submodule, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨A, B, a, b, rfl⟩, _, ⟨A', B', a', b', rfl⟩, rfl⟩
  exact ⟨A * A', B * B', (totalDegree_mul _ _).trans (add_le_add a a'), (totalDegree_mul _ _).trans (add_le_add b b'), by
    simp only [map_mul]; ring⟩
theorem eval_product_in_bivariate_submodule {A B : poly_q N} (a : A.totalDegree ≤ p) (b : B.totalDegree ≤ q) :
    (fun z => eval z.1 A * eval z.2 B) ∈ SubmoduleExpression N p q :=
  ⟨_, Submodule.subset_span ⟨A, B, a, b, rfl⟩, funext fun z => by simp [pair_eval_alg_hom, eval_rename, Function.comp_def]⟩
theorem bivariate_poly_pow_bound {φ} (h : φ ∈ SubmoduleExpression N p q) (e : ℕ) : φ ^ e ∈ SubmoduleExpression N (e * p) (e * q) := by
  induction e with
  | zero => simpa [Pi.one_def] using eval_product_in_bivariate_submodule (N := N) (A := 1) (B := 1) (p := 0) (q := 0) (by simp) (by simp)
  | succ e ih => rw [pow_succ, add_one_mul, add_one_mul]; exact bivariate_poly_mul_bound ih h

theorem bind_first_poly_degree_bound {G : embedding_data_multivariate_system_framework dual_algebraic_closure_Q N} (h : G.IsHomogeneous p) : (aeval (cons_one_prefix X) G : poly_q N).totalDegree ≤ p := by
  rw [from_blocks_mem_hom_iff h, map_sum]
  refine totalDegree_finsetSum_le fun α _ => le_of_le_of_eq ?_ (monomial_map_structure.degree_2.1 α.2)
  rw [aeval_monomial, Finsupp.prod_pow, Finsupp.degree_eq_sum]
  refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_C _).le ((totalDegree_finsetProd _ _).trans
    (sum_le_sum fun l _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)))).trans_eq (zero_add _))
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [cons_one_prefix]
theorem eval_as_cons (x : Fin N → dual_algebraic_closure_Q) (G : embedding_data_multivariate_system_framework dual_algebraic_closure_Q N) : eval x (aeval (cons_one_prefix X) G : poly_q N) = eval (cons_one_prefix x) G :=
  (comp_aeval_apply _ (aeval x) G).trans (congrArg (aeval · G) (funext (Fin.cases (map_one _) fun l => aeval_X _ _)))
theorem single_denominator_height_bound (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (a b : ℕ) (h : a = 0 ∨ lower_half_digit N Φ.d ≤ b) :
    ∃ g : monomial_map_structure (Fin (N + 1)) a × monomial_map_structure (Fin (N + 1)) b → poly_q N, (∀ i, (g i).totalDegree ≤ Φ.d * a + b) ∧
      (∀ A : poly_q N, A.totalDegree ≤ Φ.d * a + b → A ∈ Submodule.span dual_algebraic_closure_Q (Set.range g)) ∧
      ∀ x, den Φ x ≠ 0 → kigami_limit_function (fun i => eval x (g i)) ≤ a * vector_height (H_det_one Φ x) + b * vector_height x := by
  let Ψ : homogeneous_injective_system dual_algebraic_closure_Q N Φ.d := ⟨Φ.F, Φ.hom, fun x h => by_contra fun c => Φ.eval_nonzero c (funext h)⟩
  have sp := span_gen_equals_homogeneous_submodule Ψ Φ.d_pos a h
  refine ⟨fun i => aeval (cons_one_prefix X) (gen Ψ a b i), fun i => ?_, fun A hA => ?_, fun x hx => ?_⟩
  · exact bind_first_poly_degree_bound (sp.le (Submodule.subset_span ⟨i, rfl⟩))
  · obtain ⟨G, g1, g2⟩ := E291425.exists_homogeneous_agreeing_at_unit (rename Fin.succ A) 0 ((totalDegree_rename_le _ _).trans hA)
    have := Submodule.mem_map_of_mem (f := (aeval (cons_one_prefix X) : _ →ₐ[dual_algebraic_closure_Q] poly_q N).toLinearMap) (sp.ge g1)
    rwa [Submodule.map_span, ← Set.range_comp, AlgHom.toLinearMap_apply, g2 _ _ rfl, aeval_rename,
      show cons_one_prefix X ∘ Fin.succ = (X : _ → poly_q N) from rfl, aeval_X_left_apply] at this
  · skip
    have e1 : Ψ.H_det_one (cons_one_prefix x) = den Φ x • cons_one_prefix (H_det_one Φ x) :=
      funext (Fin.cases (mul_one _).symm fun l => (mul_div_cancel₀ _ hx).symm)
    simp only [eval_as_cons, eval_gen_monomial_product]
    refine (height_mul_le_add_homogeneous_ideal_membership_4 _ _).trans (add_le_add ((height_eval_monomial_bound_homogeneous_ideal_membership_4 _ _ _ fun i : _ × _ => monomial_map_structure.degree_2.1 i.1.2).trans_eq ?_)
      (height_eval_monomial_bound_homogeneous_ideal_membership_4 _ _ _ fun i : _ × _ => monomial_map_structure.degree_2.1 i.2.2))
    rw [e1, height_smul_eq _ hx, vector_height]

theorem row_at_label (Φ Φ' : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (a b a' b' : ℕ) (h : a = 0 ∨ lower_half_digit N Φ.d ≤ b) (h' : a' = 0 ∨ lower_half_digit N Φ'.d ≤ b') :
    ∃ g : (monomial_map_structure (Fin (N + 1)) a × monomial_map_structure (Fin (N + 1)) b) × monomial_map_structure (Fin (N + 1)) a' × monomial_map_structure (Fin (N + 1)) b' → homogeneous_prime_annihilator N → dual_algebraic_closure_Q,
      Submodule.span dual_algebraic_closure_Q (Set.range g) = SubmoduleExpression N (Φ.d * a + b) (Φ'.d * a' + b') ∧ ∀ z : homogeneous_prime_annihilator N, den Φ z.1 ≠ 0 → den Φ' z.2 ≠ 0 →
        kigami_limit_function (fun i => g i z) ≤ a * vector_height (H_det_one Φ z.1) + b * vector_height z.1 + (a' * vector_height (H_det_one Φ' z.2) + b' * vector_height z.2) := by
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := single_denominator_height_bound Φ a b h
  obtain ⟨f, f1, f2, pair_three_eq_not⟩ := single_denominator_height_bound Φ' a' b' h'
  refine ⟨fun i z => eval z.1 (g i.1) * eval z.2 (f i.2), le_antisymm (Submodule.span_le.2 ?_) ?_, fun z x y =>
    (height_mul_le_add_homogeneous_ideal_membership_4 _ _).trans (add_le_add ((height_comp_le Prod.fst _).trans (eta2_over_eta3_cubed _ x)) ((height_comp_le Prod.snd _).trans (pair_three_eq_not _ y)))⟩
  · rintro _ ⟨i, rfl⟩
    exact eval_product_in_bivariate_submodule (g1 _) (f1 _)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, B, hA, hB, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (g2 A hA)
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (f2 B hB)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => c i.1 * c' i.2, funext fun z => ?_⟩
  rw [Fintype.sum_prod_type]
  clear * -
  simp [pair_eval_alg_hom, eval_rename, Function.comp_def, sum_mul_sum, mul_assoc, mul_left_comm, -univ_eq_attach]

variable {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {ξ η : Fin N → Ω}
def parameter_size_constraints_complexity_degree_bounds (ξ η : Fin N → Ω) (p q : ℕ) (Z : Finset (homogeneous_prime_annihilator N)) : Prop :=
  ∀ G ∈ bidegree_submodule N p q, (∀ z ∈ Z, pair_eval_alg_hom G z = 0) ↔ aeval (Sum.elim ξ η) G = 0
theorem parameter_size_constraints_complexity_degree_bounds.le {Z} (h : parameter_size_constraints_complexity_degree_bounds ξ η p' q' Z) (a : p ≤ p') (b : q ≤ q') : parameter_size_constraints_complexity_degree_bounds ξ η p q Z := fun G g => h G (shift_le_iff a b g)
theorem parameter_size_constraints_complexity_degree_bounds.equiv_centers {Z Z'} (h : parameter_size_constraints_complexity_degree_bounds ξ η p q Z) (h' : parameter_size_constraints_complexity_degree_bounds ξ η p q Z') : ∀ φ ∈ SubmoduleExpression N p q, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0 := by
  rintro _ ⟨G, g, rfl⟩
  exact (h G g).trans (h' G g).symm
theorem zero_set_existence_with_nonvanishing {k : ℕ} {P} (h : approximation_existence_algebraic_independence_heights_3 ξ η k P) {Q : lie_adjoint_and_bilinear_forms N} (hQ : aeval (Sum.elim ξ η) Q ≠ 0) (hk : p + q + Q.totalDegree ≤ k) :
    ∃ Z, parameter_size_constraints_complexity_degree_bounds ξ η p q Z ∧ ∀ z ∈ Z, P z.1 z.2 ∧ pair_eval_alg_hom Q z ≠ 0 := by
  obtain ⟨Z, a, b⟩ := finite_vanishing_subset_homogeneous_ideal_membership_4 (bidegree_submodule N p q) pair_eval_alg_hom.toLinearMap
    {z | (P z.1 z.2 ∧ pair_eval_alg_hom Q z ≠ 0) ∧ witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim z.1 z.2)}
  refine ⟨Z, fun G g => ⟨fun c => by_contra fun n => ?_, fun c z hz => (a hz).2 c⟩, fun z hz => (a hz).1⟩
  obtain ⟨x, y, e1, e2, phi_preserves_sum_condition⟩ := h (G * Q) ((totalDegree_mul _ _).trans ((add_le_add (bivariate_poly_total_degree_bound g) le_rfl).trans hk))
    (map_mul (aeval (Sum.elim ξ η)) G Q ▸ mul_ne_zero n hQ)
  rw [map_mul, mul_ne_zero_iff] at phi_preserves_sum_condition
  exact phi_preserves_sum_condition.1 (b G g c (x, y) ⟨⟨e1, phi_preserves_sum_condition.2⟩, e2⟩)
theorem parameter_size_constraints_complexity_degree_bounds.rank_in_subset {Z} (h : parameter_size_constraints_complexity_degree_bounds ξ η p q Z) : height_comparison_framework.rank_in_subset (SubmoduleExpression N p q) Z = finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q ξ η p q) := by
  have e : polarization_compatibility_structure dual_algebraic_closure_Q ξ η p q = (bidegree_submodule N p q).map (aeval (Sum.elim ξ η)).toLinearMap := by
    rw [bidegree_submodule, Submodule.map_span, polarization_compatibility_structure]
    congr 1
    ext u
    exact ⟨fun ⟨A, B, a, b, e⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, by simp [e, aeval_rename]⟩,
      fun ⟨_, ⟨A, B, a, b, e⟩, f⟩ => ⟨A, B, a, b, by simp [← f, e, aeval_rename]⟩⟩
  rw [e, height_comparison_framework.rank_in_subset, ← Submodule.map_comp, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact (LinearMap.quotKerEquivRange _).finrank_eq.symm.trans ((Submodule.quotEquivOfEq _ _
    (Submodule.ext fun G : bidegree_submodule N p q => by exact (funext_iff.trans Subtype.forall).trans (h G G.2))).finrank_eq.trans
      (LinearMap.quotKerEquivRange _).finrank_eq)

end
end height_chain_conjectures.X
