import Proofs.lie_algebra_eval_bounded_degree
import Proofs.effective_nullstellensatz_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.C.jacobian_nonvanishing_height_bounds
open MvPolynomial hiding funext
open Matrix hiding map
open gl_scaling_invariance Fintype
open tower_exp_and_integral_bounds (denominator_monotone alpha_k_is_integer zero_bounded_tower_exp_and_integral_bounds predicate_implies_R_at_least_one bounded_finsum bounded_finprod mv_poly_height_bound_mono constant_polynomial_valuation variable_satisfies valuation_finsum product_card_bound_analytic_combinatorics rank_preserved_under_injective_rename support_card_le_bound monomial_eval_norm_bound)
open K.R (algebraic_closure_Q_in_C)
open scoped Classical
variable {B B' K σ τ α κ : Type} [CommRing B] [CommRing B'] [CommRing K] [Fintype σ] [Fintype τ] [Fintype κ] {R i j k e : ℕ}

structure bounded_complexity_structure (R : ℕ) (S : ℕ → B → Prop) : Prop where
  tower_one_lower_bound : growth_param_conditions R
  up : ∀ {i j a}, S i a → i ≤ j → S j a
  int : ∀ {j} {c : ℤ}, |c| ≤ A j R → S j c
  sum : ∀ {α : Type} {j} {s : Finset α} {f : α → B}, s.card ≤ A j R → (∀ a ∈ s, S j (f a)) → S (j + 1) (∑ a ∈ s, f a)
  prod : ∀ {α : Type} {j} {s : Finset α} {f : α → B}, s.card ≤ A j R → (∀ a ∈ s, S j (f a)) → S (j + 1) (∏ a ∈ s, f a)
theorem bounded_complexity_holds_for_K (b : growth_param_conditions R) : bounded_complexity_structure R fun j (z : K) => vanishing_ideal_cone_geometry (A j R) z :=
  ⟨b, fun h l => denominator_monotone h (A_monotone_lie_algebra_determinant_bounds l), fun h => alpha_k_is_integer h (ring_hom_agreement_on_vanishing_elements b (by decide)), fun c h => denominator_monotone (bounded_finsum c h) (galois_height_and_weighted_combinations.iterate_bound_by_next_a b),
    fun c h => denominator_monotone (bounded_finprod c h) (galois_height_and_weighted_combinations.iterate_bound_by_next_a b)⟩
theorem bounded_complexity_holds_for_mv_polynomials (b : growth_param_conditions R) (n : card σ ≤ R) : bounded_complexity_structure R fun j (P : MvPolynomial σ K) => analytic_path_structure (A j R) P :=
  ⟨b, fun h l => mv_poly_height_bound_mono h (A_monotone_lie_algebra_determinant_bounds l), fun h => (congrArg (analytic_path_structure _) (map_intCast (C : K →+* MvPolynomial σ K) _)).mp (constant_polynomial_valuation ((bounded_complexity_holds_for_K b).int h)),
    fun c h => mv_poly_height_bound_mono (valuation_finsum c h) (galois_height_and_weighted_combinations.iterate_bound_by_next_a b), fun c h => mv_poly_height_bound_mono (product_card_bound_analytic_combinatorics (base_three_property_automorphism_valuation_transfer n) c h) (galois_height_and_weighted_combinations.iterate_bound_by_next_a b)⟩
namespace bounded_complexity_structure
variable {S : ℕ → B → Prop} (c : bounded_complexity_structure R S) {x y : B}
include c
theorem map (φ : B →+* B') : bounded_complexity_structure R fun j b => ∃ a, S j a ∧ b = φ a :=
  ⟨c.tower_one_lower_bound, fun h l => h.imp fun _ u => ⟨c.up u.1 l, u.2⟩, fun h => ⟨_, c.int h, (map_intCast φ _).symm⟩, fun n h => by
    choose! g p q using h
    exact ⟨_, c.sum n p, (Finset.sum_congr rfl q).trans (map_sum φ _ _).symm⟩, fun n h => by
    choose! g p q using h
    exact ⟨_, c.prod n p, (Finset.prod_congr rfl q).trans (map_prod φ _ _).symm⟩⟩
theorem preimage_2 (φ : B' →+* B) : bounded_complexity_structure R fun j b => S j (φ b) :=
  ⟨c.tower_one_lower_bound, c.up, fun h => by rw [map_intCast]; exact c.int h, fun n h => by rw [map_sum]; exact c.sum n h,
    fun n h => by rw [map_prod]; exact c.prod n h⟩
theorem le (h : S i x) (l : i ≤ j := by omega) : S j x := c.up h l
theorem reindexed_product_function {z : ℤ} (h : |z| ≤ 1) : S j z := c.int (h.trans (Nat.one_le_cast.2 (ring_hom_agreement_on_vanishing_elements c.tower_one_lower_bound (by decide))))
theorem cross_block_apply (h : x = 0 ∨ x = 1 ∨ x = -1) : S j x := by
  obtain rfl | rfl | rfl := h
  exacts [by simpa using c.reindexed_product_function (z := 0) (by simp), by simpa using c.reindexed_product_function (z := 1) (by simp), by simpa using c.reindexed_product_function (z := -1) (by simp)]
theorem sum_preserves_S (n : card τ ≤ R) {f : τ → B} (h : ∀ a, S j (f a)) : S (j + 1) (∑ a, f a) := c.sum (base_three_property_automorphism_valuation_transfer n) fun a _ => h a
theorem prod_preserves_S (n : card τ ≤ R) {f : τ → B} (h : ∀ a, S j (f a)) : S (j + 1) (∏ a, f a) := c.prod (base_three_property_automorphism_valuation_transfer n) fun a _ => h a
theorem add (h : S j x) (h' : S j y) : S (j + 1) (x + y) := by
  simpa using c.sum_preserves_S (f := ![x, y]) (le_trans (by decide) c.tower_one_lower_bound) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem mul (h : S j x) (h' : S j y) : S (j + 1) (x * y) := by
  simpa using c.prod_preserves_S (f := ![x, y]) (le_trans (by decide) c.tower_one_lower_bound) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem pow (h : S j x) (l : e ≤ A j R) : S (j + 1) (x ^ e) := by
  simpa using c.prod ((Finset.card_range e).trans_le l) fun _ _ => h
theorem sub_2 (h : S j x) (h' : S j y) : S (j + 2) (x - y) := by
  simpa [sub_eq_add_neg] using c.add (c.le h) (c.mul (c.cross_block_apply (.inr (.inr rfl))) h')
theorem dot_product (n : card τ ≤ R) {f g : τ → B} (h : ∀ a, S j (f a)) (h' : ∀ a, S j (g a)) : S (j + 2) (∑ a, f a * g a) :=
  c.sum_preserves_S n fun a => c.mul (h a) (h' a)
theorem det [DecidableEq τ] (n : card τ ≤ R) {M : Matrix τ τ B} (h : ∀ a b, S j (M a b)) : S (j + 3) M.det := by
  rw [det_apply']
  exact c.sum (card_perm.trans_le (A_factorial_bound c.tower_one_lower_bound (base_three_property_automorphism_valuation_transfer n))) fun s _ => c.mul (c.reindexed_product_function (Int.isUnit_iff_abs_eq.1 (Units.isUnit _)).le)
    (c.prod_preserves_S n fun _ => h _ _)
theorem val_adjugate [DecidableEq τ] (n : card τ ≤ R) {M : Matrix τ τ B} (h : ∀ a b, S j (M a b)) (a b) : S (j + 3) (M.adjugate a b) := by
  rw [adjugate_apply]
  refine c.det n fun p q => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [c.cross_block_apply (.inr (.inl rfl)), c.cross_block_apply (.inl rfl), h p q]
theorem ev (n : card τ ≤ R) {f : K →+* B} {g : τ → B} {P : MvPolynomial τ K} (d : P.totalDegree ≤ A j R)
    (h : ∀ m, S j (f (P.coeff m))) (h' : ∀ t, S j (g t)) : S (j + 4) (eval₂ f g P) := by
  rw [eval₂_eq']
  exact c.sum (gl_scaling_invariance.up ((support_card_le_bound (base_three_property_automorphism_valuation_transfer n) d).trans (galois_height_and_weighted_combinations.iterate_bound_by_next_a (k := 1) c.tower_one_lower_bound)) (by omega)) fun m a =>
    c.mul (c.le (h m)) (c.prod_preserves_S n fun t => c.pow (h' t) (monomial_eval_norm_bound d a t))
end bounded_complexity_structure

def strong_transcendental_witness (R : ℕ) (c : K →+* B) (ρ : σ → B) (j : ℕ) (f : B) : Prop := ∃ P, analytic_path_structure (A j R) P ∧ f = eval₂Hom c ρ P
section
variable {c : K →+* B} {ρ : σ → B} {f : B} (b : growth_param_conditions R)
omit [Fintype σ] in
theorem ring_elem_is_S_element {z : K} (h : vanishing_ideal_cone_geometry (A j R) z) : strong_transcendental_witness R c ρ j (c z) := ⟨_, constant_polynomial_valuation h, (eval₂Hom_C _ _ _).symm⟩
omit [Fintype σ] [Fintype τ] in
theorem S_element_ring_hom_map {ρ' : τ → B'} (φ : B →+* B') {s : σ → τ} (i : Function.Injective s) (u : ∀ t, ρ' (s t) = φ (ρ t)) (h : strong_transcendental_witness R c ρ j f) :
    strong_transcendental_witness R (φ.comp c) ρ' j (φ f) :=
  let ⟨P, p, q⟩ := h
  ⟨_, rank_preserved_under_injective_rename i p, by rw [q, eval₂Hom_rename, map_eval₂Hom]; exact congrArg (eval₂Hom _ · P) (funext u).symm⟩
theorem error_bound_for_injective_evaluation (d : Derivation ℤ B B) (z : ∀ a, d (c a) = 0) (P : MvPolynomial σ K) :
    d (eval₂Hom c ρ P) = ∑ i, eval₂Hom c ρ (pderiv i P) * d (ρ i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [z]
  | add p q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
  | mul_X p s u =>
    simp only [map_mul, eval₂Hom_X', Derivation.leibniz, u, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, pderiv_X,
      Pi.single_apply, apply_ite (eval₂Hom c ρ), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
theorem eval2_totalDegree_bound (φ : K →+* B) (g : Matrix τ σ B) (Q : MvPolynomial τ K) :
    (eval₂ (C.comp φ) (g.map C *ᵥ X) Q).totalDegree ≤ Q.totalDegree := by
  rw [eval₂_eq']
  refine totalDegree_finsetSum_le fun m a => (IsHomogeneous.C_mul (IsHomogeneous.prod _ _ _ fun t _ => IsHomogeneous.pow
    (IsHomogeneous.sum _ _ _ fun s _ => isHomogeneous_C_mul_X (g t s) s) (m t)) _).totalDegree_le.trans (le_of_eq_of_le ?_ (le_totalDegree a))
  simp [Finsupp.sum_fintype]
include b
omit [Fintype σ] in
theorem base_case_rho_t_in_relation (t : σ) : strong_transcendental_witness R c ρ j (ρ t) := ⟨_, variable_satisfies (ring_hom_agreement_on_vanishing_elements b (by decide)) t, (eval₂Hom_X' _ _ _).symm⟩
theorem relation_holds_for_all_levels (n : card σ ≤ R) : bounded_complexity_structure R (strong_transcendental_witness R c ρ) := (bounded_complexity_holds_for_mv_polynomials b n).map _
omit [Fintype σ] in
theorem partial_deriv_preserves_predicate {P : MvPolynomial σ K} (h : analytic_path_structure (A j R) P) (t : σ) : analytic_path_structure (A (j + 1) R) (pderiv t P) := by
  have s : ∀ m, (pderiv t P).coeff m ≠ 0 → m + Finsupp.single t 1 ∈ P.support := fun m a =>
    mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv P m ▸ a))
  refine ⟨Finset.sup_le fun m a => le_trans ?_ ((le_totalDegree (s m (mem_support_iff.1 a))).trans (gl_scaling_invariance.up h.1 (by omega))), fun m => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact Nat.le_add_right _ _
  by_cases a : (pderiv t P).coeff m = 0
  · exact (bounded_complexity_holds_for_K b).cross_block_apply (.inl a)
  have := monomial_eval_norm_bound h.1 (s m a) t
  rw [coeff_pderiv]
  simpa using (bounded_complexity_holds_for_K b).mul (h.2 _) ((bounded_complexity_holds_for_K b).int (c := (m t + 1 : ℕ)) ((Nat.abs_cast _).trans_le (Nat.cast_le.2 (by simpa using this))))
theorem derivation_increases_predicate_level (n : card σ ≤ R) {S : ℕ → B → Prop} (k : bounded_complexity_structure R S) (l : ∀ j f, strong_transcendental_witness R c ρ j f → S j f) (d : Derivation ℤ B B)
    (z : ∀ a, d (c a) = 0) (u : ∀ t, S j (d (ρ t))) (h : strong_transcendental_witness R c ρ j f) : S (j + 3) (d f) := by
  obtain ⟨P, p, rfl⟩ := h
  rw [error_bound_for_injective_evaluation d z]
  exact k.dot_product n (fun t => l _ _ ⟨_, partial_deriv_preserves_predicate b p t, rfl⟩) fun t => k.le (u t)
theorem eval2_coeff_predicate_bound (n : card (τ ⊕ σ) ≤ R) {g : Matrix τ τ B} {Q : MvPolynomial τ B} (d : Q.totalDegree ≤ R) (h : ∀ m, strong_transcendental_witness R c ρ j (Q.coeff m))
    (u : ∀ s t, strong_transcendental_witness R c ρ j (g s t)) (m) : strong_transcendental_witness R c ρ (j + 11) ((eval₂ (C.comp (.id B)) (g.map C *ᵥ X) Q).coeff m) := by
  have n1 : card τ ≤ R := (Fintype.card_le_of_injective _ Sum.inl_injective).trans n
  have shift_two : card σ ≤ R := (Fintype.card_le_of_injective _ Sum.inr_injective).trans n
  have k := relation_holds_for_all_levels (c := (C (σ := τ)).comp c) (ρ := Sum.elim X fun t => C (ρ t)) b n
  have l := fun f => S_element_ring_hom_map (R := R) (j := j) (c := c) (f := f) (ρ' := Sum.elim (X (σ := τ)) fun t => C (ρ t)) C Sum.inr_injective fun _ => rfl
  obtain ⟨P, p, w⟩ := k.ev (f := C.comp (.id B)) (g := g.map C *ᵥ X) n1 (base_three_property_automorphism_valuation_transfer d) (fun m => k.le (l _ (h m))) fun s =>
    k.dot_product n1 (fun t => l _ (u s t)) fun t => base_case_rho_t_in_relation b (Sum.inl t)
  have q := relation_holds_for_all_levels (c := c) (ρ := ρ) b shift_two
  rw [w, coe_eval₂Hom, eval₂_eq', coeff_sum]
  refine q.sum (gl_scaling_invariance.up ((support_card_le_bound (base_three_property_automorphism_valuation_transfer n) p.1).trans (galois_height_and_weighted_combinations.iterate_bound_by_next_a (k := 1) b)) (by omega)) fun a v => ?_
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, RingHom.comp_apply, ← map_pow, ← map_prod, mul_comm _ (C _), coeff_C_mul]
  refine q.mul (q.le (ring_elem_is_S_element (p.2 a))) (q.mul (q.prod_preserves_S shift_two fun t => q.pow (base_case_rho_t_in_relation b t) (monomial_eval_norm_bound p.1 v _)) (q.cross_block_apply ?_))
  rw [show ∏ t, X t ^ a (.inl t) = monomial (Finsupp.equivFunOnFinite.symm fun t => a (.inl t)) (1 : B) by
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_one, one_mul]; rfl, coeff_monomial]
  split_ifs <;> simp
end

theorem equiv_preserves_vanishing {w w' : base_scale_factor.W} {a a' : σ → ℂ} (h : Eqv base_scale_factor R w a w' a') {P : MvPolynomial σ algebraic_closure_Q_in_C} (p : analytic_path_structure R P) (z : aeval a P = 0) :
    aeval a' P = 0 :=
  let ⟨Q, q, u⟩ := K.R.aeval_coeff_bounded_is_algebraic p ()
  (u a').trans (((h Q (C 0) q (constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds (predicate_implies_R_at_least_one (p.2 0))))).1 (((u a).symm.trans z).trans (eval_C _).symm)).trans (eval_C _))
theorem equiv_composed_with_ring_equiv_and_injection {w w' : base_scale_factor.W} {a a' : σ → ℂ} (h : Eqv base_scale_factor R w a w' a') (g : ℂ ≃+* ℂ) {s : τ → σ} (i : Function.Injective s) (l : k ≤ R) :
    Eqv base_scale_factor k w (g ∘ a ∘ s) w' (g ∘ a' ∘ s) := fun P Q p q => by
  have e : ∀ (a : σ → ℂ) (P : MvPolynomial (τ × Unit) ℂ), ev (K := ℂ) (g ∘ a ∘ s) P =
      g (ev (K := ℂ) a (rename (Prod.map s id) (map g.symm.toRingHom P))) := fun a P => by
    refine Eq.symm ((congrArg g ((eval_rename _ _ _).trans (eval_map _ _ _))).trans ((eval₂_comp_left g.toRingHom _ _ P).trans ?_))
    rw [g.toRingHom_comp_symm_toRingHom]; rfl
  have u : ∀ P : MvPolynomial (τ × Unit) ℂ, analytic_path_structure k P → analytic_path_structure R (rename (Prod.map s id) (map g.symm.toRingHom P)) := fun P p =>
    rank_preserved_under_injective_rename (i.prodMap Function.injective_id) (mv_poly_height_bound_mono ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun m =>
      (congrArg (vanishing_ideal_cone_geometry k) (coeff_map _ P m)).mpr (K.dependence_transfer.algebraic_element_preserved_forward _ (p.2 m))⟩ l)
  exact (show _ = _ ↔ _ by rw [e, e, g.injective.eq_iff]; rfl).trans ((h _ _ (u P p) (u Q q)).trans
    (show _ ↔ _ = _ by rw [e, e, g.injective.eq_iff]; rfl))
theorem span_decomposition_with_bounded_coefficients (b : growth_param_conditions R) (n : card τ ≤ R) {v : κ → τ → algebraic_closure_Q_in_C} {w : τ → algebraic_closure_Q_in_C} (h : ∀ t i, vanishing_ideal_cone_geometry R (v t i)) (h' : ∀ i, vanishing_ideal_cone_geometry R (w i))
    (s : w ∈ Submodule.span algebraic_closure_Q_in_C (Set.range v)) : ∃ y : κ → algebraic_closure_Q_in_C, (∀ t, vanishing_ideal_cone_geometry (A 9 R) (y t)) ∧ ∑ t, y t • v t = w := by
  obtain ⟨β, r, reflection_fixes_v, u, l⟩ := exists_linearIndependent' algebraic_closure_Q_in_C v
  have := Fintype.ofInjective r reflection_fixes_v
  have m : card β ≤ R := (l.fintype_card_le_finrank.trans_eq (Module.finrank_fintype_fun_eq_card algebraic_closure_Q_in_C)).trans n
  obtain ⟨x, z⟩ := (Submodule.mem_span_range_iff_exists_fun algebraic_closure_Q_in_C).1 (u.ge s)
  have q : ∀ (y : β → algebraic_closure_Q_in_C) i, aeval (fun t => algebraMap algebraic_closure_Q_in_C ℂ (y t)) (∑ t, X t * C (v (r t) i) - C (w i)) = 0 ↔ ∑ t, y t * v (r t) i = w i :=
    fun y i => by simp only [map_sub, map_sum, map_mul, aeval_X, aeval_C, sub_eq_zero, ← (algebraMap algebraic_closure_Q_in_C ℂ).injective.eq_iff]
  have c := bounded_complexity_holds_for_mv_polynomials (K := algebraic_closure_Q_in_C) b m
  obtain ⟨y, one_le_y_x, y2⟩ := (K.R.fiber_relation_step_up b (K.R.function_finite_dimensional_bound m) (j := 4) (S := fun y : β → ℂ => ∀ i, aeval y (∑ t, X t * C (v (r t) i) - C (w i)) = 0)
    (fun _ _ _ _ a p i => equiv_preserves_vanishing a (c.sub_2 (c.dot_product (j := 0) m (variable_satisfies (predicate_implies_R_at_least_one (h' i))) fun t => constant_polynomial_valuation (h _ i)) (c.le (i := 0) (constant_polynomial_valuation (h' i)))) (p i))
    fun i => (q x i).2 (by simpa using congrFun z i)).1
  let y' : β → algebraic_closure_Q_in_C := fun t => ⟨y t, K.R.algebraic_in_algebraic_closure (y2 (t, ()))⟩
  refine ⟨Function.extend r y' 0, fun t => ?_, (sum_of_injective r reflection_fixes_v (fun t => y' t • v (r t)) _ (fun t a => by
    rw [Function.extend_apply' _ _ _ a, Pi.zero_apply, zero_smul]) fun t => by rw [reflection_fixes_v.extend_apply]).symm.trans
      (funext fun i => by simpa using (q y' i).1 (one_le_y_x i))⟩
  by_cases a : ∃ s, r s = t
  · obtain ⟨s, rfl⟩ := a
    rw [reflection_fixes_v.extend_apply]
    simpa using ((K.R.preserved_under_complex_map (σ := Unit) (Q := C (y' s))).1 (by rw [map_C]; exact constant_polynomial_valuation (y2 (s, ())))).2 0
  · exact (bounded_complexity_holds_for_K b).cross_block_apply (.inl (Function.extend_apply' _ _ _ a))
section
variable {E : Type} [Field E]
theorem power_factorization_with_inversion {L : Type} [Field L] [Algebra E L] (x : σ → L) {b : MvPolynomial σ E} (z : aeval x b ≠ 0) (n : Fintype.card σ ≤ R) (d : b.totalDegree ≤ R)
    {y : MvPolynomial (Option σ) E} (h : y.totalDegree ≤ k) : ∃ c : MvPolynomial σ E, c.totalDegree ≤ R * k + R * k ∧
      aeval x c = aeval x b ^ k * aeval (fun o => o.elim (aeval x b)⁻¹ x) y := by
  have l : ∀ m ∈ y.support, ∀ i, m i ≤ k := fun m q i => (monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans h)
  refine ⟨∑ m ∈ y.support, y.coeff m • ((∏ i, X i ^ m (some i)) * b ^ (k - m none)), totalDegree_finsetSum_le fun m q => (totalDegree_smul_le _ _).trans
    ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ k fun i _ => by
      simpa using l m q _).trans (Nat.mul_le_mul_right k n))) ((totalDegree_pow _ _).trans (mul_comm R k ▸ Nat.mul_le_mul (Nat.sub_le _ _) d)))), ?_⟩
  rw [aeval_def _ y, eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [map_smul, map_mul, map_prod, map_pow, aeval_X, Fintype.prod_option, Option.elim, pow_sub₀ _ z (l m q none), inv_pow]
  rw [Algebra.smul_def]; ring
theorem Nullstellensatz_effective_bound (n : Fintype.card σ ≤ R) {f : κ → MvPolynomial σ E} {b : MvPolynomial σ E} (z : b ≠ 0) (h : ∀ i, (f i).totalDegree ≤ R)
    (h' : b.totalDegree ≤ R) {e : ℕ} {c : κ → MvPolynomial σ E} (w : ∑ i, c i * f i = b ^ e)
    (H : ∀ M : Matrix Unit (Option κ) (MvPolynomial (Option σ) E), (∀ i j, (M i j).totalDegree ≤ R + 1) → ∀ x, M *ᵥ x = 1 →
      ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ k) :
    ∃ c : κ → MvPolynomial σ E, (∀ i, (c i).totalDegree ≤ R * k + R * k) ∧ b ^ k = ∑ i, c i * f i := by
  obtain ⟨g, u⟩ := one_sub_dvd_one_sub_pow (X none * rename some b) e
  let M : Matrix Unit (Option κ) _ := of fun _ i => i.elim (1 - X none * rename some b) fun i => rename some (f i)
  have s : M *ᵥ (fun i => i.elim g fun i => X none ^ e * rename some (c i)) = 1 := funext fun _ => by
    have := congrArg (X none ^ e * rename some ·) w
    simp [M, mulVec, dotProduct, ← u, mul_pow, Finset.mul_sum] at this ⊢
    rw [← this, sub_add, sub_eq_self, sub_eq_zero]; exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨y, one_le_y_x, y2⟩ := H M (by
    rintro _ (_ | i)
    · exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ((add_le_add (totalDegree_X _).le
        ((totalDegree_rename_le _ _).trans h')).trans_eq (add_comm _ _))))
    · exact (totalDegree_rename_le _ _).trans ((h i).trans R.le_succ)) _ s
  let x (i : σ) := algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (X i)
  have evaluated_family_in_kernel : Function.Injective (aeval x : MvPolynomial σ E →ₐ[E] _) := by
    rw [show (aeval x : MvPolynomial σ E →ₐ[E] _) = IsScalarTower.toAlgHom E _ _ from algHom_ext fun i => aeval_X x i]
    exact IsFractionRing.injective _ _
  clear_value x
  have x0 := (map_ne_zero_iff _ evaluated_family_in_kernel).2 z
  choose c c1 c2 using fun i => power_factorization_with_inversion x x0 n h' (y2 (some i))
  refine ⟨c, c1, evaluated_family_in_kernel ?_⟩
  have := congrArg (aeval fun o : Option σ => o.elim (aeval x b)⁻¹ x) (congrFun (one_le_y_x.trans s) ())
  simp only [M, mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim_none, Option.elim_some, map_add, map_sum, map_mul, map_sub, map_one,
    aeval_X, aeval_rename, Function.comp_def, inv_mul_cancel₀ x0, sub_self, zero_mul, zero_add, Pi.one_apply] at this
  rw [map_pow, map_sum, ← mul_one (_ ^ k), ← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, c2]; ring
end
theorem norm_sq_of_bounded_degree (b : growth_param_conditions R) (n : card σ ≤ R) {f c : κ → MvPolynomial σ algebraic_closure_Q_in_C} {g : MvPolynomial σ algebraic_closure_Q_in_C} (z : g ≠ 0) (h : ∀ i, analytic_path_structure R (f i)) (h' : analytic_path_structure R g)
    (w : ∑ i, c i * f i = g ^ e) : ∃ (e : ℕ) (c : κ → MvPolynomial σ algebraic_closure_Q_in_C), (∀ i, analytic_path_structure (A 15 R) (c i)) ∧ g ^ e = ∑ i, c i * f i := by
  have o : ∀ {j}, 1 ≤ A j R := ring_hom_agreement_on_vanishing_elements b (by norm_num)
  have r : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl o
  obtain ⟨c, c1, c2⟩ := Nullstellensatz_effective_bound (k := A 2 R) n z (fun i => (h i).1) h'.1 w fun M d x s =>
    ((hermite_polynomial_family.matrix_vector_degree_bound (M := M) (b := A 2 R) (ring_hom_agreement_on_vanishing_elements b (j := 1) (by norm_num)) (card_option.trans_le ((Nat.succ_le_succ n).trans r))
      (hermite_polynomial_family.matrix_rank_bound_by_rows (card_unit.trans_le o) _) (fun i j => (d i j).trans r) ((ack_mono_left _ (by norm_num : 5 ≤ 6)).trans_eq tower_law_A.symm)).2 x 0
        fun i => by rw [s]; simp).imp fun y a => ⟨a.1, fun j => (a.2 j).trans_eq (mul_one _)⟩
  have u : R * A 2 R ≤ A 3 R := filter_mul_step b (base_three_property_automorphism_valuation_transfer le_rfl) le_rfl
  have p := bounded_complexity_holds_for_mv_polynomials (K := algebraic_closure_Q_in_C) b n
  have d : ∀ i (m : (c i).support) (y : algebraic_closure_Q_in_C), (monomial m.1 y).totalDegree ≤ A 4 R := fun i m y =>
    (totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans ((c1 i).trans (ad b u u)))
  let v := fun t : Σ i, (c i).support => monomial t.2.1 1 * f t.1
  have v1 : ∀ t, analytic_path_structure (A 5 R) (v t) := fun t => p.mul ⟨d _ _ _, tower_exp_and_integral_bounds.integral_monomial_coeff ((bounded_complexity_holds_for_K b).cross_block_apply (.inr (.inl rfl))) _⟩ (p.le (i := 0) (h _))
  have v2 : ∀ y : _ → algebraic_closure_Q_in_C, ∑ t, y t • v t = ∑ i, (∑ m : (c i).support, monomial m.1 (y ⟨i, m⟩)) * f i := fun y => by
    simp only [v, Fintype.sum_sigma, Finset.sum_mul, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have g1 : analytic_path_structure (A 5 R) (g ^ A 2 R) := p.le (p.pow (p.le (i := 0) h') le_rfl)
  let L : MvPolynomial σ algebraic_closure_Q_in_C →ₗ[algebraic_closure_Q_in_C] (σ → Fin (A 5 R + 1)) → algebraic_closure_Q_in_C := .pi fun μ => lcoeff algebraic_closure_Q_in_C (Finsupp.equivFunOnFinite.symm fun i => μ i)
  obtain ⟨y, one_le_y_x, y2⟩ := span_decomposition_with_bounded_coefficients (v := fun t => L (v t)) (w := L (g ^ A 2 R)) (tower_one_lower_bound (j := 6) b) ((tower_exp_and_integral_bounds.card_exponent_functions_bound (base_three_property_automorphism_valuation_transfer n)).trans (galois_height_and_weighted_combinations.iterate_bound_by_next_a (k := 1) b))
    (fun t _ => (p.le (v1 t)).2 _) (fun _ => (p.le g1).2 _) ((Submodule.mem_span_range_iff_exists_fun algebraic_closure_Q_in_C).2
      ⟨fun t => (c t.1).coeff t.2, by
        simp only [← map_smul, ← map_sum, v2, c2]
        exact congrArg L (Finset.sum_congr rfl fun i _ => congrArg (· * _) ((c i).as_sum.trans (Finset.sum_coe_sort _ _).symm).symm)⟩)
  rw [A_composition_law_bounded_growth_height_transcendence] at one_le_y_x
  refine ⟨A 2 R, fun i => ∑ m : (c i).support, monomial m.1 (y ⟨i, m⟩), fun i => ⟨totalDegree_finsetSum_le fun m _ => gl_scaling_invariance.up (d _ _ _), fun m => ?_⟩, Eq.trans (sub_eq_zero.1
    (by_contra fun x => ?_)) (v2 y)⟩
  · simp only [coeff_sum, coeff_monomial]
    by_cases a : m ∈ (c i).support
    · rw [Finset.sum_eq_single ⟨m, a⟩ (fun β _ v => if_neg fun x => v (Subtype.ext x)) (by simp), if_pos rfl]
      exact one_le_y_x _
    · exact (bounded_complexity_holds_for_K b).cross_block_apply (.inl (Finset.sum_eq_zero fun β _ => if_neg fun x : β.1 = m => a (x ▸ β.2)))
  · obtain ⟨m, a⟩ := support_nonempty.2 x
    have t := monomial_eval_norm_bound ((totalDegree_sub _ _).trans (max_le g1.1 (totalDegree_finsetSum_le fun t _ =>
      (totalDegree_smul_le _ _).trans (v1 t).1))) a
    have := congrFun (show L (g ^ A 2 R - ∑ t, y t • v t) = 0 by simp only [map_sub, map_sum, map_smul, y2, sub_self])
      fun i => ⟨m i, Nat.lt_succ_of_le (t i)⟩
    exact mem_support_iff.1 a (by simpa only [L, LinearMap.pi_apply, lcoeff_apply, Finsupp.equivFunOnFinite_symm_coe, Pi.zero_apply] using this)

end fast_growing_bounds_algebraic.C.jacobian_nonvanishing_height_bounds
